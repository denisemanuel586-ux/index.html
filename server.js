'use strict';
/*
 * Cubo Arena — servidor multiplayer online
 * Node.js 18+ e nenhuma dependência: HTTP + WebSocket próprios.
 *  - contas (nome + senha), sessão por token
 *  - amigos, pedidos de amizade, status online
 *  - equipe (party) de até 2 jogadores, com convite e chat
 *  - salas personalizadas com código
 *  - matchmaking 2x2 com bots completando os times
 *  - partida AUTORITATIVA: o servidor simula movimento, tiros, dano, kits, bots e placar
 *  - anti-hack: o cliente só manda comandos (andar, mirar, atirar); velocidade, cadência,
 *    munição, recarga, dano e vida são calculados aqui. Limite de mensagens, tamanho,
 *    tentativas de login e conexões por IP.
 */
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');

const PORT = +process.env.PORT || 8080;
const DATA = process.env.DATA_DIR || path.join(__dirname, 'data');
// o jogo pode ficar em public/index.html ou solto ao lado do server.js (mais fácil de enviar pelo celular)
const GAME = [path.join(__dirname, 'public', 'index.html'), path.join(__dirname, 'index.html')].find(f => fs.existsSync(f));
const ORIGIN = process.env.ORIGIN || '';          // ex.: https://meujogo.com (vazio = aceita qualquer)
const MAX_CONN_IP = +process.env.MAX_CONN_IP || 8;
fs.mkdirSync(DATA, { recursive: true });

const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

// ================= banco de dados (arquivo JSON com gravação segura) =================
const DBF = path.join(DATA, 'contas.json');
let DB = { users: {}, names: {}, toks: {} };
try { DB = Object.assign(DB, JSON.parse(fs.readFileSync(DBF, 'utf8'))); } catch (e) { }
let dirty = false;
const markDirty = () => { dirty = true; };
function flush(sync) {
  if (!dirty) return; dirty = false;
  const tmp = DBF + '.tmp', txt = JSON.stringify(DB);
  if (sync) { fs.writeFileSync(tmp, txt); fs.renameSync(tmp, DBF); return; }
  fs.writeFile(tmp, txt, e => { if (!e) fs.rename(tmp, DBF, () => { }); else dirty = true; });
}
setInterval(flush, 2000);
for (const s of ['SIGINT', 'SIGTERM']) process.on(s, () => { try { dirty = true; flush(true); } catch (e) { } process.exit(0); });

// ================= utilidades =================
const now = () => Date.now();
const NAME_RE = /^[\w À-ÿ-]{3,12}$/;
const isInt = (v, a, b) => Number.isInteger(v) && v >= a && v <= b;
const num = (v, a, b, d) => (typeof v === 'number' && isFinite(v)) ? Math.max(a, Math.min(b, v)) : d;
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const clean = s => String(s).replace(/[\u0000-\u001f\u007f<>]/g, '').trim();
function newId() { let id; do { id = String(100000000 + crypto.randomInt(900000000)); } while (DB.users[id]); return id; }
function scrypt(p, salt) { return new Promise((ok, no) => crypto.scrypt(p, salt, 32, (e, k) => e ? no(e) : ok(k.toString('hex')))); }

// ================= WebSocket mínimo (RFC 6455) =================
const ONLINE = new Map();   // id -> Conn
const IPS = new Map();      // ip -> nº de conexões
const LOGINFAIL = new Map(); // ip -> {n, until}

class Conn {
  constructor(sock, ip) {
    this.sock = sock; this.ip = ip; this.buf = Buffer.alloc(0); this.frag = []; this.dead = false;
    this.u = null; this.tokens = 120; this.tt = now(); this.seen = now(); this.st = 'lobby';
    this.party = null; this.room = null; this.match = null; this.invs = new Map(); this.lastChat = 0; this.lastSave = 0;
    sock.on('data', d => this.onData(d));
    sock.on('close', () => this.onClose());
    sock.on('error', () => { });
  }
  onData(d) {
    this.seen = now();
    this.buf = this.buf.length ? Buffer.concat([this.buf, d]) : d;
    if (this.buf.length > 65536) return this.kill('mensagem grande demais');
    for (; ;) {
      const b = this.buf; if (b.length < 2) return;
      const fin = b[0] & 0x80, op = b[0] & 15, masked = b[1] & 0x80; let len = b[1] & 127, off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) return this.kill('mensagem grande demais');
      if (!masked) return this.kill('protocolo');
      if (b.length < off + 4 + len) return;
      const mk = b.subarray(off, off + 4), pl = Buffer.allocUnsafe(len);
      for (let i = 0; i < len; i++) pl[i] = b[off + 4 + i] ^ mk[i & 3];
      this.buf = b.subarray(off + 4 + len);
      if (op === 8) return this.close();
      if (op === 9) { this.frame(10, pl); continue; }
      if (op === 10) continue;
      if (op === 2) return this.kill('binário não permitido');
      if (op === 1 || op === 0) {
        this.frag.push(pl);
        const tot = this.frag.reduce((s, x) => s + x.length, 0);
        if (tot > 16384) return this.kill('mensagem grande demais');
        if (fin) { const txt = Buffer.concat(this.frag).toString('utf8'); this.frag = []; this.onText(txt); if (this.dead) return; }
      }
    }
  }
  frame(op, pl) {
    if (this.dead) return;
    if (this.sock.writableLength > 1 << 20) return this.kill('conexão lenta');
    const n = pl.length; let h;
    if (n < 126) h = Buffer.from([0x80 | op, n]);
    else if (n < 65536) { h = Buffer.alloc(4); h[0] = 0x80 | op; h[1] = 126; h.writeUInt16BE(n, 2); }
    else { h = Buffer.alloc(10); h[0] = 0x80 | op; h[1] = 127; h.writeBigUInt64BE(BigInt(n), 2); }
    try { this.sock.write(Buffer.concat([h, pl])); } catch (e) { }
  }
  send(o) { this.frame(1, Buffer.from(JSON.stringify(o))); }
  sendRaw(s) { this.frame(1, Buffer.from(s)); }
  close() { if (this.dead) return; this.frame(8, Buffer.alloc(0)); this.dead = true; try { this.sock.end(); } catch (e) { } this.onClose(); }
  kill(why) { if (this.dead) return; log('derrubado', this.ip, this.u ? this.u.name : '-', why); try { this.send({ t: 'err', m: 'Conexão encerrada: ' + why }); } catch (e) { } this.close(); }
  onText(txt) {
    // limite de mensagens (token bucket): 90/s, rajada de 150
    const t = now(); this.tokens = Math.min(150, this.tokens + (t - this.tt) * 0.09); this.tt = t;
    if (--this.tokens < 0) { if (this.tokens < -60) return this.kill('mensagens demais'); return; }
    let m; try { m = JSON.parse(txt); } catch (e) { return this.kill('JSON inválido'); }
    if (!m || typeof m !== 'object' || typeof m.t !== 'string') return;
    const h = this.u ? H[m.t] : PRE[m.t];
    if (h) { try { Promise.resolve(h(this, m)).catch(e => log('erro', m.t, e.message)); } catch (e) { log('erro', m.t, e.message); } }
  }
  onClose() {
    if (this._closed) return; this._closed = true; this.dead = true;
    IPS.set(this.ip, (IPS.get(this.ip) || 1) - 1);
    if (this.u && ONLINE.get(this.u.id) === this) {
      ONLINE.delete(this.u.id);
      unqueue(this); leaveRoom(this); leaveParty(this);
      if (this.match) this.match.disconnect(this.u.id);
      notifyFriends(this.u);
    }
  }
}

const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  if (u.pathname === '/health') { res.writeHead(200, { 'content-type': 'text/plain' }); return res.end('ok ' + ONLINE.size + ' online, ' + MATCHES.size + ' partidas'); }
  // só o jogo é entregue: nenhum outro arquivo do servidor (contas, código) fica acessível
  if (u.pathname !== '/' && u.pathname !== '/index.html' || !GAME) { res.writeHead(404); return res.end('não encontrado'); }
  const f = GAME;
  fs.readFile(f, (e, d) => {
    if (e) { res.writeHead(404); return res.end('não encontrado'); }
    const ext = path.extname(f).toLowerCase();
    const ct = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.json': 'application/json' }[ext] || 'application/octet-stream';
    res.writeHead(200, { 'content-type': ct, 'x-content-type-options': 'nosniff', 'referrer-policy': 'no-referrer', 'cache-control': 'no-cache' });
    res.end(d);
  });
});

server.on('upgrade', (req, sock) => {
  const ip = (process.env.TRUST_PROXY && (req.headers['x-forwarded-for'] || '').split(',')[0].trim()) || sock.remoteAddress || '?';
  const key = req.headers['sec-websocket-key'];
  if (new URL(req.url, 'http://x').pathname !== '/ws' || !key || String(req.headers.upgrade).toLowerCase() !== 'websocket') return sock.destroy();
  if (ORIGIN && req.headers.origin !== ORIGIN) return sock.destroy();
  if ((IPS.get(ip) || 0) >= MAX_CONN_IP) return sock.destroy();
  IPS.set(ip, (IPS.get(ip) || 0) + 1);
  const acc = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + acc + '\r\n\r\n');
  sock.setNoDelay(true);
  new Conn(sock, ip);
});
// derruba conexões mortas
setInterval(() => { for (const c of ONLINE.values()) { if (now() - c.seen > 45000) c.kill('sem resposta'); else c.frame(9, Buffer.alloc(0)); } }, 15000);

// ================= contas =================
function pubUser(u) { return { id: u.id, n: u.name }; }
function issueToken(u) {
  const tok = crypto.randomBytes(32).toString('hex'), h = sha(tok);
  DB.toks[h] = u.id; u.tk = (u.tk || []).concat(h);
  while (u.tk.length > 5) delete DB.toks[u.tk.shift()];
  markDirty(); return tok;
}
function loginFail(c) {
  const f = LOGINFAIL.get(c.ip) || { n: 0, until: 0 }; f.n++;
  if (f.n >= 5) { f.until = now() + 30000; f.n = 0; }
  LOGINFAIL.set(c.ip, f);
}
function locked(c) { const f = LOGINFAIL.get(c.ip); return f && now() < f.until; }
const REGS = new Map(), REG_HOUR = +process.env.REG_PER_HOUR || 20; // contas novas por IP por hora
function regAllowed(c) { const t = now(), a = (REGS.get(c.ip) || []).filter(x => t - x < 3600000); if (a.length >= REG_HOUR) return false; a.push(t); REGS.set(c.ip, a); return true; }
setInterval(() => { const t = now(); for (const [ip, f] of LOGINFAIL) if (t > f.until + 600000) LOGINFAIL.delete(ip); for (const [ip, a] of REGS) if (!a.some(x => t - x < 3600000)) REGS.delete(ip); }, 600000);
function welcome(c, u, tok) {
  const old = ONLINE.get(u.id); if (old && old !== c) old.kill('entrou em outro aparelho');
  c.u = u; ONLINE.set(u.id, c); c.st = 'lobby';
  c.send({ t: 'auth', id: u.id, n: u.name, tok, prof: u.prof || null });
  sendFriends(c); notifyFriends(u);
  const m = [...MATCHES.values()].find(x => x.E[u.id] && !x.ended);
  if (m) m.reconnect(c);
  log('entrou', u.name, c.ip);
}
const PRE = {
  ping(c, m) { c.send({ t: 'pong', c: m.c }); },
  async reg(c, m) {
    if (locked(c)) return c.send({ t: 'err', m: 'Muitas tentativas. Espere 30s' });
    const n = clean(m.n || '').replace(/\s+/g, ' '), p = String(m.p || '');
    if (!NAME_RE.test(n)) return c.send({ t: 'err', m: 'Nome: 3 a 12 letras ou números' });
    if (p.length < 4 || p.length > 40) return c.send({ t: 'err', m: 'Senha com 4 a 40 caracteres' });
    const key = n.toLowerCase(); if (DB.names[key]) return c.send({ t: 'err', m: 'Esse nome já existe' });
    if (!regAllowed(c)) return c.send({ t: 'err', m: 'Muitas contas criadas daqui. Tente mais tarde' });
    const salt = crypto.randomBytes(16).toString('hex'), hash = await scrypt(p, salt);
    if (DB.names[key] || c.dead) return;
    const id = newId(), u = { id, name: n.toUpperCase(), salt, hash, prof: null, fr: [], fq: [], tk: [], created: now() };
    DB.users[id] = u; DB.names[key] = id; markDirty();
    welcome(c, u, issueToken(u));
  },
  async login(c, m) {
    if (locked(c)) return c.send({ t: 'err', m: 'Muitas tentativas. Espere 30s' });
    const n = clean(m.n || '').toLowerCase(), p = String(m.p || '').slice(0, 40);
    const u = DB.users[DB.names[n]];
    const hash = await scrypt(p, u ? u.salt : 'x');
    if (c.dead) return;
    if (!u || !crypto.timingSafeEqual(Buffer.from(hash, 'hex'), Buffer.from(u.hash, 'hex'))) { loginFail(c); return c.send({ t: 'err', m: 'Nome ou senha errados' }); }
    LOGINFAIL.delete(c.ip); welcome(c, u, issueToken(u));
  },
  tok(c, m) {
    const id = DB.toks[sha(String(m.tok || ''))], u = id && DB.users[id];
    if (!u) return c.send({ t: 'err', c: 'tok', m: 'Sessão expirada, entre de novo' });
    welcome(c, u, m.tok);
  },
};

// ================= amigos =================
function statusOf(id) { const c = ONLINE.get(id); return c ? c.st : 'off'; }
function friendsPayload(u) {
  const f = id => { const x = DB.users[id]; return x ? { id, n: x.name, st: statusOf(id) } : null; };
  return { t: 'friends', fr: (u.fr || []).map(f).filter(Boolean), rq: (u.fq || []).map(f).filter(Boolean) };
}
function sendFriends(c) { if (c && c.u) c.send(friendsPayload(c.u)); }
function notifyFriends(u) { for (const id of u.fr || []) sendFriends(ONLINE.get(id)); }
function setSt(c, st) { if (c.st === st) return; c.st = st; notifyFriends(c.u); }

// ================= equipe (party) =================
const PARTIES = new Map(); let PSEQ = 0;
function partyOf(c) { return c.party && PARTIES.get(c.party); }
function partyPayload(p) {
  return { t: 'party', lead: p.lead, bot: p.bot, ms: p.ms.map(id => { const u = DB.users[id]; return { id, n: u ? u.name : '?', sk: u && u.prof && typeof u.prof.skin === 'number' ? u.prof.skin : 0 }; }) };
}
function pushParty(p) { const pl = partyPayload(p); for (const id of p.ms) { const c = ONLINE.get(id); if (c) c.send(pl); } }
function ensureParty(c) {
  let p = partyOf(c); if (p) return p;
  p = { id: ++PSEQ, lead: c.u.id, ms: [c.u.id], bot: 0 }; PARTIES.set(p.id, p); c.party = p.id; return p;
}
function leaveParty(c) {
  const p = partyOf(c); c.party = null; if (!p) return;
  unqueueParty(p);
  p.ms = p.ms.filter(id => id !== c.u.id);
  if (!p.ms.length) { PARTIES.delete(p.id); }
  else { if (p.lead === c.u.id) p.lead = p.ms[0]; pushParty(p); }
  if (!c.dead) c.send({ t: 'party', lead: c.u.id, bot: 0, ms: [] });
}

// ================= salas personalizadas =================
const ROOMS = new Map();
function roomPayload(r) {
  return { t: 'room', code: r.code, host: r.host, tm: r.tm.map(t => t.map(id => id ? { id, n: (DB.users[id] || {}).name || '?' } : null)) };
}
function pushRoom(r) { const pl = roomPayload(r); for (const t of r.tm) for (const id of t) { const c = id && ONLINE.get(id); if (c) c.send(pl); } }
function leaveRoom(c) {
  const r = c.room && ROOMS.get(c.room); c.room = null; if (!r) return;
  r.tm = r.tm.map(t => t.map(id => id === c.u.id ? null : id));
  const left = r.tm.flat().filter(Boolean);
  if (!left.length) ROOMS.delete(r.code);
  else { if (r.host === c.u.id) r.host = left[0]; pushRoom(r); }
  if (!c.dead) { c.send({ t: 'room', code: null }); setSt(c, 'lobby'); }
}

// ================= fila (matchmaking) =================
let QUEUE = []; // {key, ids, bot, t, opts}
function unqueue(c) { const q = QUEUE.find(x => x.ids.includes(c.u.id)); if (q) dropQ(q); }
function unqueueParty(p) { const q = QUEUE.find(x => x.key === 'p' + p.id); if (q) dropQ(q); }
function dropQ(q) {
  QUEUE = QUEUE.filter(x => x !== q);
  for (const id of q.ids) { const c = ONLINE.get(id); if (c && !c.match) { c.send({ t: 'qoff' }); setSt(c, 'lobby'); } }
}
setInterval(() => {
  if (!QUEUE.length) return;
  QUEUE.sort((a, b) => a.t - b.t);
  const cap = [2, 2], pick = [];
  for (const q of QUEUE) {
    const need = q.ids.length + q.bot;
    const t = need === 2 ? (cap[0] >= 2 ? 0 : cap[1] >= 2 ? 1 : -1) : (cap[0] >= cap[1] ? 0 : 1);
    if (t < 0 || cap[t] < need) continue;
    cap[t] -= need; pick.push({ q, t });
  }
  const full = cap[0] + cap[1] === 0, waited = now() - QUEUE[0].t > 8000;
  if (!full && !waited) {
    const n = QUEUE.reduce((s, q) => s + q.ids.length, 0);
    for (const q of QUEUE) for (const id of q.ids) { const c = ONLINE.get(id); if (c) c.send({ t: 'q', n, w: Math.max(0, Math.ceil((8000 - (now() - QUEUE[0].t)) / 1000)) }); }
    return;
  }
  QUEUE = QUEUE.filter(q => !pick.find(p => p.q === q));
  const slots = [];
  for (const { q, t } of pick) {
    for (const id of q.ids) slots.push({ id, t });
    if (q.bot) slots.push({ bot: 1, vb: 1, t });
  }
  for (const t of [0, 1]) while (cap[t]-- > 0) slots.push({ bot: 1, t });
  new Match(slots);
}, 1000);

// ================= partida autoritativa =================
const AW = 900, AH = 600, PR = 14, KO = 5, DUR = 150000, RELOAD = 1600, TICK = 1000 / 30;
const OB = [[390, 190, 120, 60], [390, 350, 120, 60], [170, 90, 60, 130], [670, 90, 60, 130], [170, 380, 60, 130], [670, 380, 60, 130]];
OB.forEach(o => { const a = o[2] * .18, b = o[3] * .18; o[0] -= a / 2; o[1] -= b / 2; o[2] += a; o[3] += b; });
const WD = [{ cd: 280, dm: 25 }, { cd: 170, dm: 15 }, { cd: 150, dm: 22 }, { cd: 420, dm: 40, s: 1 }], CAP = [30, 30, 30, 12];
const blocked = (x, y, r) => OB.some(o => { const cx = Math.max(o[0], Math.min(x, o[0] + o[2])), cy = Math.max(o[1], Math.min(y, o[1] + o[3])); return Math.hypot(x - cx, y - cy) < r; });
function mover(e, dx, dy) {
  const nx = Math.max(PR, Math.min(AW - PR, e.x + dx)), ny = Math.max(PR, Math.min(AH - PR, e.y + dy));
  if (!blocked(nx, e.y, PR)) e.x = nx; if (!blocked(e.x, ny, PR)) e.y = ny;
}
const MATCHES = new Map(); let MSEQ = 0;

class Match {
  constructor(slots, roomCode) {
    this.id = 'm' + (++MSEQ) + '_' + now().toString(36); this.E = {}; this.B = []; this.ev = []; this.ended = false;
    this.t0 = now() + 4000; this.room = roomCode || null;
    const sl = [0, 0]; let nb = 0;
    for (const s of slots) {
      const k = sl[s.t]++, px = s.t ? AW - 80 : 80, py = 150 + k * 300;
      let e;
      if (s.bot) { nb++; e = { id: (s.vb ? 'v' : 'b') + nb, n: s.vb ? 'BOT' : 'BOT ' + nb, bot: 1, vb: s.vb ? 1 : 0, sk: s.vb ? 2 : (s.t ? 5 : 2) }; }
      else {
        const c = ONLINE.get(s.id), u = DB.users[s.id], o = (c && c.qopt) || {};
        e = { id: s.id, n: u ? u.name : '?', bot: 0, vb: 0, sk: isInt(o.sk, 0, 99) ? o.sk : 0, w0: isInt(o.w, 0, 3) ? o.w : 0 };
      }
      Object.assign(e, { t: s.t, px, py, x: px, y: py, a: s.t ? Math.PI : 0, hp: 100, al: true, d: 0, kl: 0, rs: 0, fc: 0, fh: false, pc: 0, pn: 0, kits: 2, kc: 0, jt: 0, cr: false, ads: false, rl: 0, rw: -1, mag: {}, inp: { mx: 0, my: 0, a: null, f: false }, dc: 0 });
      e.w = e.bot ? 0 : e.w0; e.inv = [e.w];
      this.E[e.id] = e;
    }
    MATCHES.set(this.id, this);
    for (const e of this.humans()) { const c = ONLINE.get(e.id); if (c) { c.match = this; setSt(c, 'partida'); this.sendStart(c); } }
    this.timer = setInterval(() => this.tick(), TICK); this.last = now();
    log('partida', this.id, Object.values(this.E).map(e => e.n).join(', '));
  }
  humans() { return Object.values(this.E).filter(e => !e.bot); }
  sendStart(c) {
    c.send({
      t: 'start', mid: this.id, in: this.t0 - now(), me: c.u.id, ko: KO, dur: DUR,
      ps: Object.values(this.E).map(e => ({ id: e.id, t: e.t, n: e.n, bot: e.bot, vb: e.vb, sk: e.sk, x: Math.round(e.x), y: Math.round(e.y), a: e.a, w: e.w, px: e.px, py: e.py })),
    });
  }
  reconnect(c) { const e = this.E[c.u.id]; if (!e) return; e.dc = 0; c.match = this; setSt(c, 'partida'); this.sendStart(c); }
  disconnect(id) { const e = this.E[id]; if (!e) return; e.dc = now(); e.inp = { mx: 0, my: 0, a: null, f: false }; }
  leave(id) {
    const e = this.E[id]; if (!e) return; delete this.E[id];
    const c = ONLINE.get(id); if (c && c.match === this) { c.match = null; setSt(c, c.room ? 'sala' : 'lobby'); }
    this.ev.push({ x: id });
    if (!this.humans().length) this.destroy();
  }
  mag(e) { if (e.mag[e.w] == null) e.mag[e.w] = CAP[e.w]; return e.mag[e.w]; }
  reload(e, t) { if (e.w < 0 || e.rl || this.mag(e) >= CAP[e.w]) return; e.rl = t + RELOAD; e.rw = e.w; }
  input(id, m) {
    const e = this.E[id]; if (!e) return;
    let mx = num(m.mx, -1, 1, 0), my = num(m.my, -1, 1, 0); const l = Math.hypot(mx, my); if (l > 1) { mx /= l; my /= l; }
    e.inp.mx = mx; e.inp.my = my; e.inp.f = !!m.f; e.cr = !!m.cr; e.ads = !!m.ads;
    if (typeof m.a === 'number' && isFinite(m.a)) e.inp.a = m.a;
  }
  action(id, m) {
    const e = this.E[id], t = now(); if (!e || !e.al || t < this.t0 || this.ended) return;
    switch (m.id) {
      case 'pular': if (t > e.jt + 700) { e.jt = t; this.ev.push({ j: e.id }); } break;
      case 'agachar': e.cr = !!m.v; break;
      case 'soco': this.punch(e, t); break;
      case 'recarregar': this.reload(e, t); break;
      case 'kit': if (e.kits > 0 && e.hp < 100 && t > e.kc) { e.kits--; e.hp = Math.min(100, e.hp + 50); e.kc = t + 2500; this.ev.push({ kt: e.id }); } break;
    }
  }
  wsel(id, m) {
    const e = this.E[id]; if (!e) return;
    if (!Array.isArray(m.inv) || m.inv.length > 2) return;
    const inv = [...new Set(m.inv)].filter(k => isInt(k, 0, 3));
    if (inv.length !== m.inv.length) return;
    const w = isInt(m.w, -1, 3) && (m.w === -1 || inv.includes(m.w)) ? m.w : -1;
    if (w !== e.w) { e.rl = 0; e.fc = Math.max(e.fc, now() + 250); }
    e.inv = inv; e.w = w;
  }
  punch(e, t) {
    if (e.w >= 0 || t < e.pc) return; e.pc = t + 450; e.pn++;
    this.B.push({ x: e.x + Math.cos(e.a) * 34, y: e.y + Math.sin(e.a) * 34, vx: 0, vy: 0, o: e.id, t: e.t, l: .14, dm: 20, r: 22 });
  }
  fire(e, a, t) {
    const sx = e.x + Math.cos(a) * PR, sy = e.y + Math.sin(a) * PR;
    this.B.push({ x: sx, y: sy, vx: Math.cos(a) * 430, vy: Math.sin(a) * 430, o: e.id, t: e.t, l: 1.1, dm: WD[e.bot ? 0 : e.w].dm });
    this.ev.push({ s: [e.id, Math.round(e.x), Math.round(e.y), +a.toFixed(3)] });
  }
  tick() {
    const t = now(), dt = Math.min(.1, (t - this.last) / 1000); this.last = t;
    const play = t >= this.t0 && !this.ended, E = Object.values(this.E);
    for (const e of E) {
      if (!e.al) { if (t >= e.rs) { e.al = true; e.hp = 100; e.x = e.px; e.y = e.py; e.rl = 0; } continue; }
      if (!play) continue;
      if (e.bot) { this.botStep(e, t, dt, E); continue; }
      if (e.dc && t - e.dc > 30000) { this.leave(e.id); continue; }
      // ---- movimento (velocidade calculada só aqui: speed hack não funciona)
      if (e.inp.a != null) {
        const df = ((e.inp.a - e.a) % 6.2832 + 9.4248) % 6.2832 - 3.1416, mx = 40 * dt; // giro máx. ~2300°/s
        e.a += Math.max(-mx, Math.min(mx, df));
      }
      const ca = Math.cos(e.a), sa = Math.sin(e.a), dx = e.inp.mx, dy = e.inp.my;
      const sp = 150 * (e.cr ? .6 : 1) * (e.ads && e.w >= 0 ? .65 : 1) * dt;
      mover(e, (-ca * dy - sa * dx) * sp, (-sa * dy + ca * dx) * sp);
      // ---- tiro (cadência, munição e recarga controladas pelo servidor)
      if (e.rl && (e.w < 0 || e.rw !== e.w)) e.rl = 0;
      if (e.w < 0) { if (e.inp.f) this.punch(e, t); }
      else {
        const wd = WD[e.w];
        if (e.rl && t >= e.rl) { e.mag[e.w] = CAP[e.w]; e.rl = 0; }
        if (!e.rl && this.mag(e) <= 0) this.reload(e, t);
        if (e.inp.f && !e.rl && t >= e.fc && (!wd.s || !e.fh)) {
          e.fc = t + wd.cd; e.mag[e.w]--; this.fire(e, e.a, t);
          if (e.mag[e.w] <= 0) this.reload(e, t);
        }
      }
      e.fh = e.inp.f;
    }
    // ---- balas e dano
    const steps = 2;
    for (let i = this.B.length - 1; i >= 0; i--) {
      const b = this.B[i]; let rm = false;
      for (let s = 0; s < steps && !rm; s++) {
        b.x += b.vx * dt / steps; b.y += b.vy * dt / steps;
        if (b.x < 0 || b.x > AW || b.y < 0 || b.y > AH || blocked(b.x, b.y, 1)) { rm = true; break; }
        for (const e of E) {
          if (!e.al || e.t === b.t || Math.hypot(b.x - e.x, b.y - e.y) >= PR + (b.r || 3)) continue;
          rm = true; e.hp -= b.dm; this.ev.push({ h: [b.o, e.id] });
          if (e.hp <= 0) {
            e.hp = 0; e.al = false; e.d++; e.rs = t + 3000;
            const k = this.E[b.o]; if (k) k.kl++;
            this.ev.push({ k: [b.o, e.id] });
          }
          break;
        }
      }
      b.l -= dt; if (b.l <= 0) rm = true;
      if (rm) this.B.splice(i, 1);
    }
    // ---- placar e fim
    const sc = [0, 0]; for (const e of E) sc[1 - e.t] += e.d;
    if (!this.ended && (sc[0] >= KO || sc[1] >= KO || t > this.t0 + DUR)) {
      this.ended = true; this.broadcast(); this.sendAll({ t: 'end', sc });
      setTimeout(() => this.destroy(), 1500); return;
    }
    this.broadcast();
  }
  botStep(e, t, dt, E) {
    let tg = null, bd = 1e9;
    for (const o of E) if (o.t !== e.t && o.al) { const d = Math.hypot(o.x - e.x, o.y - e.y); if (d < bd) { bd = d; tg = o; } }
    if (!tg) return;
    const a = Math.atan2(tg.y - e.y, tg.x - e.x), sp = bd > 220 ? 1 : -.2, st = Math.sin(t / 600 + e.id.length * 2) * .5;
    e.a = a; mover(e, (Math.cos(a) * sp - Math.sin(a) * st) * 95 * dt, (Math.sin(a) * sp + Math.cos(a) * st) * 95 * dt);
    if (bd < 420 && t > e.fc) { e.fc = t + 750 + Math.random() * 350; this.fire(e, a + (Math.random() - .5) * .3, t); }
  }
  broadcast() {
    const t = now(), E = Object.values(this.E);
    const rows = E.map(e => [e.id, Math.round(e.x), Math.round(e.y), +e.a.toFixed(3), Math.max(0, Math.round(e.hp)), e.al ? 1 : 0, e.w, e.cr ? 1 : 0, e.pn, e.d, e.kl]);
    const base = { t: 's', el: t - this.t0, E: rows, ev: this.ev };
    this.ev = [];
    for (const e of E) {
      if (e.bot) continue; const c = ONLINE.get(e.id); if (!c || c.match !== this) continue;
      base.me = { inv: e.inv, mg: e.w >= 0 ? this.mag(e) : 0, rl: e.rl ? Math.max(0, e.rl - t) : 0, k: e.kits };
      c.send(base);
    }
  }
  sendAll(o) { for (const e of this.humans()) { const c = ONLINE.get(e.id); if (c && c.match === this) c.send(o); } }
  destroy() {
    clearInterval(this.timer); MATCHES.delete(this.id);
    for (const e of this.humans()) { const c = ONLINE.get(e.id); if (c && c.match === this) { c.match = null; setSt(c, c.room ? 'sala' : 'lobby'); } }
  }
}

// ================= mensagens de quem já entrou =================
const H = {
  ping: PRE.ping,
  save(c, m) {
    if (!m.s || typeof m.s !== 'object' || Array.isArray(m.s)) return;
    const txt = JSON.stringify(m.s); if (txt.length > 30000) return c.send({ t: 'err', m: 'Perfil grande demais' });
    if (now() - c.lastSave < 900) return; c.lastSave = now();
    const s = JSON.parse(txt); s.name = c.u.name; c.u.prof = s; markDirty();
  },
  // ---- amigos
  fadd(c, m) {
    const q = clean(m.q || ''); const id = /^\d{9}$/.test(q) ? q : DB.names[q.toLowerCase()];
    const o = id && DB.users[id]; const u = c.u;
    if (!o) return c.send({ t: 'err', m: 'Jogador não encontrado' });
    if (o.id === u.id) return c.send({ t: 'err', m: 'Esse é você' });
    if ((u.fr || []).includes(o.id)) return c.send({ t: 'err', m: 'Vocês já são amigos' });
    if ((u.fr || []).length >= 100) return c.send({ t: 'err', m: 'Lista de amigos cheia' });
    if ((u.fq || []).includes(o.id)) return H.facc(c, { id: o.id });
    o.fq = o.fq || []; if (!o.fq.includes(u.id)) { o.fq.push(u.id); if (o.fq.length > 50) o.fq.shift(); }
    markDirty(); sendFriends(ONLINE.get(o.id)); c.send({ t: 'ok', m: 'Pedido enviado para ' + o.name });
  },
  facc(c, m) {
    const u = c.u, o = DB.users[m.id]; if (!o || !(u.fq || []).includes(o.id)) return;
    u.fq = u.fq.filter(x => x !== o.id); o.fq = (o.fq || []).filter(x => x !== u.id);
    u.fr = [...new Set([...(u.fr || []), o.id])]; o.fr = [...new Set([...(o.fr || []), u.id])];
    markDirty(); sendFriends(c); sendFriends(ONLINE.get(o.id));
  },
  frej(c, m) { c.u.fq = (c.u.fq || []).filter(x => x !== m.id); markDirty(); sendFriends(c); },
  frem(c, m) {
    const u = c.u, o = DB.users[m.id]; u.fr = (u.fr || []).filter(x => x !== m.id);
    if (o) { o.fr = (o.fr || []).filter(x => x !== u.id); sendFriends(ONLINE.get(o.id)); }
    markDirty(); sendFriends(c);
  },
  // ---- equipe
  pinv(c, m) {
    const o = ONLINE.get(m.id);
    if (!(c.u.fr || []).includes(m.id)) return c.send({ t: 'err', m: 'Só dá pra convidar amigos' });
    if (!o) return c.send({ t: 'err', m: 'Seu amigo está offline' });
    const p = ensureParty(c);
    if (p.ms.length >= 2) return c.send({ t: 'err', m: 'A equipe já está cheia (2 jogadores)' });
    if (p.lead !== c.u.id) return c.send({ t: 'err', m: 'Só o líder convida' });
    o.invs.set(c.u.id, now() + 60000); o.send({ t: 'pinv', from: c.u.id, n: c.u.name });
    c.send({ t: 'ok', m: 'Convite enviado para ' + o.u.name });
  },
  pacc(c, m) {
    const exp = c.invs.get(m.from); c.invs.delete(m.from);
    const o = ONLINE.get(m.from);
    if (!exp || exp < now() || !o) return c.send({ t: 'err', m: 'Convite expirou' });
    if (c.match || o.match) return c.send({ t: 'err', m: 'Espere a partida acabar' });
    const p = ensureParty(o); if (p.ms.length >= 2) return c.send({ t: 'err', m: 'A equipe já está cheia' });
    leaveParty(c); unqueue(c); unqueueParty(p);
    p.ms.push(c.u.id); p.bot = 0; c.party = p.id; pushParty(p);
  },
  pleave(c) { leaveParty(c); },
  pbot(c, m) { const p = ensureParty(c); if (p.lead !== c.u.id) return; p.bot = m.on && p.ms.length === 1 ? 1 : 0; pushParty(p); },
  chat(c, m) {
    const p = partyOf(c), r = c.room && ROOMS.get(c.room);
    const txt = clean(m.m || '').slice(0, 120); if (!txt || now() - c.lastChat < 800) return; c.lastChat = now();
    const ids = new Set([...(p ? p.ms : [c.u.id]), ...(r ? r.tm.flat().filter(Boolean) : [])]);
    for (const id of ids) { const o = ONLINE.get(id); if (o) o.send({ t: 'chat', n: c.u.name, m: txt }); }
  },
  // ---- salas
  rcreate(c) {
    if (c.match) return; unqueue(c); leaveRoom(c);
    let code; do { code = Array.from({ length: 5 }, () => 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[crypto.randomInt(32)]).join(''); } while (ROOMS.has(code));
    const r = { code, host: c.u.id, tm: [[c.u.id, null], [null, null]] }; ROOMS.set(code, r); c.room = code; setSt(c, 'sala'); pushRoom(r);
  },
  rjoin(c, m) {
    const r = ROOMS.get(clean(m.code || '').toUpperCase()); if (!r) return c.send({ t: 'err', m: 'Sala não encontrada' });
    if (c.room === r.code || c.match) return;
    const t = r.tm[0].includes(null) ? 0 : r.tm[1].includes(null) ? 1 : -1; if (t < 0) return c.send({ t: 'err', m: 'Sala cheia' });
    unqueue(c); leaveRoom(c); r.tm[t][r.tm[t].indexOf(null)] = c.u.id; c.room = r.code; setSt(c, 'sala'); pushRoom(r);
  },
  rteam(c) {
    const r = c.room && ROOMS.get(c.room); if (!r) return;
    const cur = r.tm[0].includes(c.u.id) ? 0 : 1, o = 1 - cur, j = r.tm[o].indexOf(null);
    if (j < 0) return c.send({ t: 'err', m: 'O outro time está cheio' });
    r.tm[cur][r.tm[cur].indexOf(c.u.id)] = null; r.tm[o][j] = c.u.id; pushRoom(r);
  },
  rleave(c) { leaveRoom(c); },
  rstart(c, m) {
    const r = c.room && ROOMS.get(c.room); if (!r || r.host !== c.u.id) return;
    c.qopt = { w: m.w, sk: m.sk };
    const slots = []; r.tm.forEach((t, ti) => t.forEach(id => slots.push(id && ONLINE.get(id) ? { id, t: ti } : { bot: 1, t: ti })));
    if (slots.some(s => s.id && ONLINE.get(s.id).match)) return c.send({ t: 'err', m: 'Alguém da sala ainda está em partida' });
    new Match(slots, r.code);
  },
  ropt(c, m) { c.qopt = { w: m.w, sk: m.sk }; },
  // ---- fila
  queue(c, m) {
    if (c.match) return;
    if (c.room) return c.send({ t: 'err', m: 'Saia da sala para entrar na fila' });
    const p = partyOf(c);
    if (p && p.lead !== c.u.id) return c.send({ t: 'err', m: 'Só o líder da equipe começa a partida' });
    c.qopt = { w: m.w, sk: m.sk };
    const ids = p ? p.ms.filter(id => ONLINE.get(id)) : [c.u.id];
    if (ids.some(id => ONLINE.get(id).match)) return c.send({ t: 'err', m: 'Seu amigo ainda está em partida' });
    const key = p ? 'p' + p.id : 'u' + c.u.id;
    if (QUEUE.find(q => q.key === key)) return;
    const bot = ids.length === 1 && (p ? p.bot : m.bot) ? 1 : 0;
    QUEUE.push({ key, ids, bot, t: now() });
    for (const id of ids) { const o = ONLINE.get(id); o.send({ t: 'qon' }); setSt(o, 'fila'); }
  },
  qopt(c, m) { c.qopt = { w: m.w, sk: m.sk }; },
  unqueue(c) { unqueue(c); },
  // ---- dentro da partida
  in(c, m) { if (c.match) c.match.input(c.u.id, m); },
  act(c, m) { if (c.match) c.match.action(c.u.id, m); },
  wsel(c, m) { if (c.match) c.match.wsel(c.u.id, m); },
  mleave(c) { if (c.match) c.match.leave(c.u.id); },
};

process.on('uncaughtException', e => log('ERRO', e && e.stack || e));
server.listen(PORT, () => log('Cubo Arena online na porta ' + PORT + ' — abra http://localhost:' + PORT));
