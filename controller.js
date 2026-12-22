// danitejho-ember-fox controller for battle.training Armor (Season 3 "Combined Arms")
// Original controller written for this bot. Strategy:
//   Draft 2x MBT + 2x scout (12 pts): the MBT main gun is the only weapon that
//   reliably hurts armoured hulls, so the squad is built around two of them
//   anchoring inside the heavy centre radius (weight 4) with front armour to
//   the threat, while one scout screens ahead spotting for them and the second
//   holds our flank (in cities both scouts concentrate at the centre first,
//   where short sight lines punish split squads, and peel off later; the
//   screen scout steals an unguarded far flank when it is safe). Movement
//   follows Dijkstra distance fields precomputed in hello() over terrain speed
//   (buildings/water/rock/ruin are impassable via rules.terrainSpeed), with
//   goal points snapped onto open ground and tile-by-tile waypoint following
//   near walls, so hulls route around city blocks and gorges instead of
//   grinding into them. Fire is squad-coordinated: one armour-aware focus
//   target, led for shell flight time, held until the turret is laid and the
//   lane is clear of walls and squadmates (friendly fire is real); light guns
//   prioritise drones (blinding missile carriers), hulls keep range bands,
//   face front armour to the enemy, spread against splash, dodge incoming
//   artillery, and rotate a fresh holder onto a point when its holder dies.

const FP = 65536;
const FULL = 4096;
const TAU = Math.PI * 2;
const TUNE = {
  draft: ["mbt", "mbt", "scout", "scout"],
  flankDelay: 0,        // ticks flank-apc spends at centre before peeling off
  screenFrac: 1.35,     // scout screen distance, in centre radii toward enemy
  mbtMoveFire: 20,      // tiles: MBT may fire on the move inside this range
};

let R = null, MAP = null, SIDE = 0;
let SPAWN = [0, 0], ESPAWN = [0, 0];
let OBJ = [], CENTRE = 0, OWNFLANK = 0, FARFLANK = 0;
let FIELDS = [], SPAWNFIELD = null;
let NEXTS = new Map(); // field -> Int32Array next-tile pointers (4-connected descent)
let PTS = {};           // snapped goal points
let ROLE = {};
let FAMILY = "nature";
let MEM = new Map();
let LASTPOS = {}, UNSTICK = {}, SMOKECD = {};

function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function angleTo(ax, ay, bx, by) { return Math.round((Math.atan2(by - ay, bx - ax) / TAU) * FULL) & (FULL - 1); }
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function tileAt(x, y) {
  const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
  if (tx < 0 || ty < 0 || tx >= MAP.width || ty >= MAP.height) return -1;
  return ty * MAP.width + tx;
}
function passableFP(x, y) {
  const i = tileAt(x, y);
  return i >= 0 && (R.terrainSpeed[MAP.terrain[i]] ?? 0) > 0;
}
function groundH(i) { return (MAP.ground ? MAP.ground[i] : MAP.heights[i]) || 0; }
function fieldAt(field, x, y) { const i = tileAt(x, y); return i < 0 ? Infinity : field[i]; }

function buildField(tx, ty) {
  const W = MAP.width, H = MAP.height, N = W * H;
  const field = new Float64Array(N).fill(Infinity); // Float32 rounding would make d > field[i] skip expansions
  if (!MAP._cost) {
    const cost = new Float32Array(N).fill(Infinity);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const i = y * W + x;
      const sp = (R.terrainSpeed[MAP.terrain[i]] ?? 0) / FP;
      if (sp <= 0) continue;
      let c = 1 / sp, walls = 0;
      if (x > 0 && (R.terrainSpeed[MAP.terrain[i - 1]] ?? 0) <= 0) walls++;
      if (x < W - 1 && (R.terrainSpeed[MAP.terrain[i + 1]] ?? 0) <= 0) walls++;
      if (y > 0 && (R.terrainSpeed[MAP.terrain[i - W]] ?? 0) <= 0) walls++;
      if (y < H - 1 && (R.terrainSpeed[MAP.terrain[i + W]] ?? 0) <= 0) walls++;
      c += walls * 0.5;
      if (MAP.terrain[i] === 1) c -= 0.08;
      cost[i] = c;
    }
    MAP._cost = cost;
  }
  const cost = MAP._cost;
  let seed = -1, bestD = Infinity;
  for (let dy = -4; dy <= 4; dy++) for (let dx = -4; dx <= 4; dx++) {
    const x = tx + dx, y = ty + dy;
    if (x < 0 || y < 0 || x >= W || y >= H) continue;
    const i = y * W + x;
    if (cost[i] === Infinity) continue;
    const d = dx * dx + dy * dy;
    if (d < bestD) { bestD = d; seed = i; }
  }
  if (seed < 0) return field;
  // dynamic heap: a tile can be pushed several times as its distance improves,
  // so a fixed-size heap would silently overflow and corrupt the field
  const heapD = [], heapI = [];
  const swap = (a, b) => {
    const td = heapD[a]; heapD[a] = heapD[b]; heapD[b] = td;
    const ti = heapI[a]; heapI[a] = heapI[b]; heapI[b] = ti;
  };
  const push = (d, i) => {
    heapD.push(d); heapI.push(i);
    let c = heapD.length - 1;
    while (c > 0) { const p = (c - 1) >> 1; if (heapD[p] <= heapD[c]) break; swap(p, c); c = p; }
  };
  field[seed] = 0; push(0, seed);
  while (heapD.length) {
    const d = heapD[0], i = heapI[0];
    const ld = heapD.pop(), li = heapI.pop();
    if (heapD.length) {
      heapD[0] = ld; heapI[0] = li;
      let c = 0;
      for (;;) { let m = c; const l = 2 * c + 1, r = l + 1;
        if (l < heapD.length && heapD[l] < heapD[m]) m = l;
        if (r < heapD.length && heapD[r] < heapD[m]) m = r;
        if (m === c) break;
        swap(m, c); c = m; }
    }
    if (d > field[i] + 1e-9) continue;
    const x = i % W, y = (i / W) | 0, gh = groundH(i);
    const relax = (j) => {
      const cj = cost[j];
      if (cj === Infinity) return;
      const nd = d + cj + Math.abs(groundH(j) - gh) * 0.004;
      if (nd < field[j]) { field[j] = nd; push(nd, j); }
    };
    if (x > 0) relax(i - 1);
    if (x < W - 1) relax(i + 1);
    if (y > 0) relax(i - W);
    if (y < H - 1) relax(i + W);
  }
  return field;
}

function buildNext(field) {
  const W = MAP.width, H = MAP.height, N = W * H;
  const next = new Int32Array(N).fill(-1);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x;
    if (!isFinite(field[i]) || field[i] === 0) continue;
    let bj = -1, bv = field[i];
    if (x > 0 && field[i - 1] < bv) { bv = field[i - 1]; bj = i - 1; }
    if (x < W - 1 && field[i + 1] < bv) { bv = field[i + 1]; bj = i + 1; }
    if (y > 0 && field[i - W] < bv) { bv = field[i - W]; bj = i - W; }
    if (y < H - 1 && field[i + W] < bv) { bv = field[i + W]; bj = i + W; }
    next[i] = bj;
  }
  return next;
}

// snap a desired goal point onto nearby open ground (never inside a building)
function snapPoint(x, y, field) {
  if (passableFP(x, y)) {
    // still prefer a tile with clearance if this one hugs walls on 2+ sides
    const i = tileAt(x, y), W = MAP.width;
    let walls = 0;
    for (const j of [i - 1, i + 1, i - W, i + W])
      if (j >= 0 && j < MAP.terrain.length && (R.terrainSpeed[MAP.terrain[j]] ?? 0) <= 0) walls++;
    if (walls < 2) return [x, y];
  }
  let best = [x, y], bs = Infinity;
  for (let dy = -4; dy <= 4; dy++) for (let dx = -4; dx <= 4; dx++) {
    const cx = x + dx * FP, cy = y + dy * FP;
    if (!passableFP(cx, cy)) continue;
    let s = Math.hypot(dx, dy) * 1.6;
    if (field) { const f = fieldAt(field, cx, cy); if (!isFinite(f)) continue; s += f * 0.02; }
    if (s < bs) { bs = s; best = [cx, cy]; }
  }
  return best;
}

function steerToward(u, spec, want, dGoal, stopDist) {
  const d = angDiff(u.heading, want);
  let thr = FP;
  const ad = Math.abs(d);
  if (ad > 900) thr = Math.round(FP * 0.12);
  else if (ad > 450) thr = Math.round(FP * 0.45);
  else if (ad > 220) thr = Math.round(FP * 0.75);
  if (dGoal !== undefined && stopDist !== undefined) {
    const slack = (dGoal - stopDist) / FP;
    if (slack < 2.5) thr = Math.min(thr, Math.round(FP * clamp(slack / 2.5, 0.18, 1)));
  }
  return { steer: clamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP), throttle: thr };
}

function driveField(u, spec, field, goalX, goalY, stopDist) {
  const dGoal = dist(u.x, u.y, goalX, goalY);
  if (dGoal <= stopDist) return null;
  if (u.kind === "drone") return steerToward(u, spec, angleTo(u.x, u.y, goalX, goalY), dGoal, stopDist);
  // Near impassable ground (city streets, bridge barricades) follow the
  // 4-connected descent chain tile by tile and slow for corners: a heavy
  // hull at full speed has a >3-tile turning radius and grinds into walls.
  const next = NEXTS.get(field);
  if (next) {
    const ti = tileAt(u.x, u.y), W = MAP.width;
    let wallsNear = false;
    if (ti >= 0) {
      const tx = ti % W, ty = (ti / W) | 0;
      outer: for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) {
        const x = tx + dx, y = ty + dy;
        if (x < 0 || y < 0 || x >= W || y >= MAP.height) continue;
        if ((R.terrainSpeed[MAP.terrain[y * W + x]] ?? 0) <= 0) { wallsNear = true; break outer; }
      }
    }
    if (wallsNear && ti >= 0 && isFinite(field[ti]) && field[ti] > 2.5) {
      let i = ti, wp = null, prevDir = -1, travelled = 0, cx = u.x, cy = u.y;
      for (let step = 0; step < 8; step++) {
        const j = next[i];
        if (j < 0) break;
        const wx = ((j % W) + 0.5) * FP, wy = (((j / W) | 0) + 0.5) * FP;
        const dir = j - i;
        if (prevDir !== -1 && dir !== prevDir && travelled > 1.3 * FP) { wp = [wx, wy]; break; }
        wp = [wx, wy];
        travelled += dist(cx, cy, wx, wy); cx = wx; cy = wy; prevDir = dir; i = j;
        if (travelled > 3.1 * FP) break;
      }
      if (wp) {
        const want = angleTo(u.x, u.y, wp[0], wp[1]);
        const ord = steerToward(u, spec, want, dGoal, stopDist);
        const ad = Math.abs(angDiff(u.heading, want));
        const cap = ad > 700 ? 0.15 : ad > 420 ? 0.35 : ad > 240 ? 0.55 : ad > 120 ? 0.8 : 1;
        ord.throttle = Math.min(ord.throttle, Math.round(FP * cap));
        return ord;
      }
    }
  }
  const look = 2.6 * FP;
  let bestA = angleTo(u.x, u.y, goalX, goalY), bestS = Infinity;
  const here = fieldAt(field, u.x, u.y);
  for (let k = 0; k < 16; k++) {
    const a = (k / 16) * TAU;
    const cx = u.x + Math.cos(a) * look, cy = u.y + Math.sin(a) * look;
    if (!passableFP(cx, cy)) continue;
    if (!passableFP(u.x + Math.cos(a) * look * 0.5, u.y + Math.sin(a) * look * 0.5)) continue;
    if (!passableFP(u.x + Math.cos(a) * look * 0.25, u.y + Math.sin(a) * look * 0.25)) continue;
    if (!passableFP(u.x + Math.cos(a) * look * 0.75, u.y + Math.sin(a) * look * 0.75)) continue;
    let s = fieldAt(field, cx, cy);
    if (!isFinite(s)) continue;
    if (dGoal < 14 * FP) s += dist(cx, cy, goalX, goalY) / FP * 0.55;
    s += Math.abs(angDiff(u.heading, Math.round(a / TAU * FULL) & (FULL - 1))) / FULL * 1.1;
    if (s < bestS) { bestS = s; bestA = Math.round(a / TAU * FULL) & (FULL - 1); }
  }
  if (!isFinite(bestS)) {
    // every lookahead is walled: turn toward the goal in place, don't grind
    const want = angleTo(u.x, u.y, goalX, goalY);
    const d = angDiff(u.heading, want);
    return { steer: clamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP),
      throttle: Math.abs(d) < 200 ? Math.round(FP * 0.35) : 0 };
  }
  if (bestS > here + 6) bestA = angleTo(u.x, u.y, goalX, goalY);
  return steerToward(u, spec, bestA, dGoal, stopDist);
}

// drive toward a dynamic point (a contact) with wall-aware candidate steering
function drivePoint(u, spec, tx, ty, stopDist) {
  const dGoal = dist(u.x, u.y, tx, ty);
  if (dGoal <= stopDist) return null;
  const look = 2.2 * FP;
  let bestA = angleTo(u.x, u.y, tx, ty), bestS = Infinity;
  for (let k = 0; k < 16; k++) {
    const a = (k / 16) * TAU;
    const cx = u.x + Math.cos(a) * look, cy = u.y + Math.sin(a) * look;
    if (!passableFP(cx, cy)) continue;
    if (!passableFP(u.x + Math.cos(a) * look * 0.5, u.y + Math.sin(a) * look * 0.5)) continue;
    let sc = dist(cx, cy, tx, ty) / FP;
    sc += Math.abs(angDiff(u.heading, Math.round(a / TAU * FULL) & (FULL - 1))) / FULL * 2.2;
    if (sc < bestS) { bestS = sc; bestA = Math.round(a / TAU * FULL) & (FULL - 1); }
  }
  if (!isFinite(bestS)) {
    const d = angDiff(u.heading, bestA);
    return { steer: clamp(Math.round((d / Math.max(1, spec.turnRate)) * FP), -FP, FP), throttle: 0 };
  }
  const ord = steerToward(u, spec, bestA, dGoal, stopDist);
  const ad = Math.abs(angDiff(u.heading, bestA));
  const cap = ad > 700 ? 0.15 : ad > 420 ? 0.35 : ad > 240 ? 0.55 : ad > 120 ? 0.8 : 1;
  ord.throttle = Math.min(ord.throttle, Math.round(FP * cap));
  return ord;
}

function laneClear(u, tx, ty) {
  const d = dist(u.x, u.y, tx, ty);
  const steps = Math.max(2, Math.floor(d / FP / 0.8));
  const ui = tileAt(u.x, u.y), ti = tileAt(tx, ty);
  const uh = ui >= 0 ? groundH(ui) : 0, th = ti >= 0 ? groundH(ti) : 0;
  for (let s = 1; s < steps; s++) {
    const t = s / steps;
    const i = tileAt(u.x + (tx - u.x) * t, u.y + (ty - u.y) * t);
    if (i < 0) return false;
    const cls = MAP.terrain[i];
    const lineH = uh + (th - uh) * t + 5;
    if (cls === 6 || cls === 8) { if (MAP.heights[i] > lineH + 4) return false; }
    else if (groundH(i) > lineH + 22) return false;
  }
  return true;
}

function friendlyInLane(u, tx, ty, units) {
  const dx = tx - u.x, dy = ty - u.y, len2 = dx * dx + dy * dy;
  if (!len2) return false;
  for (const f of units) {
    if (!f.alive || f.id === u.id || f.kind === "drone") continue;
    const t = ((f.x - u.x) * dx + (f.y - u.y) * dy) / len2;
    if (t < 0.04 || t > 0.96) continue;
    if (dist(f.x, f.y, u.x + dx * t, u.y + dy * t) < 1.15 * FP) return true;
  }
  return false;
}

const KIND_VALUE = { mbt: 46, missile: 52, artillery: 48, apc: 38, engineer: 34, scout: 30, drone: 44 };
// expected direct damage of a gun vs a kind, averaging side armour (facing unknown)
function expDmg(gun, kind) {
  const spec = R.units[kind];
  if (!spec) return gun.damage;
  if (kind === "drone") return gun.antiAir ? gun.damage * 2 : 0;
  return Math.max(1, gun.damage - spec.armor[1]);
}

globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const pick = TUNE.draft;
    const cost = pick.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
    return cost <= d.budget && pick.every(k => d.roster.includes(k)) ? pick.slice() : undefined;
  },

  hello(h) {
    R = h.rules; MAP = h.map; SIDE = h.side;
    FAMILY = MAP.family || "nature";
    OBJ = h.objectives || [];
    const sp = MAP.spawns[SIDE], ep = MAP.spawns[1 - SIDE];
    SPAWN = [(sp[0] + 0.5) * FP, (sp[1] + 0.5) * FP];
    ESPAWN = [(ep[0] + 0.5) * FP, (ep[1] + 0.5) * FP];
    CENTRE = 0; let bestW = -1;
    OBJ.forEach((o, i) => { if (o.weight > bestW) { bestW = o.weight; CENTRE = i; } });
    const flanks = OBJ.map((o, i) => i).filter(i => i !== CENTRE);
    flanks.sort((a, b) => dist(SPAWN[0], SPAWN[1], OBJ[a].x, OBJ[a].y) -
      dist(SPAWN[0], SPAWN[1], OBJ[b].x, OBJ[b].y));
    OWNFLANK = flanks.length ? flanks[0] : CENTRE;
    FARFLANK = flanks.length > 1 ? flanks[1] : CENTRE;
    FIELDS = OBJ.map(o => buildField(Math.floor(o.x / FP), Math.floor(o.y / FP)));
    SPAWNFIELD = buildField(sp[0], sp[1]);
    NEXTS = new Map();
    for (const f of [...FIELDS, SPAWNFIELD]) NEXTS.set(f, buildNext(f));
    const toward = (obj, pt, frac, perp) => {
      let dx = pt[0] - obj.x, dy = pt[1] - obj.y;
      const len = Math.hypot(dx, dy) || 1; dx /= len; dy /= len;
      const r = (obj.radius || 5 * FP) * frac;
      const px = perp ? -dy * perp * FP : 0, py = perp ? dx * perp * FP : 0;
      return [obj.x + dx * r + px, obj.y + dy * r + py];
    };
    const c = OBJ[CENTRE], ow = OBJ[OWNFLANK], fa = OBJ[FARFLANK];
    PTS = {
      centreApc: snapPoint(...toward(c, SPAWN, 0.45), FIELDS[CENTRE]),
      centreApc2: snapPoint(...toward(c, SPAWN, 0.15, 2.5), FIELDS[CENTRE]),
      anchor: snapPoint(...toward(c, ESPAWN, 0.62), FIELDS[CENTRE]),
      anchor2: snapPoint(...toward(c, ESPAWN, 0.5, -3), FIELDS[CENTRE]),
      ownFlank: snapPoint(...toward(ow, SPAWN, 0.4), FIELDS[OWNFLANK]),
      ownFlankIn: snapPoint(...toward(ow, ESPAWN, 0.55), FIELDS[OWNFLANK]),
      farFlank: snapPoint(...toward(fa, SPAWN, 0.35), FIELDS[FARFLANK]),
      screen: snapPoint(...toward(c, ESPAWN, TUNE.screenFrac), FIELDS[CENTRE]),
      standoff: snapPoint(...toward(c, SPAWN, 2.6), FIELDS[CENTRE]),
      centreMid: snapPoint(c.x, c.y, FIELDS[CENTRE]),
    };
    if (FAMILY === "city") PTS.screen = snapPoint(...toward(c, ESPAWN, 0.95), FIELDS[CENTRE]);
    ROLE = {}; MEM = new Map(); LASTPOS = {}; UNSTICK = {}; SMOKECD = {};
    const counts = {};
    for (const u of h.units) {
      const n = counts[u.kind] = (counts[u.kind] || 0) + 1;
      if (u.kind === "apc") ROLE[u.id] = n === 1 ? "centre-apc" : "flank-apc";
      else if (u.kind === "mbt") ROLE[u.id] = n === 1 ? "anchor" : "anchor2";
      else if (u.kind === "scout") ROLE[u.id] = n === 1 ? "scout" : "flank-scout";
      else ROLE[u.id] = u.kind; // missile / artillery / drone / engineer
    }
  },

  tick(o) {
    const tick = o.tick;
    const alive = o.units.filter(u => u.alive);
    const scoreDiff = (o.score[SIDE] || 0) - (o.score[1 - SIDE] || 0);
    const remaining = Math.max(0, (R.maxTicks || 4800) - tick);
    for (const c of o.contacts)
      MEM.set(c.id, { id: c.id, x: c.x, y: c.y, kind: c.kind, hpFrac: c.hpFrac,
        tick, heading: c.heading, speed: c.speed });
    for (const [id, m] of MEM) if (tick - m.tick > 420) MEM.delete(id);
    const contacts = o.contacts;

    // squad focus target
    let focus = null, focusScore = -Infinity;
    for (const c of contacts) {
      let shooters = 0, nearest = Infinity, dmg = 0;
      for (const u of alive) {
        const g = R.units[u.kind].gun;
        const d = dist(u.x, u.y, c.x, c.y);
        nearest = Math.min(nearest, d);
        if (g.mode === "direct" && d <= g.maxRange * 1.05) {
          const e = expDmg(g, c.kind);
          if (e > 1) { shooters++; dmg += e; }
        }
        if (u.kind === "missile" && d <= g.maxRange) { shooters++; dmg += 60; }
        if (u.kind === "artillery" && d >= g.minRange && d <= g.maxRange) dmg += 30;
      }
      if (shooters === 0 && nearest > 34 * FP) continue;
      const hp = (c.hpFrac / FP) * (R.units[c.kind]?.hp || 100);
      let s = (KIND_VALUE[c.kind] || 30) * 2.2 - hp * 0.55 + shooters * 14 +
        dmg * 0.35 - nearest / FP * 0.7;
      if (c.kind === "drone") s += 26;
      if (hp <= 46) s += 34;
      if (hp <= 12) s += 30;
      if (s > focusScore) { focusScore = s; focus = c; }
    }

    const objs = o.objectives && o.objectives.length ? o.objectives : OBJ;
    const centreObj = objs[CENTRE], ownObj = objs[OWNFLANK], farObj = objs[FARFLANK];
    const heldByUs = (ob) => ob && ob.owner === SIDE && ob.state === "held";
    const centreHeld = heldByUs(centreObj), ownHeld = heldByUs(ownObj);
    const centreContested = centreObj && centreObj.state === "contested";
    const roleAlive = {};
    for (const u of alive) roleAlive[ROLE[u.id]] = u;
    const centreApc = roleAlive["centre-apc"], flankApc = roleAlive["flank-apc"];
    const threatNear = (obj, rad) => {
      let n = 0;
      for (const m of MEM.values())
        if (tick - m.tick <= 240 && dist(m.x, m.y, obj.x, obj.y) < rad * FP) n++;
      return n;
    };
    const cObj = OBJ[CENTRE], oObj = OBJ[OWNFLANK], fObj = OBJ[FARFLANK];
    const desperate = scoreDiff < -600 && remaining < 1500;

    const orders = [];
    for (const u of alive) {
      const spec = R.units[u.kind], gun = spec.gun;
      const role = ROLE[u.id] || "support";
      const order = { id: u.id };
      const hpFrac = u.hp / Math.max(1, u.maxHp);

      // target selection
      let target = null, targetD = Infinity;
      const canShoot = (c) => (gun.mode === "direct" && expDmg(gun, c.kind) > 0) ||
        u.kind === "missile" || u.kind === "artillery";
      if (focus && canShoot(focus)) {
        const d = dist(u.x, u.y, focus.x, focus.y);
        const reach = u.kind === "artillery" ? gun.maxRange : gun.maxRange * 1.25;
        if (d <= reach && (u.kind !== "artillery" || d >= gun.minRange * 0.8)) { target = focus; targetD = d; }
      }
      if (!target) {
        let bs = -Infinity;
        for (const c of contacts) {
          if (!canShoot(c)) continue;
          const d = dist(u.x, u.y, c.x, c.y);
          if (d > gun.maxRange * 1.3) continue;
          if (u.kind === "artillery" && d < gun.minRange) continue;
          const hp = (c.hpFrac / FP) * (R.units[c.kind]?.hp || 100);
          let s = (KIND_VALUE[c.kind] || 30) - hp * 0.4 - d / FP * 0.8 +
            (gun.mode === "direct" ? expDmg(gun, c.kind) * 0.8 : 20);
          if (c.kind === "drone" && gun.antiAir) s += 40;
          if (s > bs) { bs = s; target = c; targetD = d; }
        }
      }
      const nearestGround = contacts.filter(c => c.kind !== "drone")
        .reduce((m, c) => Math.min(m, dist(u.x, u.y, c.x, c.y)), Infinity);
      const nearestAA = contacts.filter(c => R.units[c.kind]?.gun?.antiAir ||
        R.units[c.kind]?.secondary?.antiAir)
        .reduce((m, c) => Math.min(m, dist(u.x, u.y, c.x, c.y)), Infinity);

      // goal: [field, x, y, stopDist]
      let goal = null;
      const crippled = hpFrac < 0.22 && nearestGround < 22 * FP &&
        role !== "centre-apc" && !(centreContested && role.startsWith("anchor"));
      if (crippled) goal = [SPAWNFIELD, SPAWN[0], SPAWN[1], 3 * FP];
      else if (role === "centre-apc" || (role === "flank-apc" && !centreApc) ||
               (role === "flank-scout" && !centreApc && !flankApc && !roleAlive["anchor"])) {
        goal = [FIELDS[CENTRE], PTS.centreApc[0], PTS.centreApc[1], 0.8 * FP];
      } else if (role === "flank-apc") {
        const centreThreat = threatNear(cObj, 20);
        if (tick < TUNE.flankDelay) goal = [FIELDS[CENTRE], PTS.centreApc2[0], PTS.centreApc2[1], 0.8 * FP];
        else if ((centreContested || (centreThreat >= 2 && !centreHeld) || desperate) && tick > 500)
          goal = [FIELDS[CENTRE], PTS.centreApc2[0], PTS.centreApc2[1], 0.8 * FP];
        else if (ownHeld && tick > 2400 && scoreDiff < 0 && threatNear(oObj, 18) === 0)
          goal = [FIELDS[FARFLANK], PTS.farFlank[0], PTS.farFlank[1], 0.8 * FP];
        else goal = [FIELDS[OWNFLANK], PTS.ownFlank[0], PTS.ownFlank[1], 0.8 * FP];
      } else if (role === "anchor" || role === "anchor2") {
        const pt = role === "anchor" ? PTS.anchor : PTS.anchor2;
        if (!centreApc && !flankApc && role === "anchor")
          goal = [FIELDS[CENTRE], PTS.centreApc[0], PTS.centreApc[1], 0.8 * FP];
        else if (centreHeld && threatNear(oObj, 16) >= 1 && !ownHeld && tick > 700 && role === "anchor2")
          goal = [FIELDS[OWNFLANK], PTS.ownFlankIn[0], PTS.ownFlankIn[1], 0.8 * FP];
        else goal = [FIELDS[CENTRE], pt[0], pt[1], 0.8 * FP];
      } else if (role === "flank-scout") {
        if (FAMILY === "city" && tick < 1800 && !(centreHeld && threatNear(cObj, 22) === 0))
          goal = [FIELDS[CENTRE], PTS.centreApc2[0], PTS.centreApc2[1], 0.8 * FP];
        else if (centreApc || flankApc || roleAlive["anchor"]) goal = [FIELDS[OWNFLANK], PTS.ownFlank[0], PTS.ownFlank[1], 0.8 * FP];
        else goal = [FIELDS[CENTRE], PTS.centreApc[0], PTS.centreApc[1], 0.8 * FP];
      } else if (role === "scout") {
        if (!centreApc && !flankApc && !roleAlive["anchor"])
          goal = [FIELDS[CENTRE], PTS.centreApc[0], PTS.centreApc[1], 0.8 * FP];
        else if (centreObj && centreObj.owner === 1 - SIDE && centreObj.state === "held" &&
                 !centreApc && hpFrac > 0.5)
          goal = [FIELDS[CENTRE], PTS.centreMid[0], PTS.centreMid[1], 0.8 * FP]; // contest
        else if (tick > 420 && farObj && farObj.owner !== SIDE && nearestGround > 20 * FP &&
                 threatNear(fObj, 22) === 0 && scoreDiff <= 400 && hpFrac > 0.55 && !desperate)
          goal = [FIELDS[FARFLANK], PTS.farFlank[0], PTS.farFlank[1], 0.8 * FP];
        else goal = [FIELDS[CENTRE], PTS.screen[0], PTS.screen[1], 1.2 * FP];
      } else if (role === "missile" || role === "artillery") {
        goal = [FIELDS[CENTRE], PTS.standoff[0], PTS.standoff[1], 1 * FP];
        if (nearestGround < (u.kind === "artillery" ? 13 : 10) * FP)
          goal = [SPAWNFIELD, SPAWN[0], SPAWN[1], 3 * FP];
      } else if (role === "drone") {
        goal = [FIELDS[CENTRE], PTS.screen[0], PTS.screen[1], 1.5 * FP];
      } else if (role === "engineer") {
        goal = [FIELDS[CENTRE], PTS.centreApc2[0], PTS.centreApc2[1], 0.8 * FP];
      } else {
        goal = [FIELDS[CENTRE], PTS.centreMid[0], PTS.centreMid[1], 1 * FP];
      }

      // movement
      const targetLane = target && targetD < 36 * FP ? laneClear(u, target.x, target.y) : false;
      let moveOrder = null;
      const inBand = target && targetD <= gun.maxRange && targetD >= (gun.minRange || 0);
      const wantRange = u.kind === "mbt" ? 21 * FP : u.kind === "apc" ? 10.5 * FP : 13 * FP;
      const insideAssigned =
        (goal && goal[0] === FIELDS[CENTRE] && dist(u.x, u.y, cObj.x, cObj.y) <= (cObj.radius || 5 * FP)) ||
        (goal && goal[0] === FIELDS[OWNFLANK] && dist(u.x, u.y, oObj.x, oObj.y) <= (oObj.radius || 5 * FP)) ||
        (goal && goal[0] === FIELDS[FARFLANK] && dist(u.x, u.y, fObj.x, fObj.y) <= (fObj.radius || 5 * FP));
      let dodge = null;
      for (const inc of o.incoming || []) {
        if (dist(u.x, u.y, inc.x, inc.y) < 4.2 * FP && inc.ticks < 30) {
          const a = angleTo(inc.x, inc.y, u.x, u.y) + 1024;
          dodge = [u.x + Math.cos(a / FULL * TAU) * 7 * FP, u.y + Math.sin(a / FULL * TAU) * 7 * FP];
          break;
        }
      }
      if (!o.canMove) moveOrder = null;
      else if (dodge && u.kind !== "drone" && passableFP(dodge[0], dodge[1]))
        moveOrder = steerToward(u, spec, angleTo(u.x, u.y, dodge[0], dodge[1]));
      else if (u.kind === "drone" && nearestAA < 15 * FP) {
        // flee anti-air, keep spotting from range
        let nc = null, nd = Infinity;
        for (const c of contacts) { const d = dist(u.x, u.y, c.x, c.y); if (d < nd) { nd = d; nc = c; } }
        moveOrder = nc ? steerToward(u, spec, angleTo(nc.x, nc.y, u.x, u.y)) : null;
      } else if (target && nearestGround < wantRange * 0.62 && !insideAssigned &&
                 u.kind !== "mbt" && u.kind !== "drone" &&
                 passableFP(u.x - Math.cos(u.heading / FULL * TAU) * 2.5 * FP,
                            u.y - Math.sin(u.heading / FULL * TAU) * 2.5 * FP)) {
        const d = angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y));
        moveOrder = { steer: clamp(Math.round(d / Math.max(1, spec.turnRate) * FP), -FP, FP), throttle: -FP };
      } else if (target && !targetLane && targetD < gun.maxRange * 1.05 &&
                 u.kind !== "drone" && !insideAssigned) {
        moveOrder = drivePoint(u, spec, target.x, target.y, wantRange * 0.8);
      } else if (target && inBand && targetLane && (insideAssigned ||
                 (u.kind === "mbt" && dist(u.x, u.y, cObj.x, cObj.y) < 26 * FP))) {
        const d = angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y));
        moveOrder = { steer: clamp(Math.round(d / Math.max(1, spec.turnRate) * FP), -FP, FP), throttle: 0 };
        if (goal && dist(u.x, u.y, goal[1], goal[2]) > 3.4 * FP && !insideAssigned)
          moveOrder = driveField(u, spec, goal[0], goal[1], goal[2], goal[3]);
      } else if (goal) {
        moveOrder = driveField(u, spec, goal[0], goal[1], goal[2], goal[3]);
        if (!moveOrder && target) {
          const d = angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y));
          moveOrder = { steer: clamp(Math.round(d / Math.max(1, spec.turnRate) * FP), -FP, FP), throttle: 0 };
        }
      }
      if (moveOrder && moveOrder.throttle > 0 && u.kind !== "drone") {
        for (const f of alive) {
          if (f.id === u.id || f.kind === "drone") continue;
          const d = dist(u.x, u.y, f.x, f.y);
          const awayA = angleTo(f.x, f.y, u.x, u.y);
          if (d < 2.6 * FP && d > 0 &&
              passableFP(u.x + Math.cos(awayA / FULL * TAU) * 1.8 * FP,
                         u.y + Math.sin(awayA / FULL * TAU) * 1.8 * FP))
            moveOrder.steer = clamp(moveOrder.steer +
              Math.round(angDiff(u.heading, awayA) / FULL * FP * 1.6), -FP, FP);
        }
      }
      const lp = LASTPOS[u.id];
      if (lp && tick - lp.tick >= 24) {
        if (moveOrder && moveOrder.throttle > FP * 0.4 &&
            dist(u.x, u.y, lp.x, lp.y) < 0.35 * FP && o.canMove) UNSTICK[u.id] = tick + 14;
        LASTPOS[u.id] = { x: u.x, y: u.y, tick };
      } else if (!lp) LASTPOS[u.id] = { x: u.x, y: u.y, tick };
      if (UNSTICK[u.id] && tick < UNSTICK[u.id] && o.canMove && u.kind !== "drone")
        moveOrder = { throttle: -Math.round(FP * 0.8), steer: (UNSTICK[u.id] - tick > 7 ? 0 : (u.id % 2 ? FP : -FP)) };
      if (moveOrder) { order.throttle = moveOrder.throttle; order.steer = moveOrder.steer; }

      // weapons
      if (u.kind === "missile") {
        if (target && target.kind !== "drone") {
          order.target = target.id;
          order.aimAt = [target.x, target.y];
          const locked = u.lockTarget === target.id && u.lockTicks >= (gun.lockTicks || 50);
          if (locked && u.reload === 0 && targetD >= gun.minRange && targetD <= gun.maxRange &&
              (u.ammo < 0 || u.ammo > 0)) order.fire = true;
        }
      } else if (u.kind === "artillery") {
        if (target && u.reload === 0 && targetD >= gun.minRange && targetD <= gun.maxRange &&
            (u.ammo < 0 || u.ammo > 0)) {
          const flightTicks = 40 + targetD / FP * 1; // 2s + 0.05s/tile at 20Hz
          const aimX = Math.round(target.x + Math.cos(target.heading / FULL * TAU) * target.speed * flightTicks);
          const aimY = Math.round(target.y + Math.sin(target.heading / FULL * TAU) * target.speed * flightTicks);
          let friendlyNear = false;
          for (const f of alive) if (dist(f.x, f.y, aimX, aimY) < 4.5 * FP) friendlyNear = true;
          if (!friendlyNear) order.fire = [aimX, aimY];
        }
        if (spec.secondary && u.reload2 === 0 && nearestGround <= spec.secondary.maxRange)
          order.fire = true;
      } else if (u.kind === "engineer") {
        if (spec.secondary && u.reload2 === 0 && nearestGround <= spec.secondary.maxRange) {
          // MG fires along hull: only when roughly facing the enemy
          let nc = null, nd = Infinity;
          for (const c of contacts) { const d = dist(u.x, u.y, c.x, c.y); if (d < nd) { nd = d; nc = c; } }
          if (nc && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, nc.x, nc.y))) < 220) order.fire = true;
        }
        const ch = u.charges || {};
        if (ch.smoke > 0 && tick > (SMOKECD[u.id] || 0) && nearestGround < 17 * FP &&
            (hpFrac < 0.75 || centreContested)) {
          order.ability = "smoke"; SMOKECD[u.id] = tick + 320;
        } else if (ch.mine > 0 && insideAssigned && tick > 500 && tick < 1400 &&
                   nearestGround > 18 * FP && (o.mines || []).length < 2) {
          order.ability = "mine";
        }
      } else if (target && gun.mode === "direct") {
        const shellSpeed = gun.shellSpeed || 2 * FP;
        const flight = targetD / shellSpeed;
        const aimX = Math.round(target.x + Math.cos(target.heading / FULL * TAU) * target.speed * flight * 0.92);
        const aimY = Math.round(target.y + Math.sin(target.heading / FULL * TAU) * target.speed * flight * 0.92);
        order.aimAt = [aimX, aimY];
        const aimed = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, aimX, aimY))) <=
          Math.max(gun.aimTolerance, 14);
        let fireOk = u.reload === 0 && aimed && targetD <= gun.maxRange &&
          targetD >= (gun.minRange || 0) && expDmg(gun, target.kind) > 0;
        if (fireOk && u.kind === "mbt") {
          if (Math.abs(u.speed) > spec.maxSpeed * 0.55 && targetD > TUNE.mbtMoveFire * FP) fireOk = false;
          if (targetD > 26 * FP && Math.abs(target.speed) > 9000) fireOk = false;
          if (u.ammo >= 0 && u.ammo <= 3 && targetD > 20 * FP) fireOk = false;
          // don't spend a 45-dmg shell on a 1-dmg-effective shot
          if (expDmg(gun, target.kind) <= 2) fireOk = false;
        }
        if (fireOk && (u.kind === "scout" || u.kind === "apc") &&
            expDmg(gun, target.kind) <= 1 && target.kind !== "drone" &&
            (target.hpFrac / FP) * (R.units[target.kind]?.hp || 100) > 8) fireOk = false;
        if (fireOk && !laneClear(u, aimX, aimY)) fireOk = false;
        if (fireOk && friendlyInLane(u, aimX, aimY, alive)) fireOk = false;
        if (fireOk) order.fire = true;
      } else if (gun.mode === "direct") {
        let nc = null, nd = Infinity;
        for (const c of contacts) { const d = dist(u.x, u.y, c.x, c.y); if (d < nd) { nd = d; nc = c; } }
        order.aimAt = nc ? [nc.x, nc.y]
          : [Math.round((u.x + ESPAWN[0]) / 2), Math.round((u.y + ESPAWN[1]) / 2)];
      }
      orders.push(order);
    }
    return { units: orders };
  },
};
