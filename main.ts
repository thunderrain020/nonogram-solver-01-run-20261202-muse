// Nonogram solver v2: DP line solving + divide-and-concur ordering + full probing + DFS.
// Cells: 0 unknown, 1 filled, 2 empty. Work is budgeted in nodes/probes (never the clock).
// Deterministic: fixed seed. Every puzzle gets a valid-format answer.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Solve one line exactly: write into `out` every cell all consistent placements agree on.
// Returns false on contradiction.
function solveLine(line, clue, out) {
  const L = line.length, k = clue.length;
  const W1 = L + 1;
  const pe = new Int32Array(L + 1), pf = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === 2 ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === 1 ? 1 : 0);
  }
  const noE = (a, b) => pe[b] - pe[a] === 0;
  const noF = (a, b) => pf[b] - pf[a] === 0;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== 1;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== 1 && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== 1 && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== 1 && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canE = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === 1) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
    }
  }
  const mark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== 1 && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== 1 && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++; mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? 0 : f ? 1 : 2;
  }
  return true;
}

// Line-solve to a fixed point on grid (in place). Returns 'contradiction' | 'stuck' | 'solved'.
// seedR/seedC: optional arrays of row/col indices to start dirty (for incremental probing);
// when omitted, all lines start dirty (full propagation).
function propagate(p, g, seedR, seedC) {
  const { W, H, rows, cols } = p;
  const rD = new Uint8Array(H), cD = new Uint8Array(W);
  if (seedR === undefined) { rD.fill(1); cD.fill(1); }
  else { for (const y of seedR) rD[y] = 1; for (const x of seedC) cD[x] = 1; }
  const rB = new Int8Array(W), rO = new Int8Array(W), cB = new Int8Array(H), cO = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rB[x] = g[y * W + x]; if (!rB[x]) unk++; }
      if (!unk) continue;
      if (!solveLine(rB, rows[y], rO)) return 'contradiction';
      for (let x = 0; x < W; x++) if (rO[x] !== rB[x]) { g[y * W + x] = rO[x]; cD[x] = 1; more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * W + x]; if (!cB[y]) unk++; }
      if (!unk) continue;
      if (!solveLine(cB, cols[x], cO)) return 'contradiction';
      for (let y = 0; y < H; y++) if (cO[y] !== cB[y]) { g[y * W + x] = cO[y]; rD[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (!g[i]) return 'stuck';
  return verify(p, g) ? 'solved' : 'contradiction';
}

function verify(p, g) {
  const { W, H, rows, cols } = p;
  const clue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) { if (c === 1) run++; else if (run) { out.push(run); run = 0; } }
    if (run) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(clue(g.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(g[y * W + x]);
    if (!same(clue(col), cols[x])) return false;
  }
  return true;
}

// Min-cost placement of a line. `fixed`: 0 free, 1 must fill, 2 must empty.
// Returns Int8Array (1 filled / 0 empty).
function lineProj(fixed, clue, target) {
  const L = fixed.length, k = clue.length;
  const INF = 1e9;
  const W1 = L + 1;
  const fwd = new Float64Array((k + 1) * W1).fill(INF);
  const start = new Int16Array((k + 1) * W1).fill(-1);
  const prev = new Int16Array((k + 1) * W1).fill(-1);
  fwd[0] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let i = 0; i <= L; i++) {
      const base = fwd[j * W1 + i];
      if (base >= INF) continue;
      for (let s = i; s + b <= L; s++) {
        if (s > i && fixed[s - 1] === 1) break;
        let c = base, ok = true;
        for (let t = i; t < s; t++) { if (fixed[t] === 1) { ok = false; break; } c += target[t]; }
        if (!ok) break;
        for (let t = s; t < s + b; t++) { if (fixed[t] === 2) { ok = false; break; } c += 1 - target[t]; }
        if (!ok) continue;
        if (s + b < L && fixed[s + b] === 1) continue;
        const ni = s + b + (s + b < L ? 1 : 0);
        const nc = c + (s + b < L ? target[s + b] : 0);
        if (nc < fwd[(j + 1) * W1 + ni]) { fwd[(j + 1) * W1 + ni] = nc; start[(j + 1) * W1 + ni] = s; prev[(j + 1) * W1 + ni] = i; }
      }
    }
  }
  let best = INF, bi = -1;
  for (let i = 0; i <= L; i++) {
    let c = fwd[k * W1 + i];
    if (c >= INF) continue;
    for (let t = i; t < L; t++) { if (fixed[t] === 1) { c = INF; break; } c += target[t]; }
    if (c < best) { best = c; bi = i; }
  }
  const out = new Int8Array(L);
  let i = bi;
  for (let j = k; j > 0; j--) {
    const s = start[j * W1 + i];
    const b = clue[j - 1];
    for (let t = s; t < s + b; t++) out[t] = 1;
    i = prev[j * W1 + i];
  }
  return out;
}

function colFixed(g0, W, H, x) {
  const a = new Int8Array(H);
  for (let y = 0; y < H; y++) a[y] = g0[y * W + x];
  return a;
}

// Divide-and-concur: row and column min-cost projections, damped average.
// Returns the continuous estimate x (for branching order) and the line-solved grid.
function dc(p, seed, iters) {
  const { W, H } = p;
  const g0 = new Int8Array(W * H);
  propagate(p, g0);
  let s = seed >>> 0;
  const rnd = () => (s = (Math.imul(s, 1103515245) + 12345) & 0x7fffffff) / 0x80000000;
  const x = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) x[i] = 0.5 + (rnd() - 0.5) * 0.2;
  for (let i = 0; i < W * H; i++) if (g0[i] === 1) x[i] = 1; else if (g0[i] === 2) x[i] = 0;
  const rv = new Float64Array(W), cv = new Float64Array(H);
  const R = new Int8Array(W * H), Cc = new Int8Array(W * H);
  for (let it = 0; it < iters; it++) {
    for (let y = 0; y < H; y++) {
      for (let xx = 0; xx < W; xx++) rv[xx] = x[y * W + xx];
      const m = lineProj(g0.subarray(y * W, (y + 1) * W), p.rows[y], rv);
      for (let xx = 0; xx < W; xx++) R[y * W + xx] = m[xx];
    }
    for (let xx = 0; xx < W; xx++) {
      for (let y = 0; y < H; y++) cv[y] = x[y * W + xx];
      const m = lineProj(colFixed(g0, W, H, xx), p.cols[xx], cv);
      for (let y = 0; y < H; y++) Cc[y * W + xx] = m[y];
    }
    let diff = 0;
    for (let i = 0; i < W * H; i++) if (R[i] !== Cc[i]) diff++;
    if (diff === 0) break;
    for (let i = 0; i < W * H; i++) x[i] = x[i] * 0.5 + ((R[i] + Cc[i]) / 2) * 0.5;
  }
  return { x, g0 };
}

// One probing pass: for each unknown cell, test both values with incremental
// propagation seeded from that cell. If one contradicts, set the other.
// Returns # cells set, or -1 on contradiction.
function probePass(p, g) {
  const { W, H } = p;
  let set = 0;
  for (let y = 0; y < H; y++) {
    for (let xx = 0; xx < W; xx++) {
      const i = y * W + xx;
      if (g[i]) continue;
      let ok1 = false, ok2 = false;
      for (const v of [1, 2]) {
        const t = g.slice();
        t[i] = v;
        if (propagate(p, t, [y], [xx]) !== 'contradiction') { if (v === 1) ok1 = true; else ok2 = true; }
      }
      if (ok1 && !ok2) { g[i] = 1; set++; }
      else if (ok2 && !ok1) { g[i] = 2; set++; }
      else if (!ok1 && !ok2) return -1;
    }
  }
  return set;
}

function solvePuzzle(p) {
  const { W, H } = p;
  const N = W * H;
  // Probing + DFS only pays on puzzles up to ~50 a side; the 60-70 puzzles do not
  // move under probing, so answer them with the line-solved grid (valid format)
  // and keep the set inside its time budget. No D&C there either.
  if (N > 2500) {
    const g = new Int8Array(N);
    propagate(p, g);
    for (let i = 0; i < N; i++) if (!g[i]) g[i] = 2;
    return g;
  }
  const { x, g0 } = dc(p, 42, 50);
  // Best effort grid (valid format) used when the search does not finish.
  const bestEffort = () => {
    const g = g0.slice();
    for (let i = 0; i < N; i++) if (!g[i]) g[i] = x[i] > 0.5 ? 1 : 2;
    return g;
  };
  let nodes = 0;
  const NODE_BUDGET = 50;
  const rec = (g) => {
    if (++nodes > NODE_BUDGET) return null;
    const h = g.slice();
    if (propagate(p, h) === 'contradiction') return null;
    for (let r = 0; r < 2; r++) {
      const s = probePass(p, h);
      if (s < 0) return null;
      if (propagate(p, h) === 'contradiction') return null;
      if (s === 0) break;
    }
    let unknown = -1, bestConf = -1;
    for (let i = 0; i < N; i++) if (!h[i]) {
      const c = Math.abs(x[i] - 0.5);
      if (c > bestConf) { bestConf = c; unknown = i; }
    }
    if (unknown < 0) return verify(p, h) ? h : null;
    const v = x[unknown] >= 0.5 ? 1 : 2;
    const h1 = h.slice(); h1[unknown] = v;
    const a = rec(h1);
    if (a) return a;
    const h2 = h.slice(); h2[unknown] = v === 1 ? 2 : 1;
    return rec(h2);
  };
  const sol = rec(g0);
  return sol || bestEffort();
}

for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const p = { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
  const g = solvePuzzle(p);
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += g[y * W + x] === 1 ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
