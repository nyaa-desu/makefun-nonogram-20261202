// Nonogram solver: exact line solving by dynamic programming, iterated to a
// fixed point, then backtracking search over whole-line placements.
//
// A line is solved with two boolean tables over an extended line: the real
// cells padded with one forced-empty cell at each end, so every block is
// always flanked by an empty cell. F[i][j] says the first i extended cells
// can be satisfied by the first j blocks ending in a gap; G[i][j] says the
// extended cells from i on can be satisfied by blocks j..k-1 given the cell
// before i is empty. A cell can be filled exactly when some block covers it
// in a placement the two tables agree on, and empty exactly when the tables
// agree with it empty. That gives every forced cell of the line, or proves
// the line impossible. No clock is read anywhere: search is budgeted by
// deterministic work counts (line solves, with a node backstop), so two runs
// on the same set write the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets (never the wall clock): a search that spends
// more than this many branching steps on one instance gives up on it and
// answers with its best partial grid, so the run always finishes in format.
// INSTANCE_BUDGET caps one puzzle; GLOBAL_BUDGET caps the whole set, so a
// single hard puzzle can never eat the 60 s wall and zero the other nine.
// The node budgets are only a backstop: the binding budget counts line
// solves, which track wall time closely (~20 us each here). Exhausting it
// throws BUDGET_EXHAUSTED, caught in solvePuzzle, which answers the
// instance with its best partial grid and lets the run continue.
const INSTANCE_BUDGET = 15000;
const GLOBAL_BUDGET = 40000;
const GLOBAL_NODES = { count: 0 };
const INSTANCE_SOLVE_BUDGET = 120000;
const GLOBAL_SOLVE_BUDGET = 400000;
let instanceSolveCount = 0;
let globalSolveCount = 0;
const BUDGET_EXHAUSTED = new Error('solve-budget-exhausted');
const COUNT_CAP = 4096; // placement counts above this are just "many"
const BRANCH_CAP = 512; // enumerate a line's placements only up to this many

// Scratch buffers, sized for the largest line the competition draws
// (70 cells, at most 35 blocks) with room to spare. Reused, never grown.
const MAXN = 128;
const MAXK = 64;
const F = new Uint8Array((MAXN + 3) * (MAXK + 1));
const F1 = new Uint8Array((MAXN + 3) * (MAXK + 1)); // prefix satisfied, last cell the end of a block
const G = new Uint8Array((MAXN + 3) * (MAXK + 1));
const C = new Uint32Array((MAXN + 3) * (MAXK + 1));
const CB = new Uint32Array((MAXN + 3) * (MAXK + 1)); // suffix placement counts
const FILL_CNT = new Float64Array(MAXN + 2); // placements where the cell is filled
const UNKNOWNS = new Int32Array(256);
const E = new Int8Array(MAXN + 2);
const BAD_FILL = new Int32Array(MAXN + 3); // prefix count of cells that cannot be filled
const BAD_EMPTY = new Int32Array(MAXN + 3); // prefix count of cells that cannot be empty
const CAN_FILL = new Uint8Array(MAXN + 2);
const CAN_EMPTY = new Uint8Array(MAXN + 2);
const DIFF = new Int32Array(MAXN + 3);
const LINE = new Int8Array(MAXN);
const LINE2 = new Int8Array(MAXN);

// Fill the two tables for one line. clue holds the block lengths, cells the
// known cells (0 unknown, 1 filled, 2 empty), n the line length.
// Returns false when no placement of the line is consistent with the cells.
function buildTables(clue: number[], cells: Int8Array, n: number): boolean {
  const k = clue.length;
  const m = n + 2; // extended length: one forced-empty cell at each end
  const w = k + 1; // table row width
  E[0] = EMPTY;
  E[n + 1] = EMPTY;
  for (let i = 0; i < n; i++) E[i + 1] = cells[i];
  BAD_FILL[0] = 0;
  BAD_EMPTY[0] = 0;
  for (let i = 0; i < m; i++) {
    BAD_FILL[i + 1] = BAD_FILL[i] + (E[i] === EMPTY ? 1 : 0);
    BAD_EMPTY[i + 1] = BAD_EMPTY[i] + (E[i] === FILLED ? 1 : 0);
  }
  F.fill(0, 0, (m + 1) * w);
  F1.fill(0, 0, (m + 1) * w);
  G.fill(0, 0, (m + 1) * w);
  F[0] = 1;
  for (let i = 0; i < m; i++) {
    for (let j = 0; j <= k; j++) {
      if (F[i * w + j]) {
        if (E[i] !== FILLED) F[(i + 1) * w + j] = 1; // next cell empty: stay in the gap
        if (j < k) {
          const b = clue[j];
          // place block j at [i, i+b): cells fillable, cell after it empty-able;
          // blocks never start on the forced-empty sentinel at E[0]
          if (i > 0 && i + b <= n + 1 && BAD_FILL[i + b] - BAD_FILL[i] === 0 && E[i + b] !== FILLED) {
            F1[(i + b) * w + j + 1] = 1; // state right after the block
            F[(i + b + 1) * w + j + 1] = 1; // ... and past its separator
          }
        }
      }
      // A block just ended: the next cell must be its separator.
      if (F1[i * w + j] && E[i] !== FILLED) F[(i + 1) * w + j] = 1;
    }
  }
  if (!F[m * w + k]) return false;
  G[m * w + k] = 1;
  for (let i = m - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (E[i] !== FILLED && G[(i + 1) * w + j]) v = 1; // cell i empty: gap continues
      if (j < k) {
        const b = clue[j];
        if (i > 0 && i + b <= n + 1 && BAD_FILL[i + b] - BAD_FILL[i] === 0 && E[i + b] !== FILLED && G[(i + b + 1) * w + j + 1]) {
          v = 1;
        }
      }
      G[i * w + j] = v;
    }
  }
  return true;
}

// Solve one line exactly: write every forced cell into cells.
// Returns the number of cells forced, or -1 when the line is impossible.
// Throws BUDGET_EXHAUSTED when the deterministic solve budget is spent.
function solveLine(clue: number[], cells: Int8Array, n: number): number {
  if (++globalSolveCount > GLOBAL_SOLVE_BUDGET || ++instanceSolveCount > INSTANCE_SOLVE_BUDGET) {
    throw BUDGET_EXHAUSTED;
  }
  // Fast path: a fully known line only needs its runs checked against the
  // clue — no tables. Deep in a search most lines are determined, and this
  // is what keeps a propagation cascade cheap.
  let allKnown = true;
  for (let p = 0; p < n; p++) {
    if (cells[p] === UNKNOWN) {
      allKnown = false;
      break;
    }
  }
  if (allKnown) {
    let j = 0;
    let run = 0;
    for (let p = 0; p <= n; p++) {
      if (p < n && cells[p] === FILLED) {
        run++;
      } else if (run > 0) {
        if (j >= clue.length || clue[j] !== run) return -1;
        j++;
        run = 0;
      }
    }
    return j === clue.length ? 0 : -1;
  }
  const k = clue.length;
  const w = k + 1;
  if (!buildTables(clue, cells, n)) return -1;
  CAN_FILL.fill(0, 0, n + 2);
  CAN_EMPTY.fill(0, 0, n + 2);
  DIFF.fill(0, 0, n + 3);
  // A cell can be filled when some block covers it in a placement both
  // tables agree on; mark covered ranges with a difference array.
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 1; s + b <= n + 1; s++) {
      if (!F[s * w + j]) continue;
      if (BAD_FILL[s + b] - BAD_FILL[s] !== 0) continue;
      if (E[s + b] === FILLED) continue;
      if (!G[(s + b + 1) * w + j + 1]) continue;
      DIFF[s]++;
      DIFF[s + b]--;
    }
  }
  let run = 0;
  for (let q = 1; q <= n; q++) {
    run += DIFF[q];
    CAN_FILL[q] = run > 0 ? 1 : 0;
  }
  // A cell can be empty when the tables agree with it empty: the prefix
  // before it is satisfied with j blocks, ending either in a gap or right
  // at the end of a block (this cell then being its separator).
  for (let q = 1; q <= n; q++) {
    if (E[q] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if ((F[q * w + j] || F1[q * w + j]) && G[(q + 1) * w + j]) {
        CAN_EMPTY[q] = 1;
        break;
      }
    }
  }
  let changed = 0;
  for (let p = 0; p < n; p++) {
    if (cells[p] !== UNKNOWN) continue;
    const q = p + 1;
    const f = CAN_FILL[q] === 1;
    const e = CAN_EMPTY[q] === 1;
    if (!f && !e) return -1;
    if (f && !e) {
      cells[p] = FILLED;
      changed++;
    } else if (e && !f) {
      cells[p] = EMPTY;
      changed++;
    }
  }
  return changed;
}

// Count a line's consistent placements, capped at COUNT_CAP (anything above
// the cap is reported as the cap: the caller only needs "few" versus "many").
function countPlacements(clue: number[], cells: Int8Array, n: number): number {
  const k = clue.length;
  const w = k + 1;
  if (!buildTables(clue, cells, n)) return 0;
  const m = n + 2;
  C.fill(0, 0, (m + 1) * w);
  C[0] = 1;
  for (let i = 0; i < m; i++) {
    for (let j = 0; j <= k; j++) {
      const c = C[i * w + j];
      if (!c) continue;
      if (E[i] !== FILLED) {
        const t = C[(i + 1) * w + j] + c;
        C[(i + 1) * w + j] = t > COUNT_CAP ? COUNT_CAP : t;
      }
      if (j < k) {
        const b = clue[j];
        if (i > 0 && i + b <= n + 1 && BAD_FILL[i + b] - BAD_FILL[i] === 0 && E[i + b] !== FILLED) {
          const t = C[(i + b + 1) * w + j + 1] + c;
          C[(i + b + 1) * w + j + 1] = t > COUNT_CAP ? COUNT_CAP : t;
        }
      }
    }
  }
  return C[m * w + k];
}

// Per-cell placement counts for one line: FILL_CNT[q] holds how many of the
// line's consistent placements fill extended cell q (real cell q-1), capped
// at COUNT_CAP. Empty counts follow as total minus filled. Counts come from
// the forward table C and a backward table CB built the same way.
function lineFillCounts(clue: number[], cells: Int8Array, n: number): number {
  const k = clue.length;
  const w = k + 1;
  if (!buildTables(clue, cells, n)) return 0;
  const m = n + 2;
  C.fill(0, 0, (m + 1) * w);
  C[0] = 1;
  for (let i = 0; i < m; i++) {
    for (let j = 0; j <= k; j++) {
      const c = C[i * w + j];
      if (!c) continue;
      if (E[i] !== FILLED) {
        const t = C[(i + 1) * w + j] + c;
        C[(i + 1) * w + j] = t > COUNT_CAP ? COUNT_CAP : t;
      }
      if (j < k) {
        const b = clue[j];
        if (i > 0 && i + b <= n + 1 && BAD_FILL[i + b] - BAD_FILL[i] === 0 && E[i + b] !== FILLED) {
          const t = C[(i + b + 1) * w + j + 1] + c;
          C[(i + b + 1) * w + j + 1] = t > COUNT_CAP ? COUNT_CAP : t;
        }
      }
    }
  }
  const total = C[m * w + k];
  CB.fill(0, 0, (m + 1) * w);
  CB[m * w + k] = 1;
  for (let i = m - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (E[i] !== FILLED) v += CB[(i + 1) * w + j];
      if (j < k) {
        const b = clue[j];
        if (i > 0 && i + b <= n + 1 && BAD_FILL[i + b] - BAD_FILL[i] === 0 && E[i + b] !== FILLED) {
          v += CB[(i + b + 1) * w + j + 1];
        }
      }
      CB[i * w + j] = v > COUNT_CAP ? COUNT_CAP : v;
    }
  }
  FILL_CNT.fill(0, 0, n + 2);
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 1; s + b <= n + 1; s++) {
      if (!C[s * w + j]) continue;
      if (BAD_FILL[s + b] - BAD_FILL[s] !== 0) continue;
      if (E[s + b] === FILLED) continue;
      const after = CB[(s + b + 1) * w + j + 1];
      if (!after) continue;
      const ways = Math.min(COUNT_CAP, C[s * w + j] * after);
      for (let q = s; q < s + b; q++) {
        FILL_CNT[q] = Math.min(COUNT_CAP, FILL_CNT[q] + ways);
      }
    }
  }
  return total;
}

// Enumerate every placement of a line consistent with its known cells.
// Each placement is written into out as an array of length n (1 filled,
// 2 empty). Call only when countPlacements returned a small number.
function enumPlacements(
  clue: number[],
  cells: Int8Array,
  n: number,
  out: Int8Array[],
): void {
  const k = clue.length;
  const m = n + 2;
  E[0] = EMPTY;
  E[n + 1] = EMPTY;
  for (let i = 0; i < n; i++) E[i + 1] = cells[i];
  BAD_EMPTY[0] = 0;
  for (let i = 0; i < m; i++) BAD_EMPTY[i + 1] = BAD_EMPTY[i] + (E[i] === FILLED ? 1 : 0);
  BAD_FILL[0] = 0;
  for (let i = 0; i < m; i++) BAD_FILL[i + 1] = BAD_FILL[i] + (E[i] === EMPTY ? 1 : 0);
  // rem[j]: shortest span of blocks j..k-1, separators included.
  const rem = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) rem[j] = rem[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  const starts = new Int32Array(k);
  const place = (j: number, pos: number): void => {
    if (j === k) {
      if (BAD_EMPTY[n + 1] - BAD_EMPTY[pos] !== 0) return; // a filled cell left uncovered
      const grid = new Int8Array(n).fill(EMPTY);
      for (let t = 0; t < k; t++) {
        for (let q = starts[t]; q < starts[t] + clue[t]; q++) grid[q - 1] = FILLED;
      }
      out.push(grid);
      return;
    }
    const b = clue[j];
    const last = n + 1 - rem[j];
    for (let s = pos; s <= last; s++) {
      if (BAD_EMPTY[s] - BAD_EMPTY[pos] !== 0) break; // gap must hold no filled cell
      if (BAD_FILL[s + b] - BAD_FILL[s] !== 0) continue;
      if (E[s + b] === FILLED) continue; // separator after the block
      starts[j] = s;
      place(j + 1, s + b + 1);
    }
  };
  place(0, 1);
}

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

// Propagate one puzzle's grid to a fixed point. Lines are numbered
// 0..height-1 for rows, height..height+width-1 for columns. Mutates grid.
// Returns false on contradiction. When seeds are given, only those lines
// are solved first: a child grid copied from a propagated parent is already
// at a fixed point except where its new guess changed cells, so seeding the
// crossings of the changed cells is enough and far cheaper than re-solving
// every line at every search node.
function propagate(p: Puzzle, grid: Int8Array, seeds?: number[]): boolean {
  const { width: W, height: H } = p;
  const total = H + W;
  const queue: number[] = [];
  const inQueue = new Uint8Array(total);
  const seed = (lineId: number): void => {
    if (!inQueue[lineId]) {
      queue.push(lineId);
      inQueue[lineId] = 1;
    }
  };
  if (seeds) {
    for (const s of seeds) seed(s);
  } else {
    for (let i = 0; i < total; i++) seed(i);
  }
  let head = 0;
  while (head < queue.length) {
    const lineId = queue[head++];
    inQueue[lineId] = 0;
    const isRow = lineId < H;
    const idx = isRow ? lineId : lineId - H;
    const clue = isRow ? p.rows[idx] : p.cols[idx];
    const n = isRow ? W : H;
    if (isRow) {
      for (let x = 0; x < W; x++) LINE[x] = grid[idx * W + x];
    } else {
      for (let y = 0; y < H; y++) LINE[y] = grid[y * W + idx];
    }
    const forced = solveLine(clue, LINE, n);
    if (forced < 0) return false;
    if (forced === 0) continue;
    for (let t = 0; t < n; t++) {
      const before = isRow ? grid[idx * W + t] : grid[t * W + idx];
      if (before === LINE[t]) continue;
      if (isRow) grid[idx * W + t] = LINE[t];
      else grid[t * W + idx] = LINE[t];
      // The crossing line changed: solve it again.
      const cross = isRow ? H + t : t;
      if (!inQueue[cross]) {
        queue.push(cross);
        inQueue[cross] = 1;
      }
    }
  }
  return true;
}

function countUnknown(grid: Int8Array): number {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
  return u;
}

// Backtracking search on a fresh grid: full propagation, then branching.
// The branching line is the unsolved line with the fewest unknown cells
// (cheap to find); among lines nearly that constrained, the one with the
// fewest consistent placements is picked, so enumeration stays small.
function search(p: Puzzle, grid: Int8Array, nodes: { count: number }): boolean {
  if (!propagate(p, grid)) return false;
  if (countUnknown(grid) === 0) return true;
  if (++nodes.count > INSTANCE_BUDGET || ++GLOBAL_NODES.count > GLOBAL_BUDGET) return false;
  return searchRest(p, grid, nodes);
}

// Search a child grid whose parent was already propagated: propagate only
// from the seeded lines instead of re-solving the whole grid.
function searchSeeded(
  p: Puzzle,
  grid: Int8Array,
  nodes: { count: number },
  seeds: number[],
): boolean {
  if (!propagate(p, grid, seeds)) return false;
  if (countUnknown(grid) === 0) return true;
  if (++nodes.count > INSTANCE_BUDGET || ++GLOBAL_NODES.count > GLOBAL_BUDGET) return false;
  return searchRest(p, grid, nodes);
}

// Count unknown cells in one line (lineId: rows 0..H-1, columns H..H+W-1).
function countLineUnknown(p: Puzzle, grid: Int8Array, lineId: number): number {
  const { width: W, height: H } = p;
  let u = 0;
  if (lineId < H) {
    for (let x = 0; x < W; x++) if (grid[lineId * W + x] === UNKNOWN) u++;
  } else {
    const c = lineId - H;
    for (let y = 0; y < H; y++) if (grid[y * W + c] === UNKNOWN) u++;
  }
  return u;
}

// Probing: for each unknown cell of one line, try both values (each on a
// copy, propagated from the cell's own line and crossing line). A value
// that contradicts is ruled out, forcing the other. Returns -1 on
// contradiction, 0 when nothing was forced, 1 when cells were forced.
function probeLine(p: Puzzle, grid: Int8Array, lineId: number): number {
  const { width: W, height: H } = p;
  const isRow = lineId < H;
  const idx = isRow ? lineId : lineId - H;
  const n = isRow ? W : H;
  let forced = 0;
  const seeds: number[] = [];
  for (let t = 0; t < n; t++) {
    const cell = isRow ? idx * W + t : t * W + idx;
    if (grid[cell] !== UNKNOWN) continue;
    const cross = isRow ? H + t : t;
    const childF = grid.slice();
    childF[cell] = FILLED;
    const okF = propagate(p, childF, [lineId, cross]);
    let okE = true;
    if (okF) {
      const childE = grid.slice();
      childE[cell] = EMPTY;
      okE = propagate(p, childE, [lineId, cross]);
    }
    if (!okF && !okE) return -1;
    if (!okF) {
      grid[cell] = EMPTY;
      forced++;
      seeds.push(cross);
    } else if (!okE) {
      grid[cell] = FILLED;
      forced++;
      seeds.push(cross);
    }
  }
  if (forced > 0) {
    // Re-propagate from the probed line itself as well as the crossings of
    // the forced cells: a forced cell can let its own line deduce more.
    seeds.push(lineId);
    if (!propagate(p, grid, seeds)) return -1;
    return 1;
  }
  return 0;
}

// Does a placement of one line keep every nearly-determined crossing line
// individually feasible? A cheap one-step lookahead (line DP only, no
// cascade) that discards placements a crossing line already rules out,
// before the search pays for a whole subtree under them. Crossing lines
// with many unknowns left rarely rule anything out, so only nearly
// determined ones are checked.
function placementSurvives(p: Puzzle, grid: Int8Array, isRow: boolean, idx: number, pl: Int8Array): boolean {
  const { width: W, height: H } = p;
  const n = isRow ? W : H;
  for (let t = 0; t < n; t++) {
    const cell = isRow ? idx * W + t : t * W + idx;
    if (grid[cell] === pl[t]) continue;
    if (isRow) {
      let u = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + t] === UNKNOWN) u++;
      if (u > 10) continue;
      for (let y = 0; y < H; y++) LINE2[y] = y === idx ? pl[t] : grid[y * W + t];
      if (!buildTables(p.cols[t], LINE2, H)) return false;
    } else {
      let u = 0;
      for (let x = 0; x < W; x++) if (grid[idx * W + x] === UNKNOWN) u++;
      if (u > 10) continue;
      for (let x = 0; x < W; x++) LINE2[x] = x === idx ? pl[t] : grid[idx * W + x];
      if (!buildTables(p.rows[t], LINE2, W)) return false;
    }
  }
  return true;
}

// The branching half of search, shared after the (seeded or full)
// propagation of a node. Kept separate so searchSeeded does not pay for a
// second full propagation.
function searchRest(p: Puzzle, grid: Int8Array, nodes: { count: number }): boolean {
  const { width: W, height: H } = p;
  // Probe the most constrained line a few rounds: on hard puzzles this
  // forces cells outright instead of paying for them as search branches.
  for (let round = 0; round < 4; round++) {
    let bestLineId = -1;
    let bestU = 1e9;
    for (let lineId = 0; lineId < H + W; lineId++) {
      const u = countLineUnknown(p, grid, lineId);
      if (u > 0 && u < bestU) {
        bestU = u;
        bestLineId = lineId;
      }
    }
    if (bestLineId < 0) return true; // solved
    if (bestU > 16) break; // probing a wide-open line pays too much
    const r = probeLine(p, grid, bestLineId);
    if (r < 0) return false;
    if (r === 0) break;
  }
  if (countUnknown(grid) === 0) return true;
  let minUnknown = 1e9;
  for (let lineId = 0; lineId < H + W; lineId++) {
    const u = countLineUnknown(p, grid, lineId);
    UNKNOWNS[lineId] = u;
    if (u > 0 && u < minUnknown) minUnknown = u;
  }
  let bestLine = -1;
  let bestCount = COUNT_CAP + 1;
  let bestIsRow = true;
  for (let lineId = 0; lineId < H + W; lineId++) {
    const u = UNKNOWNS[lineId];
    if (u === 0 || u > minUnknown + 4 || u > 20) continue;
    const isRow = lineId < H;
    const idx = isRow ? lineId : lineId - H;
    const n = isRow ? W : H;
    if (isRow) {
      for (let x = 0; x < W; x++) LINE[x] = grid[idx * W + x];
    } else {
      for (let y = 0; y < H; y++) LINE[y] = grid[y * W + idx];
    }
    const c = countPlacements(isRow ? p.rows[idx] : p.cols[idx], LINE, n);
    if (c === 0) return false;
    if (c < bestCount) {
      bestCount = c;
      bestLine = idx;
      bestIsRow = isRow;
      if (c <= 1) break;
    }
  }
  if (bestLine < 0) {
    for (let lineId = 0; lineId < H + W; lineId++) {
      if (UNKNOWNS[lineId] === minUnknown) {
        bestLine = lineId < H ? lineId : lineId - H;
        bestIsRow = lineId < H;
        break;
      }
    }
    bestCount = COUNT_CAP + 1;
  }
  if (bestLine < 0) return true;
  if (bestCount <= BRANCH_CAP) {
    const n = bestIsRow ? W : H;
    if (bestIsRow) {
      for (let x = 0; x < W; x++) LINE[x] = grid[bestLine * W + x];
    } else {
      for (let y = 0; y < H; y++) LINE[y] = grid[y * W + bestLine];
    }
    const placements: Int8Array[] = [];
    enumPlacements(bestIsRow ? p.rows[bestLine] : p.cols[bestLine], LINE, n, placements);
    // Try the placements that agree most with the line's per-cell placement
    // counts first: a placement that goes against the consensus everywhere
    // is almost always wrong, and trying it first wastes a subtree.
    const total = lineFillCounts(bestIsRow ? p.rows[bestLine] : p.cols[bestLine], LINE, n);
    const scored = placements.map((pl) => {
      let score = 0;
      for (let t = 0; t < n; t++) {
        score += pl[t] === FILLED ? FILL_CNT[t + 1] : total - FILL_CNT[t + 1];
      }
      return { pl, score };
    });
    scored.sort((a, b) => b.score - a.score);
    for (const { pl } of scored) {
      if (!placementSurvives(p, grid, bestIsRow, bestLine, pl)) continue;
      const child = grid.slice();
      const seeds: number[] = [];
      if (bestIsRow) {
        for (let x = 0; x < W; x++) {
          if (child[bestLine * W + x] !== pl[x]) {
            child[bestLine * W + x] = pl[x];
            seeds.push(H + x);
          }
        }
      } else {
        for (let y = 0; y < H; y++) {
          if (child[y * W + bestLine] !== pl[y]) {
            child[y * W + bestLine] = pl[y];
            seeds.push(y);
          }
        }
      }
      if (searchSeeded(p, child, nodes, seeds)) {
        grid.set(child);
        return true;
      }
      if (nodes.count > INSTANCE_BUDGET || GLOBAL_NODES.count > GLOBAL_BUDGET) return false;
    }
    return false;
  }
  let cell = -1;
  if (bestIsRow) {
    for (let x = 0; x < W; x++) {
      if (grid[bestLine * W + x] === UNKNOWN) { cell = bestLine * W + x; break; }
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (grid[y * W + bestLine] === UNKNOWN) { cell = y * W + bestLine; break; }
    }
  }
  if (cell < 0) return false;
  const cy = Math.floor(cell / W);
  const cx = cell % W;
  // Try the value the line's placement counts favour first: a cell filled
  // in most of the line's placements is the better first guess.
  let order: number[] = [FILLED, EMPTY];
  if (bestIsRow) {
    for (let x = 0; x < W; x++) LINE[x] = grid[bestLine * W + x];
  } else {
    for (let y = 0; y < H; y++) LINE[y] = grid[y * W + bestLine];
  }
  const total = lineFillCounts(bestIsRow ? p.rows[bestLine] : p.cols[bestLine], LINE, bestIsRow ? W : H);
  if (total > 0) {
    const pos = bestIsRow ? cx + 1 : cy + 1;
    if (total - FILL_CNT[pos] > FILL_CNT[pos]) order = [EMPTY, FILLED];
  }
  for (const v of order) {
    const child = grid.slice();
    child[cell] = v;
    if (searchSeeded(p, child, nodes, [cy, H + cx])) {
      grid.set(child);
      return true;
    }
    if (nodes.count > INSTANCE_BUDGET || GLOBAL_NODES.count > GLOBAL_BUDGET) return false;
  }
  return false;
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s: string): number[] => {
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < height; r++) rows.push(parseClue(lines[1 + r] ?? ''));
  for (let c = 0; c < width; c++) cols.push(parseClue(lines[1 + height + c] ?? ''));
  return { width, height, rows, cols };
}

function solvePuzzle(p: Puzzle): Int8Array {
  const grid = new Int8Array(p.width * p.height);
  const nodes = { count: 0 };
  instanceSolveCount = 0;
  try {
    search(p, grid, nodes);
  } catch (e) {
    if (e !== BUDGET_EXHAUSTED) throw e;
    // Budget spent: answer with the best partial grid so far.
  }
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let grid: Int8Array;
  let width = 0;
  let height = 0;
  try {
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    width = puzzle.width;
    height = puzzle.height;
    grid = solvePuzzle(puzzle);
  } catch {
    // Never leave an instance unwritten: an empty grid is valid format.
    width = width || 1;
    height = height || 1;
    grid = new Int8Array(width * height);
  }
  const out: string[] = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}

