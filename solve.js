// Fast drop-in for makefun-diff 1.0.0.
//
// run(input) returns exactly make.fun's own patch of { old, new } — the same
// string makefun-diff 1.0.0 returns — but computed with an integer Myers
// search instead of the reference's per-cell path objects:
//
//   - Lines are cut after every "\n" (a "\r" stays part of its line); a last
//     line without "\n" is a line too. Each distinct line is interned to a
//     small integer id once, so every later comparison is one integer compare.
//   - The common prefix of lines is kept, then the common suffix of what is
//     left. Between them, Myers's greedy search: for d = 0, 1, 2, ... edits
//     and each diagonal k = x - y from -d to d in steps of 2, the furthest
//     point a path of d edits reaches on k comes from diagonal k - 1 by a
//     deletion or from k + 1 by an insertion, whichever lies further into the
//     old text, the deletion on a tie; a move past either text's end is no
//     candidate; from there the path follows every run of lines equal in
//     both as far as it goes. The first path to reach both ends is the script.
//     The search keeps one padded Int32Array of furthest-x per depth (no
//     objects, no bounds checks in the loop), and the script is rebuilt by
//     walking those rows back down.
//   - The patch: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I",
//     then each hunk "@ os ol ns nl" and one line per line it covers ("="
//     kept, "-" deleted, "+" inserted); each change run lists deletions
//     before insertions and shows up to 3 kept lines before and after it;
//     runs at most 6 kept lines apart share a hunk. A line that ends its
//     text without a newline is written with one and followed by "%".
//     Identical texts are the first line alone.
//
// Dependency-free ES module. No I/O, no cache between cases: each run(input)
// builds its own tables and forgets them.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const CONTEXT = 3;
const FORMAT = 'makefun-diff/1';

/**
 * Split a text into its lines (each keeping its "\n", except a last line
 * without one) and intern each line to an integer id shared by both texts,
 * so equal lines — in either text — get the same id.
 * Returns { lines, ids } where lines[i] is the line's string and ids[i] its id.
 */
function tokenize(text, table) {
  const lines = [];
  const ids = [];
  const len = text.length;
  let start = 0;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    const end = nl === -1 ? len : nl + 1;
    const line = text.slice(start, end);
    let id = table.get(line);
    if (id === undefined) {
      id = table.size;
      table.set(line, id);
    }
    lines.push(line);
    ids.push(id);
    start = end;
  }
  return { lines, ids };
}

/**
 * The edit script of the middle slices A (length n) into B (length m) as
 * runs [{ kind, count }] in order, by the header's rule: the common prefix
 * and suffix are already trimmed by the caller, so this runs Myers's greedy
 * search over what is left and rebuilds the first path to reach both ends.
 *
 * A and B carry one terminator each past their end (A[n] and B[m] are ids no
 * real line has), so a snake stops at either end on the equality test alone.
 * V rows are padded Int32Arrays: rows[d][j+1] holds s = x+1 for the furthest
 * old-lines-consumed x on diagonal k = 2j-d after d edits and the snake
 * that follows, or 0 for no path. Slot 0 and the slots past j = d are 0
 * (no path), so the loop reads both candidates without bounds checks, and
 * a fresh row is already full of the no-path value.
 */
function middleRuns(A, B, n, m) {
  const rows = [];
  const row0 = new Int32Array(3);
  let x = 0;
  while (A[x] === B[x]) x++;
  row0[1] = x + 1;
  rows.push(row0);
  if (x === n && x === m) return [];
  // Only diagonal k = n - m can reach both ends; its index in row d is jEnd.
  const kEnd = n - m;
  let D = -1;
  for (let d = 1; d <= n + m; d++) {
    const prev = rows[d - 1];
    const cur = new Int32Array(2 * d + 3);
    for (let j = 0, k = -d; j <= d; j++, k += 2) {
      // Deletion's candidate: the d-1 path on k-1, one old line further
      // (sd = its x + 1, so the x after the move is sd itself).
      const sd = prev[j];
      // Insertion's candidate: the d-1 path on k+1, one new line further
      // (si = its x + 1, so the x after the move is si - 1).
      const si = prev[j + 1];
      const delOk = sd !== 0 && sd <= n;
      const yIns = si - 1 - k;
      const insOk = si !== 0 && yIns <= m;
      let xMove;
      // The candidate further into the old text, the deletion on a tie.
      if (delOk && (!insOk || sd >= si - 1)) {
        xMove = sd;
      } else if (insOk) {
        xMove = si - 1;
      } else {
        continue;
      }
      let xx = xMove;
      let yy = xx - k;
      while (A[xx] === B[yy]) {
        xx++;
        yy++;
      }
      cur[j + 1] = xx + 1;
    }
    rows.push(cur);
    const jEnd = (kEnd + d) / 2;
    if (jEnd === (jEnd | 0) && jEnd >= 0 && jEnd <= d && cur[jEnd + 1] === n + 1) {
      D = d;
      break;
    }
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the rows back down: at each depth the same del/ins choice the
  // forward pass made, then the snake that followed it.
  const rev = [];
  let cx = n;
  let cy = m;
  for (let d = D; d >= 1; d--) {
    const k = cx - cy;
    const prev = rows[d - 1];
    const j = (k + d) / 2;
    const sd = prev[j];
    const si = prev[j + 1];
    const delOk = sd !== 0 && sd <= n;
    const insOk = si !== 0 && si - 1 - k <= m;
    if (delOk && (!insOk || sd >= si - 1)) {
      const xm = sd;
      if (cx > xm) rev.push({ kind: KEEP, count: cx - xm });
      rev.push({ kind: DELETE, count: 1 });
      cx = sd - 1;
      cy = sd - k;
    } else {
      const xm = si - 1;
      if (cx > xm) rev.push({ kind: KEEP, count: cx - xm });
      rev.push({ kind: INSERT, count: 1 });
      cx = si - 1;
      cy = si - k - 2;
    }
  }
  // The depth-0 snake: the kept lines from the start.
  if (cx > 0) rev.push({ kind: KEEP, count: cx });

  // Reverse into order, merging runs of one kind that touch.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new (the header's rule). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const table = new Map();
  const a = tokenize(input.old, table);
  const b = tokenize(input.new, table);
  const oldLines = a.lines;
  const newLines = b.lines;
  const oldIds = Int32Array.from(a.ids);
  const newIds = Int32Array.from(b.ids);
  const n = oldLines.length;
  const m = newLines.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && oldIds[prefix] === newIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && oldIds[n - 1 - suffix] === newIds[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  if (prefix < n - suffix || prefix < m - suffix) {
    const nMid = n - prefix - suffix;
    const mMid = m - prefix - suffix;
    // The middle slices with one terminator each past the end (ids no real
    // line has), so the search's snakes stop on the equality test alone.
    const A = new Int32Array(nMid + 1);
    A.set(oldIds.subarray(prefix, n - suffix));
    A[nMid] = -1;
    const B = new Int32Array(mMid + 1);
    B.set(newIds.subarray(prefix, m - suffix));
    B[mMid] = -2;
    const mid = middleRuns(A, B, nMid, mMid);
    for (const r of mid) runs.push(r);
  }
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) {
        const line = oldLines[at];
        out.push(line.endsWith('\n') ? `=${line}` : `=${line}\n%\n`);
      }
      for (let i = 0; i < c.dels; i++) {
        const line = oldLines[c.o + i];
        out.push(line.endsWith('\n') ? `-${line}` : `-${line}\n%\n`);
      }
      for (let i = 0; i < c.ins; i++) {
        const line = newLines[c.p + i];
        out.push(line.endsWith('\n') ? `+${line}` : `+${line}\n%\n`);
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) {
      const line = oldLines[at];
      out.push(line.endsWith('\n') ? `=${line}` : `=${line}\n%\n`);
    }
  }
  return out.join('');
}
