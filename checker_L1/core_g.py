"""Gadget chains / general row layouts for the L1 pipeline.  stdlib only.

Why: L7 (lanes/L7/REVIEW.md) showed LaVerdi's 372 family is two glued copies of a 27-set gadget on 8 points; gluing
gadgets is the same as concatenating walk steps.  So a "walk in gadget units" is Lu's construction (via LaVerdi's
general-L argument and L4/L5's step-dependent families) with a general per-step ROW LAYOUT:
  layout = {W: bits per row, src: source-port bit, tgt: complemented target-port bit,
            slots: [7-dim slot bits], scalars: [1-dim scalar bits]}
Every step t of the closed walk (t = 0..n-1, n any positive integer, odd allowed) has its own family + layout.
Step 0 deletes one output scalar (out_bit, a scalar of step 0's layout); step te hosts the previous level in one
7-dim slot (emb_bit, a slot of step te's layout).  D = sum_t (7 |slots_t| + |scalars_t|) - 7 - 1.
Weights as in Lu/LaVerdi: slot T -> X, slot O -> 64 + Y, scalar T -> 1, scalar O -> 2 (row bit 1 = T).
Synchronisation per step: witness property on all W bits, state triples T_s on the real (slot+scalar) bits, scores on
score steps (default 2..n-1) with conservation 4/2 (missing scores: trivial 2 - i - j on live rows), blocking rows
always admitted, head types from steps 0 and 1, windows sum u <= 4|SC| - 1 / sum l >= 2|SC| + 1.
With Lu's 14-bit layout at every step this is exactly core.py (tested).  Spectral step: 2x2, exact as core.certify.
"""
import itertools, collections
from fractions import Fraction as Fr
from math import isqrt

LU = {'W': 14, 'src': 0, 'tgt': 6, 'slots': [1, 2, 3, 4, 5, 7, 8, 9, 10, 11], 'scalars': [12, 13]}


def bit(r, k): return (r >> k) & 1
def _floor(q): return q.numerator // q.denominator
def _ceil(q): return -((-q.numerator) // q.denominator)


class Lay:
    def __init__(self, d):
        self.W, self.s, self.t = d['W'], d['src'], d['tgt']
        self.slots, self.scal = list(d['slots']), list(d['scalars'])
        assert sorted([self.s, self.t] + self.slots + self.scal) == list(range(self.W)), 'layout must partition the bits'
        self.REAL = sum(1 << b for b in self.slots + self.scal); self.FULL = (1 << self.W) - 1
        self.sd = d.get('slot_dim', 7)            # slot dimension (Lu: 7); a new alphabet may use 6, 8, ...
        self.dims = self.sd * len(self.slots) + len(self.scal)
    def src(self, r): return bit(r, self.s)
    def tgt(self, r): return 1 - bit(r, self.t)


class GStep:
    def __init__(self, rows, lay, score_step):
        self.lay = lay = Lay(lay) if isinstance(lay, dict) else lay
        masks = [r[0] if isinstance(r, (list, tuple)) else r for r in rows]
        given = {(r[0] if isinstance(r, (list, tuple)) else r): (r[1] if isinstance(r, (list, tuple)) else 'auto') for r in rows}
        R = sorted(masks); N = len(R); self.rows = masks; self.problems = []
        if len(set(R)) != N or not all(0 <= r <= lay.FULL for r in R): self.problems.append('rows not distinct W-bit')
        if len({r & lay.REAL for r in R}) != N: self.problems.append('real projection not injective')
        T = {1: [], 2: []}; bad = 0
        for ia in range(N):
            A = R[ia]
            for ib in range(ia, N):
                B = R[ib]
                for ic in range(ib, N):
                    C = R[ic]; two = (A & B & ~C) | (A & ~B & C) | (~A & B & C)
                    if not (ia == ib == ic) and not (two & lay.FULL): bad += 1
                    s = lay.src(A) + lay.src(B) + lay.src(C)
                    if s in (1, 2) and lay.tgt(A) + lay.tgt(B) + lay.tgt(C) == s and not (two & lay.REAL): T[s].append((A, B, C))
        if bad: self.problems.append(f'witness property fails on {bad} triples')
        self.T = T; self.live = {x for s in (1, 2) for t in T[s] for x in t}
        self.score = {}
        for r in masks:
            e = given[r]
            if e == 'auto' or (e is None and r in self.live): e = (2 - lay.src(r) - lay.tgt(r)) if r in self.live else None
            if r not in self.live: e = None
            self.score[r] = e
        self.score_step = score_step
        if score_step:
            if not all(sum(self.score[x] for x in t) == (4 if s == 1 else 2) for s in (1, 2) for t in T[s]):
                self.problems.append('score conservation fails')
            if not all(self.score[r] in (0, 1, 2) for r in self.live): self.problems.append('scores outside {0,1,2}')

    def e(self, r):
        if r not in self.live: return 'B'
        return self.score[r] if self.score_step else 0

    def tup(self, r, out_bit=None):
        L = self.lay
        return (L.src(r), L.tgt(r), sum(bit(r, k) for k in L.slots), sum(1 - bit(r, k) for k in L.scal),
                (1 - bit(r, out_bit)) if out_bit is not None else -1, self.score[r] if self.score_step else None)


class Chain:
    """steps: list of (rows, layout) per walk step; te: embedding step; out_bit / emb_bit: bits in steps 0 / te."""
    def __init__(self, steps, te, out_bit, emb_bit, score_steps=None):
        n = len(steps); self.n, self.te, self.out_bit, self.emb_bit = n, te, out_bit, emb_bit
        assert n >= 4 and 2 <= te < n, 'need n >= 4 steps and 2 <= te < n'
        self.SC = sorted(score_steps) if score_steps is not None else list(range(2, n))
        cache = {}; self.F = []
        for t, (rows, lay) in enumerate(steps):
            key = (repr(rows), repr(lay), t in self.SC)
            if key not in cache: cache[key] = GStep(rows, lay, t in self.SC)
            self.F.append(cache[key])
        F0, Fte = self.F[0], self.F[te]
        assert out_bit in F0.lay.scal, 'output deletion needs a scalar of step 0'
        assert emb_bit in Fte.lay.slots, 'embedding needs a 7-dim slot of step te'
        self.D = sum(f.lay.dims for f in self.F) - Fte.lay.sd - 1
        self.problems = [f'step {t}: {p}' for t, f in enumerate(self.F) for p in f.problems]
        F1 = self.F[1]
        ob1 = out_bit if out_bit in F1.lay.scal else None     # same type convention as core.py when layouts agree
        ty0 = sorted({F0.tup(r, out_bit) for r in F0.live}); ty1 = sorted({F1.tup(r, ob1) for r in F1.live})
        self.x0 = {r: ty0.index(F0.tup(r, out_bit)) for r in F0.live}; self.x1 = {r: ty1.index(F1.tup(r, ob1)) for r in F1.live}
        self.heads = [(a, b) for a in range(len(ty0)) for b in range(len(ty1)) if ty0[a][1] == ty1[b][0]]
        self.H = {hb: i for i, hb in enumerate(self.heads)}
        self.htrip = {}
        for s in (1, 2):
            o0 = {p for t in F0.T[s] for p in itertools.permutations(t)}
            o1 = {p for t in F1.T[s] for p in itertools.permutations(t)}
            by = collections.defaultdict(list)
            for p in o1: by[tuple(F1.lay.src(r) for r in p)].append(p)
            hts = set()
            for p0 in o0:
                for p1 in by[tuple(F0.lay.tgt(r) for r in p0)]:
                    hts.add(tuple(sorted(self.H[(self.x0[p0[w]], self.x1[p1[w]])] for w in range(3))))
            self.htrip[s] = sorted(hts)

    def bounds(self):
        k = len(self.SC); return 4 * k - 1, 2 * k + 1

    def window_ok(self, upper, lower, L=None):
        U1, L2 = self.bounds()
        w1 = max(sum(upper[h] for h in t) for t in self.htrip[1]); w2 = min(sum(lower[h] for h in t) for t in self.htrip[2])
        return w1 <= U1 and w2 >= L2, w1, w2


def _tables(ch, m, o, f, S, rnd, sw=(1, 2)):
    # sw = (weight of an active T scalar, weight of an ordinary O scalar); Lu: (1, 2)
    def table(t, req):
        F = ch.F[t]; L = F.lay; grp = collections.defaultdict(int)
        for r in F.rows:
            skip = None
            if t == 0:
                if (1 - bit(r, ch.out_bit)) != req: continue
                skip = ch.out_bit
            if t == ch.te:
                if bit(r, ch.emb_bit) != req: continue
                skip = ch.emb_bit
            w = 1; dims = 0
            for b in L.slots:
                if b == skip: continue
                w = w * (m if bit(r, b) else o); dims += L.sd
            for b in L.scal:
                if b == skip: continue
                w = w * (sw[0] if bit(r, b) else sw[1]); dims += 1
            if t == 0: lab = ch.x0[r] if r in F.live else 'B'
            elif t == 1: lab = ch.x1[r] if r in F.live else 'B'
            else: lab = F.e(r)
            grp[(L.src(r), L.tgt(r), lab)] += w / f ** dims
        return {k: (rnd(S * v) if rnd else S * v) for k, v in grp.items()}
    return table


def _head_suffix(ch, table):
    A1 = table(1, None); heads = {}
    for a in (0, 1):
        A0 = table(0, a); Hh = collections.defaultdict(int)
        for (i, p, x), w0 in A0.items():
            for (p2, j, y), w1 in A1.items():
                if p2 == p: Hh[(i, j, 'B' if (x == 'B' or y == 'B') else ch.H[(x, y)])] += w0 * w1
        heads[a] = Hh
    tabs = {}; suff = {}
    for b in (0, 1):
        for j in (0, 1):
            Vt = {(j, 0): 1}
            for t in range(2, ch.n):
                key = (t, b if t == ch.te else None)
                if key not in tabs: tabs[key] = table(t, b if t == ch.te else None)
                ns = collections.defaultdict(int)
                for (pp, g), val in Vt.items():
                    for (p3, qq, e), w in tabs[key].items():
                        if p3 == pp: ns[(qq, 'B' if (g == 'B' or e == 'B') else g + e)] += val * w
                Vt = ns
            suff[b, j] = Vt
    return heads, suff


def exact_matrices(ch, upper, lower, X, Y, f, S, t, O_base=64, tilts=((-718, 9), (6, -137)), sw=(1, 2)):
    """P0 at the prices (X, O_base + Y); P1, P2 at the tilted prices (X t^a, O_base + Y t^b) for (a, b) in tilts
    (Lu's cone (137, 6), (9, 718) gives tilts (-718, 9) and (6, -137))."""
    out = {}
    (a1, b1), (a2, b2) = tilts
    for name, (m, o, rnd) in {'P0': (X, O_base + Y, _floor), 'P1': (X * t ** a1, O_base + Y * t ** b1, _ceil),
                              'P2': (X * t ** a2, O_base + Y * t ** b2, _ceil)}.items():
        heads, suff = _head_suffix(ch, _tables(ch, m, o, f, S, rnd, sw)); P = [[0, 0], [0, 0]]
        for a in (0, 1):
            for b in (0, 1):
                tot = 0
                for (i, j, hh), hw in heads[a].items():
                    for (pi, g), val in suff[b, j].items():
                        if pi == i and (hh == 'B' or g == 'B' or lower[hh] <= g <= upper[hh]): tot += hw * val
                q = Fr(tot) / S ** (ch.n - 1); P[a][b] = _floor(q) if rnd is _floor else _ceil(q)
        out[name] = P
    return out


def certify(ch, M, f, S, grid=10 ** 10):
    """2x2 integer tests (Lu A.4) with D = ch.D: J = floor(rho(P0)), J <= rho(P0) < J+1, tails rho < J."""
    P0, P1, P2 = M['P0'], M['P1'], M['P2']; S = int(S); D = ch.D
    a, b, c, d = P0[0][0], P0[0][1], P0[1][0], P0[1][1]
    ok = all(x > 0 for x in (a, b, c, d)); J = (a + d + isqrt((a - d) ** 2 + 4 * b * c)) // 2
    pp = lambda x: (x - a) * (x - d) - b * c
    ok = ok and (2 * J <= a + d or pp(J) <= 0) and 2 * (J + 1) > a + d and pp(J + 1) > 0
    for Q in (P1, P2):
        u, v, w, x = Q[0][0], Q[0][1], Q[1][0], Q[1][1]; ok = ok and J > max(u, x) and (J - u) * (J - x) > v * w
    fn, fd = f.numerator, f.denominator; lo, hi = 0, 3 * grid
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if J * fn ** D * grid ** D > S * fd ** D * mid ** D: lo = mid
        else: hi = mid - 1
    return ok, J, Fr(lo, grid)


class FastEval:
    def __init__(self, ch, X, Y, f, O_base=64, sw=(1, 2)):
        self.D, self.f = ch.D, float(f)
        heads, suff = _head_suffix(ch, _tables(ch, float(X), O_base + float(Y), float(f), 1.0, None, sw))
        nh = len(ch.heads); G = 2 * len(ch.SC) + 1
        self.C = [[0.0, 0.0], [0.0, 0.0]]; self.W = [[[[0.0] * G for _ in range(nh)] for _ in (0, 1)] for _ in (0, 1)]
        for a in (0, 1):
            for b in (0, 1):
                for (i, j, hh), hw in heads[a].items():
                    for (pi, g), val in suff[b, j].items():
                        if pi != i: continue
                        if hh == 'B' or g == 'B': self.C[a][b] += hw * val
                        else: self.W[a][b][hh][g] += hw * val
        self.prefix = [[[list(itertools.accumulate([0.0] + row)) for row in self.W[a][b]] for b in (0, 1)] for a in (0, 1)]

    def K(self, upper, lower):
        K = [[0.0, 0.0], [0.0, 0.0]]
        for a in (0, 1):
            for b in (0, 1):
                tot = self.C[a][b]
                for h, P in enumerate(self.prefix[a][b]):
                    lo = max(lower[h], 0); hi = min(upper[h], len(P) - 2)
                    if hi >= lo: tot += P[hi + 1] - P[lo]
                K[a][b] = tot
        return K

    def lam(self, upper, lower):
        (a, b), (c, d) = self.K(upper, lower)
        return self.f * ((a + d) / 2 + (((a - d) / 2) ** 2 + b * c) ** 0.5) ** (1.0 / self.D)


def glue(F, layF, G, layG):
    """DEGKM glue of two gadget families into one family with Lu-style layout: new src = F's src, new tgt = G's tgt,
    real bits = F's real bits then G's real bits (in layout order).  Returns (rows, layout)."""
    lf, lg = Lay(layF), Lay(layG)
    rf = lf.slots + lf.scal; rg = lg.slots + lg.scal
    W = 2 + len(rf) + len(rg)
    out = []
    for A in F:
        for B in G:
            if lf.tgt(A) != lg.src(B): continue
            r = bit(A, lf.s) | (bit(B, lg.t) << 1)
            for k, b in enumerate(rf): r |= bit(A, b) << (2 + k)
            for k, b in enumerate(rg): r |= bit(B, b) << (2 + len(rf) + k)
            out.append(r)
    lay = {'W': W, 'src': 0, 'tgt': 1, 'slots': [2 + k for k, b in enumerate(rf) if b in lf.slots] + [2 + len(rf) + k for k, b in enumerate(rg) if b in lg.slots],
           'scalars': [2 + k for k, b in enumerate(rf) if b in lf.scal] + [2 + len(rf) + k for k, b in enumerate(rg) if b in lg.scal]}
    return out, lay
