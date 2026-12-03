"""Shared certificate pipeline for Lu's cap-set construction (lane L1).  stdlib only.

Mathematics: ZeHua Lu, arXiv:2611.30110 (two-colour recursion, closed-walk synchronisation, App. A integer
certificate); general walk length L, embedding step te and the base-family-W0 certificate format: A. LaVerdi,
github.com/alexanderlvdi/capset-lower-bound- (aa3817c), note.md and verify/check_cert.py, which this module follows
as its specification (own code, same formulas).  Companion-path widening (Lu Sec. 3.3) is NOT implemented: W0 only.

Rows are 14-bit masks: bit 0 source port, bit 6 complemented target port, bits 1-5 and 7-11 ten 7-dim slots
(bit 5 = embedded slot at step te), bits 12, 13 scalars (bit 12 = output scalar deleted at step 0).

Main entry points
  Family(rows_with_scores)            structure: witness property, state triples, types, head types, head-type triples
  fam.window_ok(upper, lower, L)      condition (4.1) of LaVerdi's note (Lu (3.2) for L = 14)
  exact_matrices(fam, L, te, upper, lower, X, Y, f, S, t)   integer P0 (floor), P1, P2 (ceil), Lu A.3
  certify(P0, P1, P2, f, S, L)        J = floor(rho(P0)), tail tests, largest certified grid value
  FastEval(fam, L, te, X, Y, f)       float model: K0(windows) = C + sum_h sum_{l_h <= g <= u_h} W_h[g]; for window search
"""
import itertools, collections
from fractions import Fraction as Fr
from math import isqrt, log, exp

PS, PT = 0, 6
DS = [1, 2, 3, 4, 5, 7, 8, 9, 10, 11]
REAL = sum(1 << b for b in DS + [12, 13])
FULL = (1 << 14) - 1
bit = lambda r, k: (r >> k) & 1
src = lambda r: bit(r, PS)
tgt = lambda r: 1 - bit(r, PT)


def parse_fr(s):
    if isinstance(s, (int, Fr)): return Fr(s)
    if s.startswith('10**'): return Fr(10 ** int(s[4:]))
    return Fr(s)


class Family:
    def __init__(self, rows_scores, check_witness=True):
        self.rows = [r for r, e in rows_scores]
        self.score = {r: e for r, e in rows_scores}
        R = sorted(self.rows); N = len(R); self.N = N
        self.problems = []
        if len(set(R)) != N or not all(0 <= r < 1 << 14 for r in R): self.problems.append('rows not distinct 14-bit')
        if len({r & REAL for r in R}) != N: self.problems.append('real projection not injective')
        T = {1: [], 2: []}; bad = 0
        for ia in range(N):
            A = R[ia]
            for ib in range(ia, N):
                B = R[ib]; AB = A & B; Ab = A & ~B; aB = ~A & B
                sab = src(A) + src(B); tab = tgt(A) + tgt(B)
                for ic in range(ib, N):
                    C = R[ic]
                    two = (AB & ~C) | (Ab & C) | (aB & C)
                    if check_witness and not (ia == ib == ic) and not (two & FULL): bad += 1
                    s = sab + src(C)
                    if s not in (1, 2) or tab + tgt(C) != s or two & REAL: continue
                    T[s].append((A, B, C))
        if bad: self.problems.append(f'witness property fails on {bad} triples')
        self.T = T
        live = {s: {x for t in T[s] for x in t} for s in (1, 2)}
        if live[1] != live[2]: self.problems.append('live rows differ between states')
        self.live = live[1]
        for r in self.rows:
            if (self.score[r] is None) != (r not in self.live): self.problems.append(f'score/null mismatch row {r}'); break
        DSUM = {1: 4, 2: 2}
        if not all(sum(self.score[x] for x in t) == DSUM[s] for s in (1, 2) for t in T[s]):
            self.problems.append('score conservation fails')
        tup = lambda r: (src(r), tgt(r), sum(bit(r, k) for k in DS), 2 - bit(r, 12) - bit(r, 13), 1 - bit(r, 12), self.score[r])
        live_rows = [r for r in self.rows if self.score[r] is not None]
        self.types = sorted({tup(r) for r in live_rows})
        self.xt = {r: self.types.index(tup(r)) for r in live_rows}
        nt = len(self.types)
        self.heads = [(a, b) for a in range(nt) for b in range(nt) if self.types[a][1] == self.types[b][0]]
        self.H = {hb: i for i, hb in enumerate(self.heads)}
        self.htrip = {}
        for s in (1, 2):
            ordered = set()
            for t in T[s]:
                for p in itertools.permutations(t): ordered.add(p)
            by_src = collections.defaultdict(list)
            for p in ordered: by_src[tuple(src(r) for r in p)].append(p)
            hts = set()
            for p0 in ordered:
                for p1 in by_src[tuple(tgt(r) for r in p0)]:
                    hts.add(tuple(sorted(self.H[(self.xt[p0[w]], self.xt[p1[w]])] for w in range(3))))
            self.htrip[s] = sorted(hts)

    def window_ok(self, upper, lower, L):
        U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1
        w1 = max(sum(upper[h] for h in t) for t in self.htrip[1])
        w2 = min(sum(lower[h] for h in t) for t in self.htrip[2])
        return w1 <= U1 and w2 >= L2, w1, w2


def _row_tables(fam, L, te, m, o, f, S, rnd):
    """Per-step one-row weight tables (Lu A.3), rounded with rnd at scale S.  m, o: prices of a T / O letter slot."""
    pw_m = [m ** k for k in range(11)]; pw_o = [o ** k for k in range(11)]
    sc = fam.score
    def table(d, req):
        grp = collections.defaultdict(collections.Counter)
        for r in fam.rows:
            nu = 2 - bit(r, 12) - bit(r, 13); k = sum(bit(r, c) for c in DS)
            dl = 1 if d == te else 0
            if d == 0 and (1 - bit(r, 12)) != req: continue
            if d == te:
                if bit(r, 5) != req: continue
                k -= req
            e = sc[r]
            key = (src(r), tgt(r), (fam.xt[r] if e is not None else 'B') if d in (0, 1) else (e if e is not None else 'B'))
            grp[key][(nu - ((1 - bit(r, 12)) if d == 0 else 0), k, dl)] += 1
        out = {}
        for key, cn in grp.items():
            tot = 0
            for (ex, k, dl), c in cn.items():
                tot += c * 2 ** ex * pw_m[k] * pw_o[10 - dl - k] / f ** (7 * (10 - dl) + 2)
            out[key] = rnd(S * tot) if rnd else S * tot
        return out
    return table


def _floor(q): return q.numerator // q.denominator
def _ceil(q): return -((-q.numerator) // q.denominator)


def _head_suffix(fam, L, te, table):
    """For a in {0,1} (output colour) and b in {0,1} (embedded colour): head weights Hh[(i,j,hh)] and suffix
    score distributions Vt[j][(i, g)] (g = suffix score or 'B').  Values are whatever type table() returns."""
    A1 = table(1, None); A_mid = table(2, None); A_te = {b: table(te, b) for b in (0, 1)}
    heads = {}
    for a in (0, 1):
        A0 = table(0, a)
        Hh = collections.defaultdict(int)
        for (i, p, x), w0 in A0.items():
            for (p2, j, y), w1 in A1.items():
                if p2 != p: continue
                hh = 'B' if (x == 'B' or y == 'B') else fam.H[(x, y)]
                Hh[(i, j, hh)] += w0 * w1
        heads[a] = Hh
    suff = {}
    for b in (0, 1):
        for j in (0, 1):
            Vt = {(j, 0): 1}
            for d in range(2, L):
                tab = A_te[b] if d == te else A_mid; ns = collections.defaultdict(int)
                for (pp, g), val in Vt.items():
                    for (p3, qq, e), w in tab.items():
                        if p3 != pp: continue
                        ng = 'B' if (g == 'B' or e == 'B') else g + e
                        ns[(qq, ng)] += val * w
                Vt = ns
            suff[b, j] = Vt
    return heads, suff


def exact_matrices(fam, L, te, upper, lower, X, Y, f, S, t):
    """Integer matrices P0 (floor), P1, P2 (ceil) of Lu A.3 for the base family W0 (general L, te)."""
    out = {}
    for name, (m, o, rnd) in {'P0': (X, 64 + Y, _floor), 'P1': (X * t ** -718, 64 + Y * t ** 9, _ceil),
                              'P2': (X * t ** 6, 64 + Y * t ** -137, _ceil)}.items():
        heads, suff = _head_suffix(fam, L, te, _row_tables(fam, L, te, m, o, f, S, rnd))
        P = [[0, 0], [0, 0]]
        for a in (0, 1):
            for b in (0, 1):
                Ltot = 0
                for (i, j, hh), hw in heads[a].items():
                    for (pi, g), val in suff[b, j].items():
                        if pi != i: continue
                        if hh == 'B' or g == 'B' or lower[hh] <= g <= upper[hh]: Ltot += hw * val
                q = f * Ltot / S ** (L - 1)
                P[a][b] = _floor(q) if rnd is _floor else _ceil(q)
        out[name] = P
    return out


def certify(P0, P1, P2, f, S, L, grid=10 ** 10):
    """Lu A.4-A.6 for general L.  Returns (ok, J, best) where best = largest grid value g/grid with
    f (J/S)^(1/D) > g/grid, D = 72L - 8; ok iff P0 > 0, J <= rho(P0) < J+1 and both tails have rho < J."""
    S = int(S); D = 72 * L - 8
    a, b, c, d = P0[0][0], P0[0][1], P0[1][0], P0[1][1]
    ok = all(x > 0 for x in (a, b, c, d))
    J = (a + d + isqrt((a - d) ** 2 + 4 * b * c)) // 2
    pp = lambda x: (x - a) * (x - d) - b * c
    ok = ok and (2 * J <= a + d or pp(J) <= 0) and 2 * (J + 1) > a + d and pp(J + 1) > 0
    for Q in (P1, P2):
        u, v, w, x = Q[0][0], Q[0][1], Q[1][0], Q[1][1]
        ok = ok and J > max(u, x) and (J - u) * (J - x) > v * w
    fn, fd = f.numerator, f.denominator
    lo, hi = 0, 3 * grid
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if J * fn ** D * grid ** D > S * fd ** D * mid ** D: lo = mid
        else: hi = mid - 1
    return ok, J, Fr(lo, grid)


class FastEval:
    """Float model of K0 as a function of the windows: K0_ab = C_ab + sum_h sum_{l_h<=g<=u_h} W_ab[h][g]
    (normalised by S f^-D like P0/S).  Exactly linear in the admitted (head, score) cells, so window moves are cheap."""
    def __init__(self, fam, L, te, X, Y, f):
        self.L, self.D, self.f = L, 72 * L - 8, float(f)
        m, o = float(X), 64 + float(Y); fF = float(f)
        tab = _row_tables(fam, L, te, m, o, fF, 1.0, None)
        heads, suff = _head_suffix(fam, L, te, tab)
        nh = len(fam.heads); G = 2 * (L - 2) + 1
        self.C = [[0.0, 0.0], [0.0, 0.0]]; self.W = [[[[0.0] * G for _ in range(nh)] for _ in (0, 1)] for _ in (0, 1)]
        for a in (0, 1):
            for b in (0, 1):
                for (i, j, hh), hw in heads[a].items():
                    for (pi, g), val in suff[b, j].items():
                        if pi != i: continue
                        if hh == 'B' or g == 'B': self.C[a][b] += fF * hw * val
                        else: self.W[a][b][hh][g] += fF * hw * val
        self.prefix = [[[list(itertools.accumulate([0.0] + row)) for row in self.W[a][b]] for b in (0, 1)] for a in (0, 1)]

    def K(self, upper, lower):
        K = [[0.0, 0.0], [0.0, 0.0]]
        for a in (0, 1):
            for b in (0, 1):
                tot = self.C[a][b]; pre = self.prefix[a][b]
                for h, P in enumerate(pre):
                    lo = max(lower[h], 0); hi = min(upper[h], len(P) - 2)
                    if hi >= lo: tot += P[hi + 1] - P[lo]
                K[a][b] = tot
        return K

    def lam(self, upper, lower):
        (a, b), (c, d) = self.K(upper, lower)
        rho = (a + d) / 2 + (((a - d) / 2) ** 2 + b * c) ** 0.5
        return self.f * rho ** (1.0 / self.D)
