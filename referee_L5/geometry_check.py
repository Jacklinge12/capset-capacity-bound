#!/usr/bin/env python3
"""L5: independent check of Lu's Appendix B geometry (arXiv:2611.30110), from the paper's Table 4 and the
listed sets E, C, D+, D-. Standard library only. Verifies every property the filling argument (Sec. 5) uses."""
import itertools, sys

TABLE4 = """0 6c36000 4e000009c000000001b0 27000004e0000001b0
1 1008180 1000000200000000040 8000001000000040
2 201030 1000000200000000008 8000001000000008
3 100920 1000000200000000004 8000001000000004
4 40244 105800020b0000000001 b0080016010000000001
5 4020c 80c80010190000000001 190400032080000000001
6 80490 1000000200000000002 8000001000000002
7 40242 20980004130000000001 130100026020000000001
8 4020a 100d000201a0000000001 1a0800034100000000001"""
E = [9, 18, 81, 162]
DP = [4, 972, 1952]; DM = [8, 976, 1944]
C = [247, 494, 733, 973, 975, 980, 1222, 1466, 1706, 1946, 1948, 1950]
DEG10 = [1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]

def vec(n): return tuple((n // 3 ** j) % 3 for j in range(7))
def num(v): return sum(x * 3 ** j for j, x in enumerate(v))
def neg(n): return num(tuple((-x) % 3 for x in vec(n)))
def add(a, b): return num(tuple((x + y) % 3 for x, y in zip(vec(a), vec(b))))
def third(a, b): return neg(add(a, b))          # c with a + b + c = 0

fails = []
def need(c, msg):
    print(('OK   ' if c else 'FAIL ') + msg)
    if not c: fails.append(msg)

T0 = set()
for line in TABLE4.splitlines():
    j, *hx = line.split()
    for i, h in enumerate(hx):
        x = int(h, 16)
        for k in range(81):
            if x >> k & 1:
                T0.add(243 * int(j) + 81 * i + k)
need(len(T0) == 160 and max(T0) < 2187, '|T0| = 160 (from Table 4)')
# T0 itself should be a cap? (projection of a cap with 2-point fibres): not required; report
negT0T0 = {third(a, b) for a in T0 for b in T0}      # -a-b, a = b allowed
U = set(range(2187)) - negT0T0
M = T0 | set(E) | set(C) | set(DP) | set(DM)
need(len(U) == 200, '|U| = 200, U = F_3^7 minus (-T0-T0)')
need(len(M) == 182 and len(T0) + len(E) + len(C) + len(DP) + len(DM) == 182, '|M| = 182 (disjoint union T0,E,C,D+,D-)')
need(not (M & U), 'M and U disjoint')
negMM = {third(a, b) for a in M for b in M}
need(not (negMM & U), '(-M-M) cap U empty  [Axiom 1: no zero-sum triple T,T,O]')

def lines(S):
    S = set(S); out = set()
    for a, b in itertools.combinations(sorted(S), 2):
        c = third(a, b)
        if c in S and c != a and c != b:
            out.add(tuple(sorted((a, b, c))))
    return out

# ---- U
LU = lines(U)
deg = {p: 0 for p in U}
for l in LU:
    for p in l: deg[p] += 1
iso = [p for p in U if deg[p] == 0]
need(len(LU) == 80, 'U has 80 proper lines (got %d)' % len(LU))
need(len(iso) == 64, 'U has 64 isolated points')
need(sorted(p for p in U if deg[p] == 10) == sorted(DEG10), 'the 8 degree-10 points of U are as listed')
# colouring: try to 3-colour active points so every line is rainbow, zero class = DEG10 (Lu's recipe)
col = {p: 0 for p in DEG10}
need(all(sum(1 for p in l if p in col) == 1 for l in LU), 'every line of U has exactly one degree-10 point')
adj = {p: set() for p in U if deg[p] > 0 and p not in col}
for l in LU:
    a, b = [p for p in l if p not in col]
    adj[a].add(b); adj[b].add(a)
ok = True
for s in sorted(adj):
    if s in col: continue
    col[s] = 1; stack = [s]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in col: col[y] = -col[x]; stack.append(y)
            elif col[y] == col[x]: ok = False
need(ok, 'U active graph bipartite: every line gets colours 0,+1,-1')
sizes = [sum(1 for p in col if col[p] == c) for c in (-1, 0, 1)]
need(sizes == [64, 8, 64], 'U colour classes have sizes 64, 8, 64 (got %s)' % sizes)
need(all(not lines([p for p in col if col[p] == c]) for c in (-1, 0, 1)), 'each U colour class is a cap set')
need(all(sorted(col[p] for p in l) == [-1, 0, 1] for l in LU), 'all 80 lines of U are rainbow')

def colourings(points, L, fixed, nonzero):
    """All maps c: points -> {-1,0,1} with c = fixed on its keys, c(p) in {+1,-1} for p in nonzero, every line of
    L (restricted to points) summing to 0 mod 3. Propagation, then enumeration of free sign components."""
    points = set(points)
    L = [l for l in L if all(p in points for p in l)]
    def propagate(c):
        ch = True
        while ch:
            ch = False
            for l in L:
                kn = [p for p in l if p in c]; un = [p for p in l if p not in c]
                if not un:
                    if sum(c[p] for p in l) % 3: return None
                elif len(un) == 1:
                    v = (-(c[kn[0]] + c[kn[1]]) + 1) % 3 - 1
                    if un[0] in nonzero and v == 0: return None
                    c[un[0]] = v; ch = True
                elif len(un) == 2 and all(p in nonzero for p in un) and c[kn[0]] != 0:
                    # k + x + y = 0 with x, y in {+1,-1} and k = +-1 forces x = y = k
                    for p in un: c[p] = c[kn[0]]
                    ch = True
        return c
    base = propagate(dict(fixed))
    if base is None:
        return []
    rest = sorted(p for p in points if p not in base)
    adj = {p: set() for p in rest}
    for l in L:
        u = [p for p in l if p in adj]
        for a in u:
            for b in u:
                if a != b: adj[a].add(b)
    seeds, seen = [], set()
    for p in rest:
        if p in seen: continue
        seeds.append(p); st = [p]; seen.add(p)
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
    assert len(seeds) <= 16, 'too many free components'
    out = []
    for bits in range(2 ** len(seeds)):
        c = dict(base)
        for i, sd in enumerate(seeds):
            c[sd] = 1 if bits >> i & 1 else -1
        c = propagate(c)
        if c is None or len(c) != len(points): continue
        if all(sum(c[p] for p in l) % 3 == 0 for l in L) and all(c[p] != 0 for p in nonzero):
            out.append(c)
    return out

def check_fibre(F, sgn, seeds2, need):
    zero2, minus2, plus2 = seeds2
    LF = lines(F)
    need(len(LF) == 35, 'fibre %+d has 35 internal lines (got %d)' % (sgn, len(LF)))
    isoF = [p for p in F if not any(p in l for l in LF)]
    need(len(isoF) == 24, 'fibre %+d has 24 isolated points' % sgn)
    rest = set(F) - set(isoF)
    need({zero2, minus2, plus2} <= rest, 'fibre %+d: second-level seeds lie in the 59-point part' % sgn)
    opts = colourings(rest, LF, {zero2: 0, minus2: -1, plus2: 1}, rest - {zero2})
    found = None
    for psi in opts:
        sub = {c: [p for p in rest if psi[p] == c] for c in (-1, 0, 1)}
        if [len(sub[c]) for c in (-1, 0, 1)] != [29, 1, 29]: continue
        okstar = True
        for c in (-1, 1):
            LS = lines(sub[c])
            centres = set.intersection(*[set(l) for l in LS]) if LS else set()
            pts = set().union(*[set(l) for l in LS]) if LS else set()
            disj = all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(LS, 2))
            if not (len(LS) == 11 and len(centres) == 1 and disj and len(pts) == 23): okstar = False
        inner = sum(1 for l in LF if len({psi[p] for p in l}) == 1)
        if okstar and inner == 22:
            found = psi; break
    need(found is not None, 'fibre %+d: second-level colouring (%d candidates) with sizes 29,1,29, zero-sum on all 35 lines, 13 rainbow + 22 internal, each 29-fibre = 11-spoke star on 23 points + 6 isolated' % (sgn, len(opts)))

def check_M(phi, need):
    need(len(phi) == 182, 'first-level colouring covers all 182 points of M')
    need(all(sum(phi[p] for p in l) % 3 == 0 for l in LM), 'every line of M has colour sum 0 (inside one fibre or rainbow)')
    fib = {c: [p for p in M if phi[p] == c] for c in (-1, 0, 1)}
    need([len(fib[c]) for c in (-1, 0, 1)] == [83, 16, 83], 'M fibres sizes 83, 16, 83 (got %s)' % [len(fib[c]) for c in (-1, 0, 1)])
    need(sorted(fib[0]) == sorted(E + C), 'zero fibre = E union C')
    rain = [l for l in LM if len({phi[p] for p in l}) == 3]
    need(len(rain) == 258, '258 rainbow lines (got %d)' % len(rain))
    LZ = lines(fib[0])
    need(len(LZ) == 8 and all(set(l) <= set(C) for l in LZ), 'zero fibre: 8 lines, all inside C')
    need(all(sum(1 for l in LZ if p in l) == 2 for p in C), 'every point of C on exactly two lines')
    f = lambda n: (vec(n)[1] + vec(n)[6]) % 3
    need(all(sorted(f(p) for p in l) == [0, 1, 2] for l in LZ), 'f(v) = v1 + v6 maps every C line onto F_3')
    need(all(sum(1 for p in C if f(p) == c) == 4 for c in range(3)), 'f has 4 preimages per value in C')
    need(all(not any(p in l for l in LZ) for p in E), 'E isolated in the zero fibre')
    check_fibre(fib[1], 1, (1952, 4, 972), need)
    check_fibre(fib[-1], -1, (976, 8, 1944), need)

# ---- M
LM = lines(M)
fixed = {p: 0 for p in E + C}
fixed.update({p: 1 for p in DP}); fixed.update({p: -1 for p in DM})
opts = colourings(M, LM, fixed, set(T0))
print('first-level colourings of M consistent with Lu (E,C -> 0, D+- -> +-1, T0 -> +-1): %d' % len(opts))
good = []; last = []
for ph in opts:
    errs = []
    check_M(ph, lambda c, m: errs.append(m) if not c else None)
    if not errs: good.append(ph)
    else: last = errs
print('of these, satisfying every property used in Sec. 5: %d' % len(good))
if not good: print('  example failures:', last[:3])
need(len(good) > 0, 'a colouring of M with all of Lu App. B properties exists')
if good:
    check_M(good[0], need)
print('ALL GEOMETRY CHECKS PASS' if not fails else 'FAILURES: %d' % len(fails))
sys.exit(1 if fails else 0)
