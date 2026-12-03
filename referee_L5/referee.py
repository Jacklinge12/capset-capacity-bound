#!/usr/bin/env python3
"""L5 referee checker for Lu-type cap set certificates (base family W0, any walk length L).

Written from Lu, arXiv:2611.30110 (Sections 2-5, Appendix A) and from the certificate field list of
LaVerdi's note (Section 5). No code from Lu's or LaVerdi's packages is used or imported.
Standard library only.  Usage:  python referee.py cert.json [cert2.json ...]
Certificates in one call are checked in order; a certificate's seed z must be <= Lu's Theorem 1.1
value, or <= the target of a certificate accepted earlier in the same call.

What is checked (all exact, or fixed point with rigorous directed rounding):
 F1 rows: distinct 14-bit masks.
 F2 witness property: every multiset {a,b,c} of rows, not all equal, has a bit with exactly two 1s.
 F3 state triples T_s (s=1,2): multisets with no real bit (all bits except 0,6) carrying exactly two 1s,
    s ones among the source ports r0 and s ones among the target ports 1-r6.
 F4 live rows = rows in some triple of T_1 or T_2; score (integer or exact rational) is null exactly on non-live rows;
    conservation e(a)+e(b)+e(c) = 4 on T_1 and = 2 on T_2.
 F5 row types (i,j,k,sigma,a,e) as in Lu A.3; head types = ordered pairs (x,y) with j_x = i_y, lex order;
    number of heads equals len(upper) = len(lower).
 F6 head-type triples H_s derived from ordered type triples realisable in T_s at two consecutive steps;
    window condition: sum u < 4(L-2) on H_1, sum l > 2(L-2) on H_2 (multiplicity counted; rational allowed).
 P  price witnesses s,v,p,q at seed z (Lu Prop 5.2, test (A.1)) with node rates replaced by LOWER bounds
    from Lu's Table 2 (floors at 1e-12); valid because every price test is increasing in eta_b and B_b
    (see REFEREE.md).  X = N p, Y = 128 q.
 K  transfer matrices K0 = K(X,Y), K- = K(X t^-718, Y t^9), K+ = K(X t^6, Y t^-137) over closed walks of
    W0, normalised by target^(72L-7); K0 rounded down, K+- rounded up (fixed point 2^-PREC).
 S  rho(K0) > 1/target > max(rho(K-), rho(K+)), i.e. Lambda >= rho(K0)^(1/D) > target, D = 72L-8.
"""
import json, sys, itertools, time
from fractions import Fraction as Fr

PREC = 320                     # fixed point bits
LU_Z = Fr('2.229206468135675727981404')   # Lu, Theorem 1.1 (strict lower bound)
# Lu Table 2: floor(1e12 * eta_b), floor(1e12 * B_b)
TABLE2 = {144: (313436531305, 328092514121), 182: (313436531305, 328035264355),
          183: (313436531305, 328032524173), 252: (313436531305, 327984670844),
          641: (313436531305, 327904358794)}
# row layout (default: Lu's 14-bit rows); set_layout() switches to a general layout (e.g. 8-bit gadget steps)
LAY = {}
def set_layout(W=14, src=0, tgt=6, slots=(1, 2, 3, 4, 5, 7, 8, 9, 10, 11), scalars=(12, 13), out_bit=12, emb_bit=5):
    global REAL, SEVEN, SCAL, REALMASK, WBITS, SRC, TGT, OUT, EMB, DIMS
    WBITS, SRC, TGT, OUT, EMB = W, src, tgt, out_bit, emb_bit
    SEVEN = list(slots); SCAL = list(scalars)
    REAL = [d for d in range(W) if d not in (src, tgt)]
    need(sorted(REAL) == sorted(SEVEN + SCAL), 'layout: every non-port bit must be exactly one slot or scalar')
    need(out_bit in SCAL and emb_bit in SEVEN, 'layout: out_bit must be a scalar and emb_bit a 7-dim slot')
    REALMASK = sum(1 << d for d in REAL)
    DIMS = 7 * len(SEVEN) + len(SCAL)


class Fail(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Fail(msg)

def bit(r, d):
    return (r >> d) & 1

def src(r): return bit(r, SRC)
def tgt(r): return 1 - bit(r, TGT)

# ---------------------------------------------------------------- family
def family_checks(rows, scores, log, scores_check=True):
    n = len(rows)
    need(len(set(rows)) == n, 'F1 duplicate rows')
    need(all(0 <= r < 1 << WBITS for r in rows), 'F1 row out of range')
    T = {1: [], 2: []}
    bad_witness = 0
    t0 = time.time()
    for a in range(n):
        ra = rows[a]
        for b in range(a, n):
            rb = rows[b]
            ab = ra & rb; aob = ra | rb
            for c in range(b, n):
                rc = rows[c]
                # bits with exactly two ones
                two = (ab & ~rc) | (ra & rc & ~rb) | (rb & rc & ~ra)
                if not (a == b == c) and two == 0:
                    bad_witness += 1
                if two & REALMASK:
                    continue
                s_src = src(ra) + src(rb) + src(rc)
                s_tgt = tgt(ra) + tgt(rb) + tgt(rc)
                if s_src == s_tgt and s_src in (1, 2):
                    T[s_src].append((a, b, c))
    need(bad_witness == 0, 'F2 witness property fails on %d multisets' % bad_witness)
    log('F2 witness property: OK over all %d multisets (%.0fs)' % (n * (n + 1) * (n + 2) // 6, time.time() - t0))
    live1 = {x for t in T[1] for x in t}; live2 = {x for t in T[2] for x in t}
    live = live1 | live2
    log('F3 |T1|=%d |T2|=%d live: state1 %d, state2 %d, union %d of %d rows' % (len(T[1]), len(T[2]), len(live1), len(live2), len(live), n))
    if not scores_check:
        return T, live
    for x in range(n):
        if x in live:
            need(isinstance(scores[x], Fr), 'F4 live row %d has no score' % rows[x])
        else:
            need(scores[x] is None, 'F4 non-live row %d has a score' % rows[x])
    for s, want in ((1, 4), (2, 2)):
        for (a, b, c) in T[s]:
            need(scores[a] + scores[b] + scores[c] == want, 'F4 conservation fails on %s in state %d' % ((rows[a], rows[b], rows[c]), s))
    log('F4 scores: null exactly on the %d non-live rows; conservation holds on all state triples' % (n - len(live)))
    return T, live

def row_tuple(r, e):
    k = sum(bit(r, d) for d in SEVEN)
    sigma = sum(1 - bit(r, d) for d in SCAL)
    a = 1 - bit(r, OUT)
    return (src(r), tgt(r), k, sigma, a, e)

def head_checks(rows, scores, T, live, upper, lower, L, log):
    tuples = sorted({row_tuple(rows[x], scores[x]) for x in live})
    tid = {t: i for i, t in enumerate(tuples)}
    typ = {x: tid[row_tuple(rows[x], scores[x])] for x in live}
    heads = [(x, y) for x in range(len(tuples)) for y in range(len(tuples)) if tuples[x][1] == tuples[y][0]]
    hid = {h: i for i, h in enumerate(heads)}
    need(len(heads) == len(upper) == len(lower), 'F5 %d head types but %d/%d thresholds' % (len(heads), len(upper), len(lower)))
    log('F5 %d row types, %d head types' % (len(tuples), len(heads)))
    H = {}; global ORD; ORD = {}
    for s in (1, 2):
        ordered = set()
        for t in T[s]:
            for perm in set(itertools.permutations(t)):
                ordered.add(tuple(typ[x] for x in perm))
        trip = set()
        for X in ordered:
            for Y in ordered:
                if all(tuples[X[i]][1] == tuples[Y[i]][0] for i in range(3)):
                    trip.add(tuple(sorted(hid[(X[i], Y[i])] for i in range(3))))
        H[s] = trip
        ORD[s] = ordered
    m = L - 2
    worst1 = max(sum(upper[h] for h in t) for t in H[1])
    worst2 = min(sum(lower[h] for h in t) for t in H[2])
    # strict forms (Lu 3.2 / LaVerdi (3)); for integer data equivalent to <= 4m-1 and >= 2m+1
    need(worst1 < 4 * m, 'F6 window: a state-1 head triple has sum u = %s >= %s' % (worst1, 4 * m))
    need(worst2 > 2 * m, 'F6 window: a state-2 head triple has sum l = %s <= %s' % (worst2, 2 * m))
    log('F6 head-type triples: %d (state 1), %d (state 2); max sum u = %s < %d, min sum l = %s > %d' % (len(H[1]), len(H[2]), worst1, 4 * m, worst2, 2 * m))
    return tuples, typ, heads, hid, H

# ---------------------------------------------------------------- prices
def below_H(h, u, eta, B, kap):
    """h < H_b(u), H_b = spectral radius of [[kap eta u, kap eta],[kap B, 0]] (h > 0)."""
    return h > 0 and h * (h - kap * eta * u) < kap * kap * eta * B

def price_tests(z, s, v, p, q):
    """Lu's four tests (A.1) with Table-2 lower bounds; returns (ok list, X, Y)"""
    eta = {b: Fr(TABLE2[b][0], 10 ** 12) for b in TABLE2}
    Bb = {b: Fr(TABLE2[b][1], 10 ** 12) for b in TABLE2}
    kap = z / 3
    D = 12 + 44 * s
    N = 48 + 2 * D * v
    x = (4 + 4 * z) / N
    y = Fr(1, 16)
    U0 = kap * eta[183] * (3 * x + 180 * y)
    R0 = kap * Bb[183] / U0
    ok = [below_H(s ** 251, Fr(251, 22), eta[252], Bb[252], kap),
          below_H(v ** 640, Fr(640) / D, eta[641], Bb[641], kap),
          below_H(p ** 137 * q ** 6, 137 * x + 6 * y, eta[144], Bb[144], kap),
          below_H(p ** 9 * q ** 718 / U0 ** 3, 3 * R0 + 178 * y, eta[182], Bb[182], kap)]
    return ok, N * p, 128 * q

def derive_witnesses(z):
    """own witnesses: largest grid values (1e-40) passing the tests, via 60-digit Decimal and exact checks"""
    from decimal import Decimal as De, getcontext
    getcontext().prec = 60
    eta = {b: De(TABLE2[b][0]) / De(10) ** 12 for b in TABLE2}
    Bb = {b: De(TABLE2[b][1]) / De(10) ** 12 for b in TABLE2}
    zd = De(z.numerator) / De(z.denominator)
    kap = zd / 3
    def H(b, u):
        e, B = eta[b], Bb[b]
        tr = kap * e * u
        return (tr + (tr * tr + 4 * kap * kap * e * B).sqrt()) / 2
    G = De(10) ** 40
    def down(d, margin):   # rational slightly below d
        return Fr(int((d * (1 - De(10) ** -margin)) * G), 10 ** 40)
    s = down(H(252, De(251) / 22) ** (De(1) / 251), 45)
    Dd = 12 + 44 * De(s.numerator) / De(s.denominator)
    v = down(H(641, 640 / Dd) ** (De(1) / 640), 45)
    Nd = 48 + 2 * Dd * De(v.numerator) / De(v.denominator)
    x = (4 + 4 * zd) / Nd; y = De(1) / 16
    U0 = kap * eta[183] * (3 * x + 180 * y); R0 = kap * Bb[183] / U0
    H1 = H(144, 137 * x + 6 * y); H2 = U0 ** 3 * H(182, 3 * R0 + 178 * y)
    # p^137 q^6 = H1, p^9 q^718 = H2  (logs)
    l1, l2 = H1.ln(), H2.ln()
    det = De(137) * 718 - De(6) * 9
    lp = (l1 * 718 - l2 * 6) / det
    lq = (De(137) * l2 - De(9) * l1) / det
    p = down(lp.exp(), 45); q = down(lq.exp(), 45)
    return s, v, p, q

def prices(z, w, log):
    s, v, p, q = (Fr(w[k]) for k in 'svpq')
    need(z > 1 and min(s, v, p, q) > 0, 'P positivity')
    ok, X, Y = price_tests(z, s, v, p, q)
    if all(ok):
        log('P certificate witnesses pass with Table-2 lower bounds on node rates')
    else:
        log('P INFO certificate witnesses fail tests %s with Table-2 lower bounds (they assume exact rates); deriving own witnesses' % [i + 1 for i in range(4) if not ok[i]])
        s, v, p, q = derive_witnesses(z)
        ok, X, Y = price_tests(z, s, v, p, q)
        need(all(ok) and min(s, v, p, q) > 0, 'P own witnesses fail (internal error)')
        log('P own witnesses pass all four tests exactly with Table-2 lower bounds')
    log('P X = N p = %.15f, Y = 128 q = %.15f' % (float(X), float(Y)))
    return X, Y

# ---------------------------------------------------------------- transfer matrix
def fx(fr, up):
    """fixed point integer for nonnegative rational fr, rounded down or up"""
    n, d = fr.numerator << PREC, fr.denominator
    return -((-n) // d) if up else n // d

def mul(a, b, up):
    p = a * b
    return -((-p) >> PREC) if up else p >> PREC

def kmatrix(rows, scores, live, typ, hid, upper, lower, L, te, X, Y, c, up, W=None, PH=None):
    """K / c^(72L-7) for the base family, fixed point, entries rounded down (up=False) or up."""
    memo = {}
    def weight(r, step, b_req):
        """exact weight of row r at a step, or None if not allowed; normalised by c^dims"""
        k = sum(bit(r, d) for d in SEVEN); m = len(SEVEN) - k
        sig = sum(1 - bit(r, d) for d in SCAL)
        dims = DIMS
        if step == te:
            if bit(r, EMB) != b_req:
                return None
            k -= bit(r, EMB); m -= 1 - bit(r, EMB); dims = DIMS - 7
        if step == 0:
            sig -= 1 - bit(r, OUT)           # deleted output scalar contributes 1
        key = (k, m, sig, dims)
        if key not in memo:
            memo[key] = Fr(2) ** sig * X ** k * (64 + Y) ** m / c ** dims
        return memo[key]
    K = [[0, 0], [0, 0]]
    B = 'B'
    XCACHE = {}
    for b in (0, 1):
        # suffix tables per step: key (i, j, e or B) -> fixed weight
        def table(step):
            acc = {}
            for x, r in enumerate(rows):
                w = weight(r, step, b)
                if w is None:
                    continue
                key = (src(r), tgt(r), scores[x] if x in live else B)
                acc[key] = acc.get(key, 0) + w
            return {k: fx(v, up) for k, v in acc.items() if v}
        tabs = {st: table(st) for st in range(2, L)}
        # suffix DP from each start port
        suf = {}
        for j in (0, 1):
            V = {(j, 0): fx(Fr(1), up)}
            for st in range(2, L):
                NV = {}
                for (p, g), val in V.items():
                    for (i, q, e), w in tabs[st].items():
                        if i != p:
                            continue
                        ng = B if (g == B or e == B) else g + e
                        NV[(q, ng)] = NV.get((q, ng), 0) + mul(val, w, up)
                V = NV
            suf[j] = V
        for a in (0, 1):
            # head: steps 0 and 1, aggregated by (src, tgt, type or B)
            def agg(step, cond):
                acc = {}
                for x, r in enumerate(rows):
                    if not cond(r):
                        continue
                    w = weight(r, step, b)
                    if w is None:
                        continue
                    key = (src(r), tgt(r), typ[x] if x in live else B)
                    acc[key] = acc.get(key, 0) + w
                return acc
            A0 = agg(0, lambda r: 1 - bit(r, OUT) == a)
            A1 = agg(1, lambda r: True)
            h0 = {}
            for (i0, j0, x), w0 in A0.items():
                for (i1, j1, y), w1 in A1.items():
                    if j0 != i1:
                        continue
                    hk = hid[(x, y)] if (x != B and y != B) else B
                    key = (i0, j1, hk)
                    h0[key] = h0.get(key, 0) + w0 * w1
            total = 0
            for (i0, j1, hk), hw in h0.items():
                hwf = fx(hw, up)
                for (q, g), val in suf[j1].items():
                    if q != i0:
                        continue
                    if hk == B or g == B or lower[hk] <= g <= upper[hk]:
                        total += mul(hwf, val, up)
            if W is not None:
                for s_ in (1, 2):
                    def xtable(step):
                        acc = {}
                        for x, r in enumerate(rows):
                            if x not in live: continue
                            w = weight(r, step, b)
                            if w is None: continue
                            bm = W['Bs'][s_].get(x)
                            if bm is None: continue
                            key = (src(r), tgt(r), scores[x], tuple(sorted(bm.items())))
                            acc[key] = acc.get(key, 0) + w
                        return {k: fx(v, up) for k, v in acc.items() if v}
                    if ('xt', s_, b) not in XCACHE:
                        XCACHE[('xt', s_, b)] = {st: xtable(st) for st in range(2, L)}
                    xt = XCACHE[('xt', s_, b)]
                    for (i0, j1, hk), hw in h0.items():
                        if hk == B or hk not in W['I'][s_]:
                            continue
                        ck = ('xs', s_, b, j1)
                        if ck not in XCACHE:
                            ident = {(0, 0): 1, (0, 1): 0, (1, 0): 0, (1, 1): 1}
                            V = {(j1, 0, tuple(sorted(ident.items()))): fx(Fr(1), up)}
                            for st in range(2, L):
                                NV = {}
                                for (p, g, Mt), val in V.items():
                                    Md = dict(Mt)
                                    for (i, q, e, Bt), w in xt[st].items():
                                        if i != p: continue
                                        nk = (q, g + e, tuple(sorted(setmul(Md, dict(Bt)).items())))
                                        NV[nk] = NV.get(nk, 0) + mul(val, w, up)
                                V = NV
                            XCACHE[ck] = V
                        hwf = fx(hw, up)
                        for (q, g, Mt), val in XCACHE[ck].items():
                            if q != i0: continue
                            if s_ == 1 and not g > upper[hk]: continue
                            if s_ == 2 and not g < lower[hk]: continue
                            if passes_test(s_, hk, g, dict(Mt), W, upper, lower, L):
                                total += mul(hwf, val, up)
                                if PH is not None:
                                    PH[(s_, hk)] = PH.get((s_, hk), 0) + mul(hwf, val, up)
            K[a][b] = total
    return K


# ---------------------------------------------------------------- companion widening (Lu 3.3)
def widening_setup(d, rows, scores, T, live, tuples, typ, heads, hid, H, upper, lower, L, log):
    """returns None (base family only) or the data for the two extensions"""
    if 'I1' not in d and 'I2' not in d:
        return None
    I = {1: set(int(h) for h in d.get('I1', [])), 2: set(int(h) for h in d.get('I2', []))}
    nh = len(heads)
    need(all(0 <= h < nh for s in I for h in I[s]), 'W head index out of range in I1/I2')
    need(all(lower[h] <= upper[h] + 1 for h in range(nh)), 'W widening needs l_h <= u_h + 1 for every head type')
    for s in (1, 2):
        for t in H[s]:
            need(sum(1 for h in t if h in I[s]) <= 1, 'W head triple %s of state %d meets I%d more than once' % (t, s, s))
    import math
    vals = [scores[x] for x in live]
    den = 1
    for v in vals:
        den = den * v.denominator // math.gcd(den, v.denominator)
    smin, smax = min(vals), max(vals)
    Bs = {1: {}, 2: {}}
    for s in (1, 2):
        for t in T[s]:
            for perm in set(itertools.permutations(t)):
                x, c = perm[0], perm[1]
                key = (src(rows[c]), tgt(rows[c]))
                k = int((scores[c] - smin) * den)
                m = Bs[s].setdefault(x, {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0})
                m[key] |= 1 << k
    HP = {1: {}, 2: {}}
    for s in (1, 2):
        for X in ORD[s]:
            for Y in ORD[s]:
                if all(tuples[X[i]][1] == tuples[Y[i]][0] for i in range(3)):
                    h = hid[(X[0], Y[0])]
                    HP[s].setdefault(h, set()).add((hid[(X[1], Y[1])], hid[(X[2], Y[2])], tuples[Y[1]][1], tuples[X[1]][0]))
    log('W widening: |I1| = %d, |I2| = %d; multiplicity and l <= u+1 hold; score scale %d, range [%s, %s]' % (len(I[1]), len(I[2]), den, smin, smax))
    return dict(I=I, Bs=Bs, HP=HP, den=den, smin=smin, smax=smax)

def passes_test(s, h, G, Mmask, W, upper, lower, L):
    """Lu's exclusion test: True if no companion head pair and first-companion score w can complete a
    compatible triple obeying the companions' one-sided bounds."""
    n = L - 2; den, smin, smax = W['den'], W['smin'], W['smax']
    Ds = (4 if s == 1 else 2) * n
    for (h1, h2, al, be) in W['HP'][s].get(h, ()):
        mask = Mmask[(al, be)]
        k = 0
        while mask:
            if mask & 1:
                w = Fr(k, den) + smin * n
                w2 = Ds - G - w
                if smin * n <= w2 <= smax * n:
                    if s == 1 and w <= upper[h1] and w2 <= upper[h2]:
                        return False
                    if s == 2 and w >= lower[h1] and w2 >= lower[h2]:
                        return False
            mask >>= 1; k += 1
    return True

def setmul(M, Bm):
    out = {}
    for a in (0, 1):
        for b in (0, 1):
            acc = 0
            for v in (0, 1):
                left, right = M[(a, v)], Bm[(v, b)]
                k = 0
                while right:
                    if right & 1:
                        acc |= left << k
                    right >>= 1; k += 1
            out[(a, b)] = acc
    return out

def rho_gt(M, lam_n, lam_d):
    """rho(M) > lam for nonnegative 2x2 integer M (fixed point) and lam = lam_n/lam_d in fixed point units"""
    a, b, c, d = M[0][0] * lam_d, M[0][1] * lam_d, M[1][0] * lam_d, M[1][1] * lam_d
    l = lam_n
    if l < max(a, d):
        return True
    return (l - a) * (l - d) < b * c

def rho_lt(M, lam_n, lam_d):
    a, b, c, d = M[0][0] * lam_d, M[0][1] * lam_d, M[1][0] * lam_d, M[1][1] * lam_d
    l = lam_n
    return l > max(a, d) and (l - a) * (l - d) > b * c

# ---------------------------------------------------------------- driver
def check(path, accepted, log):
    d = json.load(open(path))
    if 'gadgets' in d:
        need(len(d['gadgets']) == 1 and d.get('pattern', 'A') in d['gadgets'], 'only single-gadget chains supported')
        gd = d['gadgets'][d.get('pattern', 'A')]; lay = gd['layout']
        set_layout(W=lay['W'], src=lay['src'], tgt=lay['tgt'], slots=lay['slots'], scalars=lay['scalars'], out_bit=d['out_bit'], emb_bit=d['emb_bit'])
        L = int(d['n']); te = int(d['te'])
        rowspec = [[r, None] for r in gd['rows']] if 'scores' not in gd else [[r, e] for r, e in zip(gd['rows'], gd['scores'])]
        TRIVIAL = 'scores' not in gd
        log('layout: %d-bit steps, ports %d/%d, slots %s, scalars %s, out %d, emb %d, n = %d, te = %d' % (WBITS, SRC, TGT, SEVEN, SCAL, OUT, EMB, L, te))
    else:
        set_layout()
        L = int(d.get('L', 14)); te = int(d.get('te', 7))
        rowspec = d['rows']; TRIVIAL = False
    need(L >= 4 and 2 <= te <= L - 1, 'bad L/te')
    rows = [int(r) for r, e in rowspec]
    scores = [None if e is None else Fr(e) for r, e in rowspec]   # integers or exact rationals ("a/b")
    upper, lower = [Fr(v) for v in d['upper']], [Fr(v) for v in d['lower']]
    z = Fr(d['seed']['z']); target = Fr(d['target'])
    t = Fr(d.get('t', '1000001/1000000'))
    need(t > 1 and target > 1, 'P need t > 1, target > 1')
    if 'f' in d:
        need(Fr(d['f']) > 0, 'P f must be positive')
    if 'S' in d:
        Sv = eval(str(d['S']), {'__builtins__': {}}) if isinstance(d['S'], str) and set(str(d['S'])) <= set('0123456789*') else d['S']
        need(isinstance(Sv, int) and Sv > 0, 'P S must be a positive integer')
    if 'node_rates' in d:
        # the referee never uses these numbers (it prices with Lu Table 2 floors), but a certificate whose stated
        # rates disagree with Lu Table 2 at 1e-12 is inconsistent and is rejected
        for bkey, (e_, B_) in d['node_rates'].items():
            b = int(bkey)
            need(b in TABLE2, 'P node rate for unknown b = %d' % b)
            fe, fB = Fr(e_), Fr(B_)
            need(fe > 0 and fB > 0, 'P node rates must be positive')
            need((fe * 10 ** 12).__floor__() == TABLE2[b][0] and (fB * 10 ** 12).__floor__() == TABLE2[b][1],
                 'P stated node rates for b = %d disagree with Lu Table 2' % b)
        log('P stated node rates agree with Lu Table 2 floors (not used for pricing)')
    ok_seed = z <= LU_Z or z <= 2 or any(z <= a for a in accepted)   # z = 2: 9-point cap set gives 9^(1/3) > 2
    need(ok_seed, 'seed z = %s is not <= Lu\'s Theorem 1.1 or an accepted target' % z)
    log('seed z = %s (%s)' % (d['seed']['z'], 'Lu Thm 1.1' if z <= LU_Z else 'earlier accepted certificate'))
    if TRIVIAL:
        T, live = family_checks(rows, [None] * len(rows), lambda m: None, scores_check=False)
        scores = [Fr(2 - src(rows[x]) - tgt(rows[x])) if x in live else None for x in range(len(rows))]
        log('scores: trivial 2-i-j on live rows (none given)')
    T, live = family_checks(rows, scores, log)
    tuples, typ, heads, hid, H = head_checks(rows, scores, T, live, upper, lower, L, log)
    W = widening_setup(d, rows, scores, T, live, tuples, typ, heads, hid, H, upper, lower, L, log)
    X, Y = prices(z, d['seed'], log)
    D = DIMS * L - 8
    if 'D' in d: need(int(d['D']) == D, 'certificate D = %s but layout gives %d' % (d['D'], D))
    c = target
    t0 = time.time()
    K0 = kmatrix(rows, scores, live, typ, hid, upper, lower, L, te, X, Y, c, up=False, W=W)
    Km = kmatrix(rows, scores, live, typ, hid, upper, lower, L, te, X * t ** -718, Y * t ** 9, c, up=True, W=W)
    Kp = kmatrix(rows, scores, live, typ, hid, upper, lower, L, te, X * t ** 6, Y * t ** -137, c, up=True, W=W)
    log('K matrices computed (%.0fs); normalised entries K0 ~ %s' % (time.time() - t0, [[round(v / 2 ** PREC, 6) for v in r] for r in K0]))
    need(all(v > 0 for r in K0 for v in r), 'K0 not strictly positive')
    one = 1 << PREC
    lam_n, lam_d = one * target.denominator, target.numerator      # 1/target in fixed point
    need(rho_gt(K0, lam_n, lam_d), 'S rho(K0) does not exceed target^D (claim fails)')
    need(rho_lt(Km, lam_n, lam_d), 'S rho(K-) not below target^D')
    need(rho_lt(Kp, lam_n, lam_d), 'S rho(K+) not below target^D')
    import math
    def rho_f(M):
        a, b, cc, dd = (v / 2 ** PREC for v in (M[0][0], M[0][1], M[1][0], M[1][1]))
        return (a + dd) / 2 + math.sqrt(((a - dd) / 2) ** 2 + b * cc)
    r0 = rho_f(K0)
    log('S rho(K0)*target = %.12f > 1; rho(K-)*target = %.6f, rho(K+)*target = %.6f < 1' % (r0 * float(target), rho_f(Km) * float(target), rho_f(Kp) * float(target)))
    log('  implied Lambda >= %.13f (float estimate of target*(rho(K0)*target)^(1/D))' % (float(target) * (r0 * float(target)) ** (1 / D)))
    return target

def main(paths):
    accepted = []
    allok = True
    for p in paths:
        print('== %s' % p, flush=True)
        log = lambda s: print('  ' + s, flush=True)
        try:
            tg = check(p, accepted, log)
            accepted.append(tg)
            print('  ACCEPT: Lambda > %s' % tg, flush=True)
        except Fail as e:
            allok = False
            print('  REJECT: %s' % e, flush=True)
    print('ALL ACCEPTED' if allok else 'SOME REJECTED')
    return 0 if allok else 1

set_layout()

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
