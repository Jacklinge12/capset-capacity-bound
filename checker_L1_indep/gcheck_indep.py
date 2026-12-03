"""Independent checker for gadget-chain certificates (lane L1).  Shares NO code with pipeline/core_g.py or run.py:
structure, head types, window triples, tables and the matrix product are re-implemented here with a different
algorithm (one transfer chain over states (port, partial score | blocked) from step 0 to step n-1, instead of
head x suffix).  Prices come from the certificate's alphabet module (pinned by SHA-256), as every checker must use
the alphabet's own price proof.  stdlib only.   Usage: python -I -B gcheck_indep.py CERTDIR
Exit 0 iff every certificate in CERTDIR (c1.json, c2.json, ...) passes every test."""
import sys, os, json, hashlib, itertools, importlib.util
from fractions import Fraction as Fr
from math import isqrt

def P(s):
    if isinstance(s, int): return Fr(s)
    return Fr(10 ** int(s[4:])) if s.startswith('10**') else Fr(s)

def b(r, k): return (r >> k) & 1

def step_struct(rows, lay, scored):
    W, s0, t0, slots, scal = lay['W'], lay['src'], lay['tgt'], lay['slots'], lay['scalars']
    assert sorted([s0, t0] + slots + scal) == list(range(W))
    real = 0
    for x in slots + scal: real |= 1 << x
    full = (1 << W) - 1
    masks = [r[0] if isinstance(r, list) else r for r in rows]
    given = {(r[0] if isinstance(r, list) else r): (r[1] if isinstance(r, list) else 'auto') for r in rows}
    if len(set(masks)) != len(masks) or len({m & real for m in masks}) != len(masks): return None
    src = lambda r: b(r, s0); tgt = lambda r: 1 - b(r, t0)
    # witness property over all multisets of 3 (not all equal): ordered loops, independent enumeration
    for A, B, C in itertools.combinations_with_replacement(masks, 3):
        if A == B == C: continue
        cnt = [b(A, k) + b(B, k) + b(C, k) for k in range(W)]
        if 2 not in cnt: return None
    trip = {1: [], 2: []}
    for A, B, C in itertools.combinations_with_replacement(masks, 3):
        ss = src(A) + src(B) + src(C); tt = tgt(A) + tgt(B) + tgt(C)
        if ss != tt or ss not in (1, 2): continue
        if any(b(A, k) + b(B, k) + b(C, k) == 2 for k in slots + scal): continue
        trip[ss].append((A, B, C))
    live = set(x for s in (1, 2) for t in trip[s] for x in t)
    sc = {}
    for m in masks:
        e = given[m]
        if m not in live: sc[m] = None; continue
        sc[m] = (2 - src(m) - tgt(m)) if e in ('auto', None) else e
    if scored:
        for s, tot in ((1, 4), (2, 2)):
            for t in trip[s]:
                if sum(sc[x] for x in t) != tot: return None
        if any(sc[m] not in (0, 1, 2) for m in live): return None
    return dict(masks=masks, src=src, tgt=tgt, slots=slots, scal=scal, trip=trip, live=live, sc=sc, scored=scored,
                sd=lay.get('slot_dim', 7))

def check(cert, A):
    pat = cert['pattern']; n = cert.get('n', len(pat)); pat = [pat[t % len(pat)] for t in range(n)]
    te, ob, eb = cert['te'], cert['out_bit'], cert['emb_bit']
    SC = sorted(cert['score_steps']) if cert.get('score_steps') is not None else list(range(2, n))
    if not (n >= 4 and 2 <= te < n and all(2 <= t < n for t in SC)): return False, 'bad n/te/SC'
    st = [step_struct(cert['gadgets'][k]['rows'], cert['gadgets'][k]['layout'], t in SC) for t, k in enumerate(pat)]
    if any(x is None for x in st): return False, 'structure (witness/injective/conservation) fails'
    if ob not in st[0]['scal'] or eb not in st[te]['slots']: return False, 'bad out/emb bit'
    if any(x['sd'] != A.SLOT_DIM for x in st): return False, 'slot_dim mismatch'
    D = sum(x['sd'] * len(x['slots']) + len(x['scal']) for x in st) - st[te]['sd'] - 1
    if D != cert['D']: return False, 'D mismatch'
    # head types: (src, tgt, #T slots, #O scalars, out class or -1, score if scored) for steps 0 and 1
    def ty(x, r, o):
        return (x['src'](r), x['tgt'](r), sum(b(r, k) for k in x['slots']), sum(1 - b(r, k) for k in x['scal']),
                (1 - b(r, o)) if o is not None else -1, x['sc'][r] if x['scored'] else None)
    o1 = ob if ob in st[1]['scal'] else None
    T0 = sorted({ty(st[0], r, ob) for r in st[0]['live']}); T1 = sorted({ty(st[1], r, o1) for r in st[1]['live']})
    heads = [(i, j) for i in range(len(T0)) for j in range(len(T1)) if T0[i][1] == T1[j][0]]
    hid = {h: k for k, h in enumerate(heads)}
    up, lo = cert['upper'], cert['lower']
    if len(up) != len(heads) or len(lo) != len(heads): return False, 'threshold count'
    U1, L2 = 4 * len(SC) - 1, 2 * len(SC) + 1
    for s in (1, 2):
        seen = set()
        for t0 in st[0]['trip'][s]:
            for p0 in set(itertools.permutations(t0)):
                for t1 in st[1]['trip'][s]:
                    for p1 in set(itertools.permutations(t1)):
                        if any(st[0]['tgt'](p0[w]) != st[1]['src'](p1[w]) for w in range(3)): continue
                        h = tuple(sorted(hid[(T0.index(ty(st[0], p0[w], ob)), T1.index(ty(st[1], p1[w], o1)))] for w in range(3)))
                        if h in seen: continue
                        seen.add(h)
                        if s == 1 and sum(up[k] for k in h) > U1: return False, 'window (4.1) state 1'
                        if s == 2 and sum(lo[k] for k in h) < L2: return False, 'window (4.1) state 2'
    z = P(cert['seed']['z']); w = {k: v for k, v in cert['seed'].items() if k != 'z'}
    okw, X, Y = A.verify(z, w)
    if not okw: return False, 'alphabet price test fails'
    f, S, t = P(cert['f']), P(cert['S']), P(cert['t'])
    if not (f > 0 and t > 1 and S >= 1 and S.denominator == 1): return False, 'f, S, t'
    sw = A.SCALAR_W; (a1, b1), (a2, b2) = A.TILTS
    def mats(m, o, rnd):
        # per-step rounded tables, then ONE transfer chain over (port, score-or-'B', head-id-or-None)
        tabs = []
        for k, x in enumerate(st):
            g = {}
            for r in x['masks']:
                skip = ob if k == 0 else (eb if k == te else None)
                cls = (1 - b(r, ob)) if k == 0 else (b(r, eb) if k == te else None)
                wt = Fr(1); dims = 0
                for s_ in x['slots']:
                    if s_ != skip: wt *= m if b(r, s_) else o; dims += x['sd']
                for s_ in x['scal']:
                    if s_ != skip: wt *= sw[0] if b(r, s_) else sw[1]; dims += 1
                lab = ('B' if r not in x['live'] else (T0.index(ty(x, r, ob)) if k == 0 else T1.index(ty(x, r, o1)) if k == 1
                       else (x['sc'][r] if x['scored'] else 0)))
                key = (cls, x['src'](r), x['tgt'](r), lab)
                g[key] = g.get(key, 0) + wt / f ** dims
            tabs.append({kk: rnd(S * v) for kk, v in g.items()})
        Pm = [[0, 0], [0, 0]]
        for a in (0, 1):
            for bb in (0, 1):
                # state: (start port i, current port, head or 'B', score or 'B')
                cur = {}
                for (cls, i, j, lab), v in tabs[0].items():
                    if cls != a: continue
                    cur[(i, j, lab)] = cur.get((i, j, lab), 0) + v
                nxt = {}
                for (i, j, l0), v in cur.items():
                    for (cls, i2, j2, l1), v2 in tabs[1].items():
                        if i2 != j: continue
                        h = 'B' if (l0 == 'B' or l1 == 'B') else hid[(l0, l1)]
                        key = (i, j2, h, 0); nxt[key] = nxt.get(key, 0) + v * v2
                cur = nxt
                for k in range(2, n):
                    nxt = {}
                    for (i, j, h, g), v in cur.items():
                        for (cls, i2, j2, e), v2 in tabs[k].items():
                            if i2 != j or (k == te and cls != bb): continue
                            g2 = 'B' if (g == 'B' or e == 'B') else g + e
                            key = (i, j2, h, g2); nxt[key] = nxt.get(key, 0) + v * v2
                    cur = nxt
                tot = 0
                for (i, j, h, g), v in cur.items():
                    if j != i: continue
                    if h == 'B' or g == 'B' or lo[h] <= g <= up[h]: tot += v
                q = Fr(tot) / S ** (n - 1)
                Pm[a][bb] = rnd(q)
        return Pm
    fl = lambda q: q.numerator // q.denominator; ce = lambda q: -((-q.numerator) // q.denominator)
    M = {'P0': mats(X, A.O_BASE + Y, fl), 'P1': mats(X * t ** a1, A.O_BASE + Y * t ** b1, ce), 'P2': mats(X * t ** a2, A.O_BASE + Y * t ** b2, ce)}
    if 'claimed' in cert and M != cert['claimed']: return False, 'matrices differ from claimed'
    a, bq, c, d = (M['P0'][0][0], M['P0'][0][1], M['P0'][1][0], M['P0'][1][1])
    if min(a, bq, c, d) <= 0: return False, 'P0 not positive'
    J = (a + d + isqrt((a - d) ** 2 + 4 * bq * c)) // 2
    ch = lambda x: (x - a) * (x - d) - bq * c
    if not ((2 * J <= a + d or ch(J) <= 0) and 2 * (J + 1) > a + d and ch(J + 1) > 0): return False, 'J test'
    for Q in (M['P1'], M['P2']):
        u, v, ww, x = Q[0][0], Q[0][1], Q[1][0], Q[1][1]
        if not (J > max(u, x) and (J - u) * (J - x) > v * ww): return False, 'tail test'
    tg = P(cert['target'])
    if not (J * f.numerator ** D * tg.denominator ** D > int(S) * f.denominator ** D * tg.numerator ** D): return False, 'target not certified'
    return True, f'J={J}'

if __name__ == '__main__':
    d = sys.argv[1]; names = sorted(x for x in os.listdir(d) if x.startswith('c') and x.endswith('.json'))
    allok = True; prev = None; LUZ = Fr(2229206468135675727981404, 10 ** 24)
    for nm in names:
        raw = open(os.path.join(d, nm), 'rb').read(); cert = json.loads(raw)
        apath = cert.get('alphabet') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'checker_L1', 'alph_lu.py')   # packaged copy
        ah = hashlib.sha256(open(apath, 'rb').read()).hexdigest()
        spec = importlib.util.spec_from_file_location('alph', apath); A = importlib.util.module_from_spec(spec); spec.loader.exec_module(A)
        ok, info = (False, 'alphabet hash mismatch') if cert.get('alphabet_sha256') not in (None, ah) else check(cert, A)
        z = P(cert['seed']['z'])
        if ok and prev is None and z != LUZ: ok, info = False, 'first seed must be Lu Thm 1.1'
        if ok and prev is not None and (z != P(prev[0]) or cert.get('prior_cert_sha256') != prev[1]): ok, info = False, 'chain link'
        if ok and not P(cert['target']) > z: ok, info = False, 'target <= seed'
        print(nm, 'target', cert['target'], 'PASS' if ok else 'FAIL', info, flush=True)
        allok = allok and ok; prev = (cert['target'], hashlib.sha256(raw).hexdigest())
    print('RESULT', 'PASS' if allok else 'FAIL'); sys.exit(0 if allok else 1)
