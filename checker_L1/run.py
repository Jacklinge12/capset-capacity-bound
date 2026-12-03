"""Lane L1 pipeline driver.  stdlib only.  Credit: construction ZeHua Lu (arXiv:2611.30110); certificate format,
general L and the 372-row family A. LaVerdi (github.com/alexanderlvdi/capset-lower-bound-, aa3817c).

Commands (run from any folder; paths are explicit):
  python -I -B run.py fam      FAMILY.json                          structure summary (cached by SHA-256 of rows+scores)
  python -I -B run.py eval     CERT_OR_SPEC.json [--L L --te te]    fast float Lambda for the given windows
  python -I -B run.py opt      SPEC.json OUT.json [--L L --te te --iters N --seed K]   window search (keeps (4.1))
  python -I -B run.py chain    SPEC.json OUTDIR [--rounds 3]        exact certificate chain from Lu's seed z
  python -I -B run.py check    OUTDIR                               three checks of a chain (see check())
A SPEC is any JSON with rows, upper, lower (and optionally L, te); certificates are SPECs.
"""
import sys, os, json, time, hashlib, random, shutil, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core, seed
from fractions import Fraction as Fr
from core import parse_fr

HERE = os.path.dirname(os.path.abspath(__file__))
REF = os.path.join(HERE, '..', 'ref', 'laverdi', 'verify')
CACHE = os.path.join(HERE, 'cache'); os.makedirs(CACHE, exist_ok=True)   # scratch cache (safe to delete)
LU_Z = Fr(2229206468135675727981404, 10 ** 24)
F, S, T = Fr(5573, 2500), Fr(10 ** 28), Fr(1000001, 1000000)
NODE_RATES = json.load(open(os.path.join(HERE, 'node_rates.json')))['node_rates']   # packaged: Lu's exact rates (supplement)
NR = {int(b): (parse_fr(v[0]), parse_fr(v[1])) for b, v in NODE_RATES.items()}
PY = sys.executable


def family(rows):
    """core.Family with a disk cache of the slow structure part."""
    key = hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()[:20]
    path = os.path.join(CACHE, key + '.json')
    if os.path.exists(path):
        d = json.load(open(path))
        fam = core.Family.__new__(core.Family)
        fam.rows = [r for r, e in rows]; fam.score = {r: e for r, e in rows}; fam.N = len(rows)
        fam.problems = d['problems']; fam.types = [tuple(t) for t in d['types']]
        fam.xt = {int(r): v for r, v in d['xt'].items()}; fam.heads = [tuple(h) for h in d['heads']]
        fam.H = {hb: i for i, hb in enumerate(fam.heads)}; fam.htrip = {int(s): [tuple(t) for t in v] for s, v in d['htrip'].items()}
        fam.live = set(r for r, e in rows if e is not None)
        return fam
    fam = core.Family(rows)
    json.dump({'problems': fam.problems, 'types': fam.types, 'xt': fam.xt, 'heads': fam.heads,
               'htrip': fam.htrip}, open(path, 'w'))
    return fam


def LT(spec, args):
    L = int(args.get('--L', spec.get('L', 14))); te = int(args.get('--te', spec.get('te', L // 2)))
    return L, te


def prices_at(z):
    w = seed.witnesses(z, NR); X, Y = seed.prices(z, w, NR); return w, X, Y


def fast_eval(spec, L, te, z=LU_Z):
    fam = family(spec['rows']); w, X, Y = prices_at(z)
    return fam, core.FastEval(fam, L, te, X, Y, F)


def rescale_windows(upper, lower, L_from, L_to):
    """Map windows from walk length L_from to L_to by scaling the suffix-score range (L-2 steps)."""
    r = (L_to - 2) / (L_from - 2)
    return [round(u * r) for u in upper], [round(l * r) for l in lower]


def repair(fam, upper, lower, L):
    """Make windows satisfy (4.1) by greedily lowering u / raising l on the worst triples."""
    U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1
    upper, lower = list(upper), list(lower)
    for _ in range(100000):
        bad = [t for t in fam.htrip[1] if sum(upper[h] for h in t) > U1]
        if not bad: break
        t = max(bad, key=lambda t: sum(upper[h] for h in t)); h = max(t, key=lambda h: upper[h]); upper[h] -= 1
    for _ in range(100000):
        bad = [t for t in fam.htrip[2] if sum(lower[h] for h in t) < L2]
        if not bad: break
        t = min(bad, key=lambda t: sum(lower[h] for h in t)); h = min(t, key=lambda h: lower[h]); lower[h] += 1
    return upper, lower


def optimize(fam, fe, upper, lower, L, iters=20000, rng=None, log=None, temp0=2e-7):
    """Simulated annealing over single +-1 moves of u_h / l_h, keeping (4.1) feasible exactly."""
    rng = rng or random.Random(1)
    U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1; G = 2 * (L - 2)
    upper, lower = list(upper), list(lower)
    inc = {1: [[] for _ in fam.heads], 2: [[] for _ in fam.heads]}
    for s in (1, 2):
        for i, t in enumerate(fam.htrip[s]):
            for h in set(t): inc[s][h].append(i)
    sum1 = [sum(upper[h] for h in t) for t in fam.htrip[1]]
    sum2 = [sum(lower[h] for h in t) for t in fam.htrip[2]]
    assert max(sum1) <= U1 and min(sum2) >= L2, 'start windows violate (4.1)'
    cur = fe.lam(upper, lower); best = (cur, list(upper), list(lower))
    nh = len(fam.heads)
    for it in range(iters):
        temp = temp0 * (1 - it / iters)
        h = rng.randrange(nh); kind = rng.random() < 0.5; d = rng.choice((-1, 1))
        mult = lambda t, h: t.count(h)
        if kind:   # upper
            nv = upper[h] + d
            if nv < -1 or nv > G: continue
            if d > 0 and any(sum1[i] + mult(fam.htrip[1][i], h) > U1 for i in inc[1][h]): continue
            upper[h] = nv; new = fe.lam(upper, lower)
            if new >= cur or (temp > 0 and rng.random() < 2.718281828 ** ((new - cur) / temp)):
                cur = new
                for i in inc[1][h]: sum1[i] += d * mult(fam.htrip[1][i], h)
            else: upper[h] -= d
        else:      # lower
            nv = lower[h] + d
            if nv < 0 or nv > G + 1: continue
            if d < 0 and any(sum2[i] - mult(fam.htrip[2][i], h) < L2 for i in inc[2][h]): continue
            lower[h] = nv; new = fe.lam(upper, lower)
            if new >= cur or (temp > 0 and rng.random() < 2.718281828 ** ((new - cur) / temp)):
                cur = new
                for i in inc[2][h]: sum2[i] += d * mult(fam.htrip[2][i], h)
            else: lower[h] -= d
        if cur > best[0]:
            assert max(sum1) <= U1 and min(sum2) >= L2
            best = (cur, list(upper), list(lower))
        if log and it % 5000 == 0: log(f'iter {it} cur {cur:.12f} best {best[0]:.12f}')
    return best


def make_chain(spec, L, te, outdir, rounds=3, grid=10 ** 10, log=print):
    fam = family(spec['rows'])
    assert not fam.problems, fam.problems
    ok, w1, w2 = fam.window_ok(spec['upper'], spec['lower'], L)
    assert ok, ('windows violate (4.1)', w1, w2)
    os.makedirs(outdir, exist_ok=True)
    z = LU_Z; prev = None; names = []
    for k in range(1, rounds + 1):
        w, X, Y = prices_at(z)
        M = core.exact_matrices(fam, L, te, spec['upper'], spec['lower'], X, Y, F, S, T)
        okc, J, best = core.certify(M['P0'], M['P1'], M['P2'], F, S, L, grid)
        if not okc or best <= z: log(f'round {k}: no progress (ok={okc}, best={best})'); break
        name = f'c{k}.json'
        cert = {'note': 'Lane L1 pipeline (Lu arXiv:2611.30110 construction; LaVerdi certificate format), W0 only',
                'rows': spec['rows'], 'upper': spec['upper'], 'lower': spec['lower'], 'node_rates': NODE_RATES,
                'seed': {'z': str(z) if k > 1 else '2.229206468135675727981404', **{c: str(w[c]) for c in 'svpq'}},
                'f': '5573/2500', 'S': '10**28', 't': '1000001/1000000', 'target': _dec(best, grid), 'L': L, 'te': te,
                'claimed': M}
        if prev:
            cert['prior_cert'] = prev
            cert['prior_cert_sha256'] = hashlib.sha256(open(os.path.join(outdir, prev), 'rb').read()).hexdigest()
        with open(os.path.join(outdir, name), 'w', newline='\n') as fh: json.dump(cert, fh)
        log(f'round {k}: z={float(z):.12f} J={J} certified target {cert["target"]}')
        names.append(name); prev = name; z = best
    return names


def _dec(q, grid):
    n = q.numerator * (grid // q.denominator); digits = len(str(grid)) - 1
    return f'{n // grid}.{n % grid:0{digits}d}'


def check(outdir, log=print):
    """Three checks of a chain in OUTDIR (c1.json, c2.json, ...):
       (A) own exact recomputation (core), (B) LaVerdi's check_cert.py / check_cert2.py (exact, recomputes node rates),
       (C) the second referee checker independent_check2.py from LaVerdi's package (separate implementation).
       (B) and (C) run on copies in OUTDIR/_check with the checkers copied beside them (they resolve prior_cert there)."""
    names = sorted(n for n in os.listdir(outdir) if n.startswith('c') and n.endswith('.json'))
    work = os.path.join(outdir, '_check'); os.makedirs(work, exist_ok=True)
    for fn in ('check_cert.py', 'check_cert2.py', 'independent_check2.py', 'rates.py'):
        shutil.copy(os.path.join(REF, fn), work)
    if not os.path.exists(os.path.join(work, 'appendix_c_data')):
        shutil.copytree(os.path.join(REF, 'appendix_c_data'), os.path.join(work, 'appendix_c_data'))
    allok = True
    for i, n in enumerate(names):
        shutil.copy(os.path.join(outdir, n), work)
        c = json.load(open(os.path.join(outdir, n))); L = c['L']; te = c['te']
        fam = family(c['rows']); z = parse_fr(c['seed']['z']); w = {k: parse_fr(c['seed'][k]) for k in 'svpq'}
        a_ok = (not fam.problems) and fam.window_ok(c['upper'], c['lower'], L)[0]
        X, Y = seed.prices(z, w, NR)
        bz = z / 3
        a_ok = a_ok and seed.below(NR, bz, 252, Fr(251, 22), w['s'] ** 251) and seed.below(NR, bz, 641, 640 / (12 + 44 * w['s']), w['v'] ** 640)
        M = core.exact_matrices(fam, L, te, c['upper'], c['lower'], X, Y, F, S, T)
        okc, J, best = core.certify(M['P0'], M['P1'], M['P2'], F, S, L)
        a_ok = a_ok and okc and best >= parse_fr(c['target'])
        res = {'A_own': a_ok}
        for tag, script in (('B_laverdi', 'check_cert.py' if i == 0 else 'check_cert2.py'), ('C_referee2', 'independent_check2.py')):
            p = subprocess.run([PY, '-I', '-B', script, n], cwd=work, capture_output=True, text=True)
            open(os.path.join(work, f'{n}.{tag}.out'), 'w').write(p.stdout + p.stderr)
            res[tag] = p.returncode == 0 and 'FAIL' not in p.stdout
        log(f'{n}: target {c["target"]} J={J} ' + ' '.join(f'{k}={"PASS" if v else "FAIL"}' for k, v in res.items()))
        allok = allok and all(res.values())
    log('CHAIN ' + ('PASS' if allok else 'FAIL'))
    return allok


def main():
    cmd, *rest = sys.argv[1:]
    pos = [a for a in rest if not a.startswith('--')]
    args = dict(zip(rest[::1], rest[1::1]))
    args = {rest[i]: rest[i + 1] for i in range(len(rest) - 1) if rest[i].startswith('--')}
    pos = [a for i, a in enumerate(rest) if not a.startswith('--') and not (i > 0 and rest[i - 1].startswith('--'))]
    if cmd == 'fam':
        spec = json.load(open(pos[0])); t0 = time.time(); fam = family(spec['rows'])
        print('rows', fam.N, 'problems', fam.problems, 'types', len(fam.types), 'heads', len(fam.heads),
              'head-type triples', {s: len(v) for s, v in fam.htrip.items()}, f'{time.time()-t0:.1f}s')
    elif cmd == 'eval' and is_sd(json.load(open(pos[0]))):
        import core_sd
        spec = json.load(open(pos[0])); L, te = LT(spec, args); sf = sd_build(spec, L, te); w, X, Y = prices_at(LU_Z)
        fe = core_sd.FastEval(sf, X, Y, F)
        print('step-dependent: problems', sf.problems, 'SC', sf.SC, 'heads', len(sf.heads), 'window_ok', sf.window_ok(spec['upper'], spec['lower']),
              'lambda(float, Lu seed)', repr(fe.lam(spec['upper'], spec['lower'])) if len(spec['upper']) == len(sf.heads) else 'n/a (windows do not match heads)')
    elif cmd == 'eval':
        spec = json.load(open(pos[0])); L, te = LT(spec, args)
        fam, fe = fast_eval(spec, L, te)
        print('window_ok', fam.window_ok(spec['upper'], spec['lower'], L), 'lambda(float, Lu seed)', repr(fe.lam(spec['upper'], spec['lower'])))
    elif cmd == 'opt':
        spec = json.load(open(pos[0])); L, te = LT(spec, args)
        fam, fe = fast_eval(spec, L, te)
        Lsrc = spec.get('L', 14); up, lo = spec['upper'], spec['lower']
        if Lsrc != L: up, lo = rescale_windows(up, lo, Lsrc, L)
        up, lo = repair(fam, up, lo, L)
        print('start', fe.lam(up, lo), flush=True)
        rng = random.Random(int(args.get('--seed', 1)))
        best = optimize(fam, fe, up, lo, L, iters=int(args.get('--iters', 20000)), rng=rng, log=lambda s: print(s, flush=True))
        for rep in range(int(args.get('--xrounds', 1))):
            xb = optimize_exchange(fam, fe, best[1], best[2], L, iters=int(args.get('--xiters', 3000)), rng=rng, log=lambda s: print(s, flush=True))
            if xb[0] > best[0]: best = xb
            best = max(best, optimize(fam, fe, best[1], best[2], L, iters=int(args.get('--iters', 20000)) // 2, rng=rng, temp0=5e-8), key=lambda b: b[0])
        if int(args.get('--cpsat', 0)):
            tr = args.get('--trust'); tr = int(tr) if tr else None
            cb = cpsat_windows(fam, fe, best[1], best[2], L, rounds=int(args['--cpsat']), time_limit=float(args.get('--tl', 60)), log=lambda s: print(s, flush=True), trust=tr)
            if cb[0] > best[0]: best = cb
        if int(args.get('--lag', 0)):
            lb = lagrange(fam, fe, best[1], best[2], L, iters=int(args['--lag']), log=lambda s: print(s, flush=True))
            print('lagrange best', lb[0], flush=True)
            if lb[0] > best[0]: best = lb
            best = max(best, optimize(fam, fe, best[1], best[2], L, iters=int(args.get('--iters', 20000)), rng=rng, temp0=5e-8), key=lambda b: b[0])
        if int(args.get('--pairs', 0)):
            best = max(best, pair_sweep(fam, fe, best[1], best[2], L, rounds=int(args['--pairs']), log=lambda s: print(s, flush=True)), key=lambda b: b[0])
        out = dict(spec); out.update({'upper': best[1], 'lower': best[2], 'L': L, 'te': te, 'note': f'windows optimised by L1 pipeline, float lambda {best[0]:.13f}'})
        for k in ('claimed', 'target', 'seed', 'prior_cert', 'prior_cert_sha256'): out.pop(k, None)
        json.dump(out, open(pos[1], 'w')); print('best', repr(best[0]), 'window_ok', fam.window_ok(best[1], best[2], L))
    elif cmd == 'chain' and is_sd(json.load(open(pos[0]))):
        spec = json.load(open(pos[0])); L, te = LT(spec, args)
        sd_chain(spec, L, te, pos[1], rounds=int(args.get('--rounds', 3)))
    elif cmd == 'sdopt':
        import core_sd
        spec = json.load(open(pos[0])); L, te = LT(spec, args); sf = sd_build(spec, L, te); ad = SDAdapter(sf)
        w, X, Y = prices_at(LU_Z); fe = core_sd.FastEval(sf, X, Y, F); Le = ad.Leff
        up, lo = spec.get('upper'), spec.get('lower')
        if not up or len(up) != len(sf.heads):          # no usable windows: start from wide-open-then-repaired
            up, lo = [2 * (Le - 2)] * len(sf.heads), [0] * len(sf.heads)
        up, lo = repair(ad, up, lo, Le); print('start', fe.lam(up, lo), flush=True)
        best = (fe.lam(up, lo), up, lo)
        cb = cpsat_windows(ad, fe, up, lo, Le, rounds=int(args.get('--cpsat', 5)), time_limit=float(args.get('--tl', 60)), log=lambda s: print(s, flush=True))
        if cb[0] > best[0]: best = cb
        out = dict(spec); out.update({'upper': best[1], 'lower': best[2], 'L': L, 'te': te, 'note': f'step-dependent windows (CP-SAT), float lambda {best[0]:.13f}'})
        for k in ('claimed', 'target', 'seed', 'prior_cert', 'prior_cert_sha256'): out.pop(k, None)
        json.dump(out, open(pos[1], 'w')); print('best', repr(best[0]), 'window_ok', sf.window_ok(best[1], best[2]))
    elif cmd == 'sdceil':
        spec = json.load(open(pos[0])); L, te = LT(spec, args); c, sf = sd_ceiling(spec, L, te)
        print('windows-off ceiling (float, Lu seed; NOT a bound):', repr(c), 'problems', sf.problems)
    elif cmd == 'altspec':      # altspec OUT L te FAM1.json FAM2.json [...]   (each FAM json: list of rows or {rows: ...})
        fams = []
        for fn in pos[3:]:
            d = json.load(open(fn)); fams.append(d['rows'] if isinstance(d, dict) else d)
        sp = alt_spec(fams, int(pos[1]), int(pos[2])); json.dump(sp, open(pos[0], 'w')); print('wrote', pos[0], 'pattern', sp['pattern'])
    elif cmd in ('gceil', 'gopt'):
        import core_g
        spec = json.load(open(pos[0])); ch, pat = g_build(spec); ad = GAdapter(ch)
        A, apath, ahash = load_alphabet(spec); okw, X, Y = A.verify(LU_Z, A.witness(LU_Z))
        print('alphabet', A.NAME, 'prices at Lu seed ok', okw, 'X', float(X), 'Y', float(Y), flush=True)
        fe = core_g.FastEval(ch, X, Y, F, A.O_BASE, A.SCALAR_W); Le = ad.Leff; nh = len(ch.heads)
        print('n', ch.n, 'D', ch.D, 'heads', nh, 'problems', ch.problems, flush=True)
        print('windows-off ceiling (float, Lu seed; NOT a bound):', repr(fe.lam([2 * (Le - 2)] * nh, [0] * nh)), flush=True)
        if cmd == 'gopt':
            up, lo = spec.get('upper'), spec.get('lower')
            if not up or len(up) != nh: up, lo = [2 * (Le - 2)] * nh, [0] * nh
            up, lo = repair(ad, up, lo, Le); print('start', fe.lam(up, lo), flush=True)
            best = (fe.lam(up, lo), up, lo)
            cb = cpsat_windows(ad, fe, up, lo, Le, rounds=int(args.get('--cpsat', 5)), time_limit=float(args.get('--tl', 60)), log=lambda s: print(s, flush=True))
            if cb[0] > best[0]: best = cb
            out = dict(spec); out.update({'upper': best[1], 'lower': best[2], 'note': f'gadget-chain windows (CP-SAT), float lambda {best[0]:.13f}'})
            json.dump(out, open(pos[1], 'w')); print('best', repr(best[0]), 'window_ok', ch.window_ok(best[1], best[2]))
    elif cmd == 'gchain':
        g_chain(json.load(open(pos[0])), pos[1], rounds=int(args.get('--rounds', 3)))
    elif cmd == 'gcheck':
        sys.exit(0 if g_check(pos[0]) else 1)
    elif cmd == 'mdopt':
        import core_md
        spec = json.load(open(pos[0])); L, te = LT(spec, args); fam, md = md_build(spec, L, te)
        w, X, Y = prices_at(LU_Z); fe = core_md.FastEval(md, X, Y, F); Le = len(md.score_steps) + 2
        up, lo = repair(fam, spec['upper'], spec['lower'], Le); print('start', fe.lam(up, lo), 'R_te', len(md.rte), 'D', md.D, flush=True)
        best = (fe.lam(up, lo), up, lo)
        cb = cpsat_windows(fam, fe, up, lo, Le, rounds=int(args.get('--cpsat', 5)), time_limit=float(args.get('--tl', 60)), log=lambda s: print(s, flush=True))
        if cb[0] > best[0]: best = cb
        out = dict(spec); out.update({'upper': best[1], 'lower': best[2], 'L': L, 'te': te, 'note': f'k=2 MD windows (CP-SAT), float lambda {best[0]:.13f}'})
        json.dump(out, open(pos[1], 'w')); print('best', repr(best[0]))
    elif cmd == 'mdchain':
        spec = json.load(open(pos[0])); L, te = LT(spec, args); md_chain(spec, L, te, pos[1], rounds=int(args.get('--rounds', 3)))
    elif cmd == 'mdcheck':
        sys.exit(0 if md_check(pos[0]) else 1)
    elif cmd == 'chain':
        spec = json.load(open(pos[0])); L, te = LT(spec, args)
        make_chain(spec, L, te, pos[1], rounds=int(args.get('--rounds', 3)))
    elif cmd == 'check':
        sys.exit(0 if check(pos[0]) else 1)
    else:
        print(__doc__)



def optimize_exchange(fam, fe, upper, lower, L, iters=3000, rng=None, log=None):
    """Exchange (ejection-chain) moves: widen one window by 1 (u_h+1 or l_h-1), then repair every (4.1) triple it
    breaks by tightening the partner head whose tightening costs least (float lambda); keep the move iff lambda rises."""
    rng = rng or random.Random(1)
    U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1; G = 2 * (L - 2)
    upper, lower = list(upper), list(lower)
    trip = fam.htrip; inc = {s: [[] for _ in fam.heads] for s in (1, 2)}
    for s in (1, 2):
        for i, t in enumerate(trip[s]):
            for h in set(t): inc[s][h].append(i)
    cur = fe.lam(upper, lower); nh = len(fam.heads)
    for it in range(iters):
        h = rng.randrange(nh); up = rng.random() < 0.5
        U, Lo = list(upper), list(lower)
        if up:
            if U[h] >= G: continue
            U[h] += 1
        else:
            if Lo[h] <= 0: continue
            Lo[h] -= 1
        frozen = {h}; okmove = True
        for _ in range(50):
            if up:
                bad = [i for i in inc[1][h] if sum(U[x] for x in trip[1][i]) > U1]
                bad += [i for x in frozen for i in inc[1][x] if sum(U[y] for y in trip[1][i]) > U1]
            else:
                bad = [i for x in frozen for i in inc[2][x] if sum(Lo[y] for y in trip[2][i]) < L2]
            if not bad: break
            i = bad[0]; t = trip[1 if up else 2][i]
            cands = [x for x in set(t) if x not in frozen or len(set(t)) == 1]
            if not cands: okmove = False; break
            bestx, bestv = None, -1e9
            for x in cands:
                if up: U[x] -= 1
                else: Lo[x] += 1
                v = fe.lam(U, Lo)
                if up: U[x] += 1
                else: Lo[x] -= 1
                if v > bestv: bestx, bestv = x, v
            if up: U[bestx] -= 1
            else: Lo[bestx] += 1
            frozen.add(bestx)
        else: okmove = False
        if not okmove: continue
        ok, _, _ = fam.window_ok(U, Lo, L)
        if not ok: continue
        new = fe.lam(U, Lo)
        if new > cur: cur, upper, lower = new, U, Lo
        if log and it % 500 == 0: log(f'xiter {it} cur {cur:.13f}')
    return cur, upper, lower

def pair_sweep(fam, fe, upper, lower, L, rounds=20, top=4000, log=None):
    """Best-improvement sweeps over pair moves (one window widened by 1, another tightened by 1, any of
    u/l), candidates ranked by the sum of single-move float gains, each verified exactly for (4.1) and lambda."""
    G = 2 * (L - 2); upper, lower = list(upper), list(lower); cur = fe.lam(upper, lower); nh = len(fam.heads)
    def moves():
        for h in range(nh):
            yield ('u', h, +1); yield ('u', h, -1); yield ('l', h, +1); yield ('l', h, -1)
    def apply(U, Lo, m):
        k, h, d = m
        if k == 'u':
            if not -1 <= U[h] + d <= G: return False
            U[h] += d
        else:
            if not 0 <= Lo[h] + d <= G + 1: return False
            Lo[h] += d
        return True
    for rnd in range(rounds):
        gains = {}
        for m in moves():
            U, Lo = list(upper), list(lower)
            if apply(U, Lo, m): gains[m] = fe.lam(U, Lo) - cur
        widen = [m for m in gains if (m[0] == 'u' and m[2] > 0) or (m[0] == 'l' and m[2] < 0)]
        tight = [m for m in gains if m not in widen]
        cands = sorted(((gains[a] + gains[b], a, b) for a in widen for b in tight if a[1] != b[1] or a[0] != b[0]), reverse=True)
        improved = False
        for est, a, b in cands[:top]:
            if est <= 0: break
            U, Lo = list(upper), list(lower)
            if not (apply(U, Lo, a) and apply(U, Lo, b)): continue
            if not fam.window_ok(U, Lo, L)[0]: continue
            new = fe.lam(U, Lo)
            if new > cur:
                upper, lower, cur = U, Lo, new; improved = True
                if log: log(f'pair round {rnd}: {a} {b} -> {cur:.13f}')
                break
        if not improved:
            if log: log(f'pair round {rnd}: no improving pair')
            break
    return cur, upper, lower


def lagrange(fam, fe, upper, lower, L, iters=400, log=None):
    """Lagrangian relaxation of the linearised window problem.  Linearise lambda at the current windows with the
    Perron vectors of K0: value of head h with window [l,u] = sum_{l<=g<=u} w_h[g], w_h[g] = sum_ab pi_a phi_b W_ab[h][g].
    Upper and lower parts are separable; dualise the (4.1) triple constraints, solve each head independently, update the
    multipliers by subgradient steps, and keep the best feasible point (after greedy repair) by the exact float lambda."""
    G = 2 * (L - 2); U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1; nh = len(fam.heads)
    (a, b), (c, d) = fe.K(upper, lower)
    rho = (a + d) / 2 + (((a - d) / 2) ** 2 + b * c) ** 0.5
    pi = [c, rho - a]; phi = [b, rho - a]          # left / right Perron vectors (unnormalised)
    if abs(pi[0]) + abs(pi[1]) == 0: pi = phi = [1.0, 1.0]
    w = [[sum(pi[x] * phi[y] * fe.W[x][y][h][g] for x in (0, 1) for y in (0, 1)) for g in range(G + 1)] for h in range(nh)]
    cum = [list(__import__('itertools').accumulate([0.0] + row)) for row in w]   # cum[h][g] = sum_{g'<g}
    scale = max(max(row) for row in w) or 1.0
    best = (fe.lam(upper, lower), list(upper), list(lower))
    mu1 = [0.0] * len(fam.htrip[1]); mu2 = [0.0] * len(fam.htrip[2])
    cnt1 = [__import__('collections').Counter(t) for t in fam.htrip[1]]; cnt2 = [__import__('collections').Counter(t) for t in fam.htrip[2]]
    step0 = scale * 0.5
    for it in range(iters):
        c1 = [0.0] * nh; c2 = [0.0] * nh
        for i, ct in enumerate(cnt1):
            if mu1[i]:
                for h, m in ct.items(): c1[h] += m * mu1[i]
        for i, ct in enumerate(cnt2):
            if mu2[i]:
                for h, m in ct.items(): c2[h] += m * mu2[i]
        U = []; Lo = []
        for h in range(nh):
            # choose l <= u maximising cum[u+1]-cum[l] - c1*u + c2*l  (or exclude: value 0 with u=-1, l=G+1)
            bu = max(range(-1, G + 1), key=lambda u: cum[h][u + 1] - c1[h] * u)
            bl = max(range(0, G + 2), key=lambda l: -cum[h][min(l, G + 1)] + c2[h] * l)
            U.append(bu); Lo.append(bl)
        g1 = [sum(m * U[h] for h, m in ct.items()) - U1 for ct in cnt1]
        g2 = [L2 - sum(m * Lo[h] for h, m in ct.items()) for ct in cnt2]
        st = step0 / (1 + it) ** 0.7
        mu1 = [max(0.0, m + st * g / (G * 3)) for m, g in zip(mu1, g1)]
        mu2 = [max(0.0, m + st * g / (G * 3)) for m, g in zip(mu2, g2)]
        if it % 10 == 0:
            Ur, Lr = repair(fam, U, Lo, L)
            val = fe.lam(Ur, Lr)
            if val > best[0]: best = (val, Ur, Lr)
            if log and it % 50 == 0: log(f'lag {it}: viol1 {max(g1)} viol2 {max(g2)} repaired {val:.13f} best {best[0]:.13f}')
    return best


def cpsat_windows(fam, fe, upper, lower, L, rounds=6, time_limit=60, workers=2, log=None, trust=None):
    """CP-SAT on the linearised window problem (as in LaVerdi's note, Sec. 4): boolean a[h,g] = [u_h >= g],
    b[h,g] = [l_h <= g], cell x[h,g] = a and b; (4.1) as linear constraints on u_h = sum_g a - 1, l_h = sum_g (1-b);
    objective = Perron-weighted admitted mass at the current windows.  Re-linearise each round; a round's solution is
    kept only if the exact float lambda (FastEval) improves.  trust: optional max |change| per threshold."""
    from ortools.sat.python import cp_model
    G = 2 * (L - 2); U1 = 4 * (L - 2) - 1; L2 = 2 * (L - 2) + 1; nh = len(fam.heads)
    cur = fe.lam(upper, lower); upper, lower = list(upper), list(lower)
    for rnd in range(rounds):
        Kc = fe.K(upper, lower); n = len(Kc)
        phi = _pvec(Kc); pi = _pvec([[Kc[j][i] for j in range(n)] for i in range(n)])   # right / left Perron vectors
        w = [[sum(pi[x] * phi[y] * fe.W[x][y][h][g] for x in range(n) for y in range(n)) for g in range(G + 1)] for h in range(nh)]
        mx = max(max(r) for r in w) or 1.0
        wi = [[int(round(v / mx * 10 ** 9)) for v in r] for r in w]
        m = cp_model.CpModel()
        A = [[m.NewBoolVar('') for g in range(G + 1)] for h in range(nh)]
        B = [[m.NewBoolVar('') for g in range(G + 1)] for h in range(nh)]
        obj = []
        for h in range(nh):
            for g in range(G):
                m.AddImplication(A[h][g + 1], A[h][g]); m.AddImplication(B[h][g], B[h][g + 1])
            for g in range(G + 1):
                if wi[h][g] > 0:
                    x = m.NewBoolVar(''); m.AddImplication(x, A[h][g]); m.AddImplication(x, B[h][g]); obj.append(wi[h][g] * x)
            if trust is not None:
                uh = sum(A[h]) - 1; lh = (G + 1) - sum(B[h])
                m.Add(uh <= upper[h] + trust); m.Add(uh >= upper[h] - trust)
                m.Add(lh <= lower[h] + trust); m.Add(lh >= lower[h] - trust)
            for g in range(G + 1):   # hint: current solution
                m.AddHint(A[h][g], 1 if upper[h] >= g else 0); m.AddHint(B[h][g], 1 if lower[h] <= g else 0)
        for t in fam.htrip[1]: m.Add(sum(sum(A[h]) - 1 for h in t) <= U1)
        for t in fam.htrip[2]: m.Add(sum((G + 1) - sum(B[h]) for h in t) >= L2)
        m.Maximize(sum(obj))
        sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = time_limit; sol.parameters.num_workers = workers
        st = sol.Solve(m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            if log: log(f'cpsat round {rnd}: status {sol.StatusName(st)}'); break
        U = [sum(sol.Value(v) for v in A[h]) - 1 for h in range(nh)]
        Lo = [(G + 1) - sum(sol.Value(v) for v in B[h]) for h in range(nh)]
        assert fam.window_ok(U, Lo, L)[0]
        new = fe.lam(U, Lo)
        if log: log(f'cpsat round {rnd}: {sol.StatusName(st)} lin-obj {sol.ObjectiveValue():.0f} bound {sol.BestObjectiveBound():.0f} lambda {new:.13f} (cur {cur:.13f})')
        if new > cur: cur, upper, lower = new, U, Lo
        else: break
    return cur, upper, lower


# ---- step-dependent families (draft spec: BOARD 2026-12-02 L4; pending L5 sign-off) --------------------------------
# SPEC fields: rows (default family), optional step_rows {"t": rows} overriding the family at step t,
# optional score_steps [t, ...] (default 2..L-1).  Windows are indexed by core_sd head types.
class SDAdapter:
    """Lets the window optimisers treat a StepFamilies object like a Family: the optimisers take L_eff = |SC| + 2,
    for which their bounds 4(L_eff-2)-1, 2(L_eff-2)+1 and score range 2(L_eff-2) are the step-dependent ones."""
    def __init__(self, sf):
        self.sf = sf; self.heads = sf.heads; self.htrip = sf.htrip; self.problems = sf.problems
        self.Leff = len(sf.SC) + 2
    def window_ok(self, upper, lower, L=None):
        return self.sf.window_ok(upper, lower)


def is_sd(spec):
    return 'step_rows' in spec or 'score_steps' in spec


def sd_build(spec, L, te):
    import core_sd
    rows_t = [spec['step_rows'].get(str(t), spec['rows']) if 'step_rows' in spec else spec['rows'] for t in range(L)]
    sf = core_sd.StepFamilies(rows_t, L, te, spec.get('score_steps'))
    return sf


def sd_chain(spec, L, te, outdir, rounds=3, grid=10 ** 10, log=print):
    import core_sd
    sf = sd_build(spec, L, te); assert not sf.problems, sf.problems
    assert sf.window_ok(spec['upper'], spec['lower'])[0], 'windows violate the step-dependent (4.1)'
    os.makedirs(outdir, exist_ok=True); z = LU_Z; prev = None
    for k in range(1, rounds + 1):
        w, X, Y = prices_at(z)
        M = core_sd.exact_matrices(sf, spec['upper'], spec['lower'], X, Y, F, S, T)
        okc, J, best = core.certify(M['P0'], M['P1'], M['P2'], F, S, L, grid)
        if not okc or best <= z: log(f'round {k}: no progress (ok={okc}, best={best})'); break
        cert = {k2: spec[k2] for k2 in ('rows', 'step_rows', 'score_steps') if k2 in spec}
        cert.update({'note': 'L1 pipeline, STEP-DEPENDENT families (draft spec, needs L5 sign-off); W0 only',
                     'upper': spec['upper'], 'lower': spec['lower'], 'node_rates': NODE_RATES,
                     'seed': {'z': str(z) if k > 1 else '2.229206468135675727981404', **{c: str(w[c]) for c in 'svpq'}},
                     'f': '5573/2500', 'S': '10**28', 't': '1000001/1000000', 'target': _dec(best, grid), 'L': L, 'te': te, 'claimed': M})
        name = f'c{k}.json'
        if prev:
            cert['prior_cert'] = prev; cert['prior_cert_sha256'] = hashlib.sha256(open(os.path.join(outdir, prev), 'rb').read()).hexdigest()
        with open(os.path.join(outdir, name), 'w', newline=chr(10)) as fh: json.dump(cert, fh)
        log(f'round {k}: z={float(z):.12f} J={J} certified target {cert["target"]}'); prev = name; z = best


def _pvec(K, it=500):
    n = len(K); v = [1.0] * n
    for _ in range(it):
        w = [sum(K[i][j] * v[j] for j in range(n)) for i in range(n)]; m = max(w); v = [x / m for x in w]
    return v


# ---- k = 2 multi-deletion (L4 architecture, L5 sign-off C1-C7; see core_md.py) ----------------------------------
# SPEC: rows, upper, lower, L, te and md = {"obits": [12, 13], "ebits": [1, 7], "rte": [rows at te], "refine": false}
def md_build(spec, L, te):
    import core_md
    fam = family(spec['rows']); m = spec['md']
    md = core_md.MD(fam, L, te, m['rte'], tuple(m.get('obits', (12, 13))), tuple(m.get('ebits', (1, 7))), m.get('refine', False))
    return fam, md


def md_chain(spec, L, te, outdir, rounds=3, grid=10 ** 10, log=print):
    import core_md
    fam, md = md_build(spec, L, te); md.check_rte()
    assert not fam.problems and not md.problems, (fam.problems, md.problems)
    Le = len(md.score_steps) + 2
    assert fam.window_ok(spec['upper'], spec['lower'], Le)[0], 'windows violate (4.1) for the score steps'
    os.makedirs(outdir, exist_ok=True); z = LU_Z; prev = None
    for k in range(1, rounds + 1):
        w, X, Y = prices_at(z)
        M = core_md.exact_matrices(md, spec['upper'], spec['lower'], X, Y, F, S, T)
        ok, lam, mu1, mu2, best = core_md.certify(md, M, F, S, grid)
        if not ok or best <= z: log(f'round {k}: no progress (ok={ok}, best={float(best):.10f})'); break
        cert = {'note': 'L1 pipeline, k=2 MULTI-DELETION (L4 architecture; L5 conditions C1-C7); W0; Collatz-Wielandt spectral step',
                'rows': spec['rows'], 'upper': spec['upper'], 'lower': spec['lower'], 'md': spec['md'], 'node_rates': NODE_RATES,
                'seed': {'z': str(z) if k > 1 else '2.229206468135675727981404', **{c: str(w[c]) for c in 'svpq'}},
                'f': '5573/2500', 'S': '10**28', 't': '1000001/1000000', 'target': _dec(best, grid), 'L': L, 'te': te, 'D': md.D,
                'claimed': M, 'cw': {'lam': str(lam), 'mu1': str(mu1), 'mu2': str(mu2)}}
        name = f'c{k}.json'
        if prev:
            cert['prior_cert'] = prev; cert['prior_cert_sha256'] = hashlib.sha256(open(os.path.join(outdir, prev), 'rb').read()).hexdigest()
        with open(os.path.join(outdir, name), 'w', newline=chr(10)) as fh: json.dump(cert, fh)
        log(f'round {k}: z={float(z):.12f} certified target {cert["target"]} (lam/S={float(lam)/1e28:.12f})'); prev = name; z = best


def md_check(outdir, log=print):
    """(A) own exact recomputation (core_md) and (B) L4's excert.py matrices (independent implementation, base rule only)."""
    import core_md
    sys.path.insert(0, 'D:/capset/lanes/L4/work'); import excert
    allok = True
    for n in sorted(x for x in os.listdir(outdir) if x.startswith('c') and x.endswith('.json')):
        c = json.load(open(os.path.join(outdir, n))); L, te = c['L'], c['te']
        fam, md = md_build(c, L, te); md.check_rte()
        z = parse_fr(c['seed']['z']); w = {k: parse_fr(c['seed'][k]) for k in 'svpq'}
        bz = z / 3; beta, D, N, x, y, U0, R0 = seed.derived(z, w['s'], w['v'], NR)
        a = (not fam.problems and not md.problems and fam.window_ok(c['upper'], c['lower'], len(md.score_steps) + 2)[0]
             and seed.below(NR, bz, 252, Fr(251, 22), w['s'] ** 251) and seed.below(NR, bz, 641, 640 / D, w['v'] ** 640)
             and seed.below(NR, bz, 144, 137 * x + 6 * y, w['p'] ** 137 * w['q'] ** 6)
             and seed.below(NR, bz, 182, 3 * R0 + 178 * y, w['p'] ** 9 * w['q'] ** 718 / U0 ** 3) and md.D == c['D'])
        X, Y = seed.prices(z, w, NR)
        M = core_md.exact_matrices(md, c['upper'], c['lower'], X, Y, F, S, T)
        ok, lam, mu1, mu2, best = core_md.certify(md, M, F, S)
        a = a and ok and best >= parse_fr(c['target'])
        b = None
        if not c['md'].get('refine'):
            Pb = {nm: excert.matrices(c['rows'], L, te, tuple(c['md'].get('obits', (12, 13))), tuple(c['md'].get('ebits', (1, 7))),
                                      c['md']['rte'], c['lower'], c['upper'], m, o, F, int(S), rnd)
                  for nm, m, o, rnd in (('P0', X, 64 + Y, excert.floor_), ('P1', X * T ** -718, 64 + Y * T ** 9, excert.ceil_),
                                        ('P2', X * T ** 6, 64 + Y * T ** -137, excert.ceil_))}
            b = Pb == M
        log(f'{n}: target {c["target"]} A_own={"PASS" if a else "FAIL"} B_L4excert_matrices={"n/a (refine)" if b is None else ("EQUAL" if b else "DIFFER")}')
        allok = allok and a and b is not False
    log('MD CHAIN ' + ('PASS' if allok else 'FAIL')); return allok


# ---- alternating / per-step family helpers (L6 ranking #3, L2) ---------------------------------------------------
def trivial_scores(rows):
    """Rows given as masks or [mask, score|None]: return [mask, score] with the trivial conserved score e = 2 - i - j on
    live rows (in some state triple of the family) and None on blocking rows.  e = 2-i-j sums to 6-2s = 4/2 on every
    state triple, so conservation holds automatically."""
    import core_sd
    masks = [r[0] if isinstance(r, (list, tuple)) else r for r in rows]
    sf = core_sd.StepFam([[r, None] for r in masks], False)
    return [[r, (2 - core.src(r) - core.tgt(r)) if r in sf.live else None] for r in masks]


def alt_spec(fams, L, te, pattern=None):
    """fams: list of row lists (any length); pattern: family index per step t = 0..L-1 (default alternating 0,1,0,1,...).
    Missing scores are filled with trivial scores."""
    fams = [f if all(isinstance(r, (list, tuple)) and r[1] is not None or (isinstance(r, (list, tuple)) and r[1] is None) for r in f) and all(isinstance(r, (list, tuple)) for r in f) else trivial_scores(f) for f in fams]
    pattern = pattern or [t % len(fams) for t in range(L)]
    return {'rows': fams[pattern[0]], 'step_rows': {str(t): fams[pattern[t]] for t in range(L)}, 'L': L, 'te': te,
            'pattern': pattern, 'note': 'per-step families by pattern; windows to be optimised (sdopt)'}


def sd_ceiling(spec, L, te, z=LU_Z):
    """Windows-off value (every walk admitted; NOT a sound bound): f rho(K0)^(1/D) with K0 from the ordered product
    of the per-step tables.  Returns (ceiling, rho of the 2x2 port matrices' ordered product per row, float)."""
    import core_sd
    sf = sd_build(spec, L, te); w, X, Y = prices_at(z); fe = core_sd.FastEval(sf, X, Y, F)
    G = 2 * len(sf.SC); nh = len(sf.heads)
    return fe.lam([G] * nh, [0] * nh), sf


# ---- gadget chains / general layouts (L7 review; core_g.py) -------------------------------------------------------
# SPEC: {"gadgets": {"A": {"rows": [...], "layout": {"W","src","tgt","slots","scalars"}}, ...},
#        "pattern": ["A","B",...] of length n (or "pattern": "AB" plus "n": count; the pattern repeats; odd n allowed),
#        "te": embedding step, "out_bit": scalar bit of step 0, "emb_bit": slot bit of step te, optional "score_steps",
#        "upper", "lower" (head types of steps 0, 1)}.  Rows without scores get the trivial score 2 - i - j.
class GAdapter:
    def __init__(self, ch):
        self.ch = ch; self.heads = ch.heads; self.htrip = ch.htrip; self.problems = ch.problems; self.Leff = len(ch.SC) + 2
    def window_ok(self, upper, lower, L=None): return self.ch.window_ok(upper, lower)


def load_alphabet(spec):
    """Alphabet module named in spec['alphabet'] (path; default pipeline/alph_lu.py).  Returns (module, path, sha256)."""
    import importlib.util
    path = spec.get('alphabet') or os.path.join(HERE, 'alph_lu.py')
    sp = importlib.util.spec_from_file_location('alph_' + hashlib.sha256(path.encode()).hexdigest()[:8], path)
    mod = importlib.util.module_from_spec(sp); sp.loader.exec_module(mod)
    return mod, path, hashlib.sha256(open(path, 'rb').read()).hexdigest()


def g_build(spec):
    import core_g
    pat = spec['pattern']; n = spec.get('n', len(pat))
    pat = [pat[t % len(pat)] for t in range(n)]
    steps = [(spec['gadgets'][k]['rows'], spec['gadgets'][k]['layout']) for k in pat]
    return core_g.Chain(steps, spec['te'], spec['out_bit'], spec['emb_bit'], spec.get('score_steps')), pat


def g_chain(spec, outdir, rounds=3, grid=10 ** 10, log=print):
    import core_g
    ch, pat = g_build(spec); assert not ch.problems, ch.problems
    assert ch.window_ok(spec['upper'], spec['lower'])[0], 'windows violate (4.1) for the score steps'
    A, apath, ahash = load_alphabet(spec)
    assert all(f.lay.sd == A.SLOT_DIM for f in ch.F), 'layout slot_dim must equal the alphabet SLOT_DIM'
    os.makedirs(outdir, exist_ok=True); z = LU_Z; prev = None
    for k in range(1, rounds + 1):
        w = A.witness(z); okw, X, Y = A.verify(z, w); assert okw, 'alphabet price inequalities fail at z'
        M = core_g.exact_matrices(ch, spec['upper'], spec['lower'], X, Y, F, S, T, A.O_BASE, A.TILTS, A.SCALAR_W)
        ok, J, best = core_g.certify(ch, M, F, S, grid)
        if not ok or best <= z: log(f'round {k}: no progress (ok={ok}, best={float(best):.10f})'); break
        cert = {k2: spec[k2] for k2 in ('gadgets', 'pattern', 'n', 'te', 'out_bit', 'emb_bit', 'score_steps', 'upper', 'lower') if k2 in spec}
        cert['alphabet'] = spec.get('alphabet'); cert['alphabet_sha256'] = ahash; cert['alphabet_name'] = A.NAME
        cert.update({'note': 'L1 pipeline, GADGET CHAIN (general layouts; L7 review, step-dependent families L5-sound); W0',
                     'node_rates': NODE_RATES, 'seed': {'z': str(z) if k > 1 else '2.229206468135675727981404', **{c: str(v) for c, v in w.items()}},
                     'f': '5573/2500', 'S': '10**28', 't': '1000001/1000000', 'target': _dec(best, grid), 'D': ch.D, 'claimed': M})
        name = f'c{k}.json'
        if prev:
            cert['prior_cert'] = prev; cert['prior_cert_sha256'] = hashlib.sha256(open(os.path.join(outdir, prev), 'rb').read()).hexdigest()
        with open(os.path.join(outdir, name), 'w', newline=chr(10)) as fh: json.dump(cert, fh)
        log(f'round {k}: z={float(z):.12f} J={J} certified target {cert["target"]} (n={ch.n} steps, D={ch.D})'); prev = name; z = best


def g_check(outdir, log=print):
    """Own exact re-check of every certificate (fresh structure, A.1 witnesses, matrices, 2x2 tests, target, chain hashes)."""
    import core_g
    allok = True; prevt = None; prevn = None
    for n in sorted(x for x in os.listdir(outdir) if x.startswith('c') and x.endswith('.json')):
        raw = open(os.path.join(outdir, n), 'rb').read(); c = json.loads(raw); ch, pat = g_build(c)
        A, apath, ahash = load_alphabet(c)
        z = parse_fr(c['seed']['z']); w = {k: v for k, v in c['seed'].items() if k != 'z'}
        okw, X, Y = A.verify(z, w)
        a = (not ch.problems and ch.window_ok(c['upper'], c['lower'])[0] and ch.D == c['D'] and okw
             and ahash == c.get('alphabet_sha256', ahash) and all(f.lay.sd == A.SLOT_DIM for f in ch.F))
        a = a and (z == LU_Z if prevt is None else (z == parse_fr(prevt) and c.get('prior_cert_sha256') == prevn))
        M = core_g.exact_matrices(ch, c['upper'], c['lower'], X, Y, F, S, T, A.O_BASE, A.TILTS, A.SCALAR_W)
        ok, J, best = core_g.certify(ch, M, F, S); a = a and ok and best >= parse_fr(c['target']) and M == c['claimed']
        log(f'{n}: target {c["target"]} J={J} own={"PASS" if a else "FAIL"}'); allok = allok and a
        prevt = c['target']; prevn = hashlib.sha256(raw).hexdigest()
    log('G CHAIN ' + ('PASS' if allok else 'FAIL')); return allok


if __name__ == '__main__':
    main()
