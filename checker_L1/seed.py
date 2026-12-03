"""Seed witnesses for Lu's Proposition 5.2 / (A.1) at a proven seed z < Lambda.  stdlib only.
Given z and the exact node rates (eta_b, B_b), returns the largest s, v, p, q on the 10^-30 grid (rounded down)
that satisfy the four strict inequalities of Lu (A.1), each re-checked in exact rational arithmetic:
  s^251 < H252(251/22),  v^640 < H641(640/D),  p^137 q^6 < H144(137x+6y),  p^9 q^718 / U0^3 < H182(3R0+178y)
with beta = z/3, D = 12+44s, N = 48+2Dv, x = (4+4z)/N, y = 1/16, U0 = beta*eta183*(3x+180y), R0 = beta*B183/U0,
and  h < H_b(u)  <=>  h > 0 and h(h - beta*eta_b*u) < beta^2*eta_b*B_b.
Credit: the construction and the inequalities are ZeHua Lu's (arXiv:2611.30110, App. A.1, Prop. 5.2).
"""
from fractions import Fraction as Fr
from decimal import Decimal as Dc, getcontext
getcontext().prec = 80
GRID = 10 ** 30

def parse_fr(s):
    if isinstance(s, int): return Fr(s)
    if isinstance(s, Fr): return s
    if s.startswith('10**'): return Fr(10 ** int(s[4:]))
    return Fr(s)

def _dc(q): return Dc(q.numerator) / Dc(q.denominator)

def below(nr, beta, b, u, h):
    eta, B = nr[b]
    return h > 0 and h * (h - beta * eta * u) < beta ** 2 * eta * B

def Hdec(nr, beta, b, u):
    eta, B = nr[b]; a = _dc(beta * eta * u); c = _dc(beta ** 2 * eta * B)
    return (a + (a * a + 4 * c).sqrt()) / 2

def derived(z, s, v, nr):
    beta = z / 3; D = 12 + 44 * s; N = 48 + 2 * D * v
    x = (4 + 4 * z) / N; y = Fr(1, 16)
    eta183, B183 = nr[183]; U0 = beta * eta183 * (3 * x + 180 * y); R0 = beta * B183 / U0
    return beta, D, N, x, y, U0, R0

def down(d): return Fr(int((d * GRID).to_integral_value(rounding='ROUND_FLOOR')), GRID)

def witnesses(z, nr):
    """z: Fraction; nr: {b: (eta, B)} Fractions.  Returns dict of Fractions s, v, p, q (all four (A.1) checks pass)."""
    beta = z / 3
    s = down(Hdec(nr, beta, 252, Fr(251, 22)) ** (Dc(1) / 251))
    while not below(nr, beta, 252, Fr(251, 22), s ** 251): s -= Fr(1, GRID)
    D = 12 + 44 * s
    v = down(Hdec(nr, beta, 641, 640 / D) ** (Dc(1) / 640))
    while not below(nr, beta, 641, 640 / D, v ** 640): v -= Fr(1, GRID)
    beta, D, N, x, y, U0, R0 = derived(z, s, v, nr)
    A1 = Hdec(nr, beta, 144, 137 * x + 6 * y).ln()
    A2 = (Hdec(nr, beta, 182, 3 * R0 + 178 * y) * _dc(U0) ** 3).ln()
    det = Dc(137 * 718 - 6 * 9)
    lp = (A1 * 718 - A2 * 6) / det; lq = (A2 * 137 - A1 * 9) / det
    p, q = down(lp.exp()), down(lq.exp())
    for _ in range(1000):
        ok1 = below(nr, beta, 144, 137 * x + 6 * y, p ** 137 * q ** 6)
        ok2 = below(nr, beta, 182, 3 * R0 + 178 * y, p ** 9 * q ** 718 / U0 ** 3)
        if ok1 and ok2: break
        if not ok1: p -= Fr(1, GRID)
        if not ok2: q -= Fr(1, GRID)
    else: raise RuntimeError('witness search failed')
    return {'s': s, 'v': v, 'p': p, 'q': q}

def prices(z, w, nr):
    """Filling prices X = N p and Y = 128 q (Lu Prop. 5.2)."""
    beta, D, N, x, y, U0, R0 = derived(z, w['s'], w['v'], nr)
    return N * w['p'], 128 * w['q']

if __name__ == '__main__':
    import sys, json
    c = json.load(open(sys.argv[1])); nr = {int(b): (parse_fr(v[0]), parse_fr(v[1])) for b, v in c['node_rates'].items()}
    z = parse_fr(c['seed']['z']); w = witnesses(z, nr)
    for k in 'svpq':
        mine, theirs = w[k], parse_fr(c['seed'][k])
        print(k, 'equal' if mine == theirs else f'DIFF mine-theirs = {float((mine - theirs) * GRID):+.3f} grid units')
