"""Alphabet module: Lu's two 7-dim alphabets U, M (arXiv:2611.30110, Sec. 5, App. A.1, Prop. 5.2).
INTERFACE every alphabet module must provide (the pipeline calls only these):
  NAME, SLOT_DIM (int), O_BASE (Fraction or int: weight of an ordinary O slot without the open part),
  SCALAR_W (T weight, O weight) of a scalar, TILTS ((a1, b1), (a2, b2)): exponents of t on X and Y in the two tail
      matrices (from the alphabet's record cone),
  witness(z) -> dict of exact Fractions (rational witnesses for the price inequalities at seed z),
  verify(z, w) -> (ok, X, Y): exact check of all price inequalities at z with witnesses w, and the certified prices.
Soundness of verify() (that it implies the alphabet's Prop. 5.2) is the alphabet author's proof, refereed by L5."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import seed
from fractions import Fraction as Fr
from core import parse_fr
NAME = 'Lu U/M (7-dim), Prop 5.2'
SLOT_DIM = 7; O_BASE = 64; SCALAR_W = (1, 2); TILTS = ((-718, 9), (6, -137))
_REF = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'node_rates.json')   # packaged: Lu's exact rates (supplement)
NR = {int(b): (parse_fr(v[0]), parse_fr(v[1])) for b, v in json.load(open(_REF))['node_rates'].items()}
def witness(z): return seed.witnesses(z, NR)
def verify(z, w):
    w = {k: parse_fr(v) for k, v in w.items()}
    if min(w.values()) <= 0 or z <= 1: return False, None, None
    bz = z / 3; beta, D, N, x, y, U0, R0 = seed.derived(z, w['s'], w['v'], NR)
    ok = (seed.below(NR, bz, 252, Fr(251, 22), w['s'] ** 251) and seed.below(NR, bz, 641, 640 / D, w['v'] ** 640)
          and seed.below(NR, bz, 144, 137 * x + 6 * y, w['p'] ** 137 * w['q'] ** 6)
          and seed.below(NR, bz, 182, 3 * R0 + 178 * y, w['p'] ** 9 * w['q'] ** 718 / U0 ** 3))
    X, Y = seed.prices(z, w, NR)
    return ok, X, Y
