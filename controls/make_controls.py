"""Build negative controls for the G33 chain. Each control is a directory holding a corrupted chain (c1[, c2, c3]);
both checkers must reject every one. Expected rejection reasons are in EXPECTED.tsv.
Run from this folder:  python make_controls.py"""
import json, os, copy, hashlib, shutil
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(HERE, '..', 'certs')
c1 = json.load(open(os.path.join(CERTS, 'c1.json')))
c3 = json.load(open(os.path.join(CERTS, 'c3.json')))

def write(name, chain, reason, l1='REJECT'):
    d = os.path.join(HERE, name)
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    for i, c in enumerate(chain, 1):
        json.dump(c, open(os.path.join(d, 'c%d.json' % i), 'w'))
    EXP.append((name, l1, reason))

EXP = []
d = copy.deepcopy(c1); d['upper'] = [u + 1 for u in d['upper']]
write('u_plus1_all', [d], 'window: state-1 head-triple sum of u too large')
d = copy.deepcopy(c1); d['lower'] = [l - 1 for l in d['lower']]
write('l_minus1_all', [d], 'window: state-2 head-triple sum of l too small')
d = copy.deepcopy(c1); g = d['gadgets']['A']; g['rows'][3] ^= 1 << 2
write('flip_bit', [d], 'witness property or structure broken by a flipped bit in a gadget row')
d = copy.deepcopy(c1); g = d['gadgets']['A']; g['rows'].append(g['rows'][0])
write('dup_row', [d], 'duplicate gadget row')
d = copy.deepcopy(c1); a, b = d['node_rates']['183']; d['node_rates']['183'] = [str(Fr(a) * Fr(10001, 10000)), b]
write('eta183_up', [d], 'stated node rate disagrees with Lu Table 2 / certified prices', l1='IGNORES-FIELD')
d = copy.deepcopy(c1); d['f'] = '-5573/2500'
write('f_negative', [d], 'f must be positive', l1='IGNORES-FIELD')
d = copy.deepcopy(c1); d['t'] = '1'
write('t_eq_1', [d], 'tilt t must exceed 1', l1='IGNORES-FIELD')
d = copy.deepcopy(c1); d['seed']['z'] = '2.2297'
write('seed_unproven', [d], 'seed z is not a proven lower bound')
d = copy.deepcopy(c1); d['n'] = d['n'] - 1
write('n_minus1', [d], 'walk length changed: windows/D no longer valid')
d = copy.deepcopy(c1); d['D'] = d['D'] + 1
write('D_wrong', [d], 'stated D does not match the layout')
d = copy.deepcopy(c1); d['target'] = '2.22964898'
write('c1_target_up', [d], 'target above the certified value of c1 (implied 2.2296489779653)')
d = copy.deepcopy(c1); d['seed']['p'] = '-' + d['seed']['p']
write('p_negative', [d], 'price witness must be positive')
open(os.path.join(HERE, 'EXPECTED.tsv'), 'w').write(
    '# name\treferee_L5\tchecker_L1\treason   (IGNORES-FIELD: checker_L1 uses fixed f, S, t and Lu exact node rates and never '
    'reads these certificate fields, so the corruption does not change what it verifies)\n'
    + ''.join('%s\tREJECT\t%s\t%s\n' % e for e in EXP))
print('%d controls written' % len(EXP))
