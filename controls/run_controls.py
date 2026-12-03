"""Run every control through both checkers. referee_L5 must reject every control; checker_L1 must reject every control
except those marked IGNORES-FIELD in EXPECTED.tsv (fields it never reads).
Run from this folder after make_controls.py:  python run_controls.py   (exit 0 iff every control is rejected)"""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
REF = os.path.join(HERE, '..', 'referee_L5', 'referee.py')
L1 = os.path.join(HERE, '..', 'checker_L1', 'run.py')
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'EXPECTED.tsv')) if l.strip() and not l.startswith('#')]
allok = True
out = open(os.path.join(HERE, 'RESULTS.txt'), 'w')
for name, e1, e2, reason in rows:
    d = os.path.join(HERE, name)
    files = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith('.json'))
    r1 = subprocess.run([PY, '-X', 'utf8', REF] + files, capture_output=True, text=True)
    r2 = subprocess.run([PY, '-X', 'utf8', L1, 'gcheck', d], capture_output=True, text=True)
    rej1 = r1.returncode != 0 and 'ALL ACCEPTED' not in r1.stdout
    rej2 = r2.returncode != 0 and 'G CHAIN PASS' not in r2.stdout
    why1 = ([l.strip() for l in r1.stdout.splitlines() if 'REJECT:' in l] + [(r1.stderr.strip().splitlines() or [''])[-1]])[0]
    line = '%-15s referee_L5 %-8s checker_L1 %-8s | expected: %s | referee: %s' % (
        name, 'REJECT' if rej1 else 'ACCEPT!', 'REJECT' if rej2 else ('ignores' if e2 == 'IGNORES-FIELD' else 'ACCEPT!'), reason, why1[:110])
    print(line, flush=True); out.write(line + '\n')
    allok = allok and rej1 and (rej2 or e2 == 'IGNORES-FIELD')
print('ALL CONTROLS REJECTED' if allok else 'SOME CONTROL ACCEPTED'); out.write('ALL CONTROLS REJECTED\n' if allok else 'SOME CONTROL ACCEPTED\n')
sys.exit(0 if allok else 1)
