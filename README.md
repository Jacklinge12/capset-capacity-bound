# Cap set capacity: certified Λ > 2.2296496059

Λ = lim r₃(d)^{1/d}, where r₃(d) is the maximum size of a cap set in F₃^d. This folder holds an exact certificate
chain proving **Λ > 2.2296496059**. Previous records:
- 2.2296357841: A. LaVerdi, Nov 2026, constant 4a in teorth/optimizationproblems, github.com/alexanderlvdi/capset-lower-bound- @ aa3817c;
- 2.229206468135…: Z. Lu, arXiv:2611.30110.

The gain over LaVerdi is +1.38·10⁻⁵.

## Credit
The construction and its proof are **ZeHua Lu's** (arXiv:2611.30110): two-colour slots, closed-walk
synchronization, single-slot recursion, the 7-dimensional alphabets and grouped-node filling, Theorem 4.1, and the
integer certificate method of Appendix A. **Alexander LaVerdi** introduced a free walk length L (general-L
appendix), score windows re-optimised by integer programming, and the certificate format used here.
The row gadget below is a 27-set, 8-point gadget of Deuber–Erdős–Gunderson–Kostochka–Meyer type (the DEGKM glue
of two copies gives LaVerdi's 372-row family). What is new here:
- running Lu's walk in **8-bit gadget steps** instead of 14-bit rows, with n = 33 steps;
- **per-gadget-step windows** optimised by CP-SAT.

The computer search and both verifications were run by AI coding agents (Claude) working for the owner. The lanes
involved are L7 (gadget structure), L1 (pipeline, windows, certificates) and L5 (independent referee, soundness review).

## The certificate
`certs/c1.json → c2.json → c3.json` is a chain. Each certificate's seed z is the previous target. c1 starts from
Lu's Theorem 1.1 bound z = 2.229206468135675727981404. SHA-256 sums are in certs/SHA256SUMS.

| cert | seed z | certified target | referee implied value |
|---|---|---|---|
| c1 | 2.229206468135675727981404 (Lu Thm 1.1) | 2.2296489779 | 2.2296489779653 |
| c2 | 2.2296489779 | 2.2296496050 | 2.2296496050242 |
| c3 | 2.2296496050 | **2.2296496059** | 2.2296496059128 |

**Row layout (one gadget step):** 8 bits.
- Bit 0: source port. Bit 1: complemented target port.
- Bits 2, 3, 5, 6, 7: seven-dimensional slots (Lu's alphabets U/M). Bit 4: scalar.
- Gadget rows: 209 57 85 177 29 109 205 229 233 173 99 139 39 120 75 135 180 216 116 236 226 18 156 198 170 46 78.

**Walk and windows:**
- Closed walks of n = 33 gadget steps. Bit 4 is deleted as the output scalar at step 0. The previous level is
  embedded in slot bit 5 at step te = 16.
- Scores are the trivial conserved score 2 − i − j. Windows lᵤ ≤ G ≤ uᵤ per head type (18 head types), with G
  summed over gadget steps 2..32.
- Dimensions per level: D = 36·33 − 8 = 1180.

**Why it is sound:** Lu's argument uses only ports, the witness property, slots, one deletable scalar and one
embedding slot. Gadget steps qualify as rows. The window condition is LaVerdi's (3) with n − 2 = 31 summed steps:
sum u < 124 on state-1 head-type triples and sum l > 62 on state-2 triples. The review is in REVIEW_L5.md.

## How to verify (Python 3, standard library only, no network)
```
cd results/G33
(cd certs && sha256sum -c SHA256SUMS)
python -X utf8 referee_L5/referee.py certs/c1.json certs/c2.json certs/c3.json   # independent referee, ~15 min, ends "ALL ACCEPTED"
python -X utf8 checker_L1/run.py gcheck certs                                     # L1 pipeline checker, ~30 s, ends "G CHAIN PASS"
python -X utf8 -B checker_L1_indep/gcheck_indep.py certs                          # L1 independent checker (no shared code), ~30 s, ends "RESULT PASS"
python -X utf8 referee_L5/geometry_check.py                                       # Lu App. B alphabet geometry, ends "ALL GEOMETRY CHECKS PASS"
cd controls && python -X utf8 make_controls.py && python -X utf8 run_controls.py   # 12 corrupted chains; ends "ALL CONTROLS REJECTED"
```
Controls (controls/EXPECTED.tsv, results in controls/RESULTS.txt):
- referee_L5 must reject all 12.
- checker_L1 must reject all except three that alter fields it never reads: the stated node rates, f and t.
  It always uses Lu's exact rates and the fixed f = 5573/2500, S = 10^28, t = 1000001/1000000, so those corruptions
  do not change what it verifies.
- Recorded runs of every command are in logs/.

## The two checkers
- **referee_L5/referee.py** (lane L5). Written from Lu's text without using Lu's or LaVerdi's code. It checks:
  - the witness property over all multisets of 3 rows, and the state triples T₁, T₂;
  - live/blocking rows, and conservation of the scores (trivial scores are filled in and then checked);
  - row and head types, head-type triples derived from raw port-matched ordered triples, and the strict window sums.
  - Prices: it re-derives its own price witnesses s, v, p, q from Lu's printed Table 2 FLOORS of the node rates,
    so it does not trust any rate file. This is sound because every price test increases in the rates (proof in
    REVIEW_L5.md). It also rejects certificates whose stated rates disagree with Table 2, f ≤ 0, or t ≤ 1.
  - Spectral claim: K₀ is rounded down and K± are rounded up in fixed point 2^-320, followed by exact tests
    ρ(K₀) > target^D > max ρ(K±).
- **checker_L1/** (lane L1 pipeline: run.py, core.py, core_g.py, seed.py, alph_lu.py). It runs the exact integer
  recursion of Lu A.3–A.6 for general gadget layouts, with Lu's exact node rates (`checker_L1/node_rates.json`,
  copied unchanged from Lu's supplement `appendix_a_data.json`, equal to LaVerdi's copy). It compares the integer
  matrices with the certificate's `claimed` field and checks the SHA-256 chain links. The packaged copy differs
  from the pipeline only in reading node rates from that local file.

- **checker_L1_indep/gcheck_indep.py** (lane L1): a third checker that shares no code with the pipeline: own
  structure, head types and window triples, and a different matrix algorithm (one transfer chain over
  (port, partial score) states). Prices come from the packaged alph_lu.py. Its J values equal checker_L1's.

## What is not machine-checked here
Taken from Lu as proved:
- Lemma 5.1 / Appendix C (grouped nodes: the derivation of the acceptance probabilities; the two printed rate
  tables are used);
- Proposition 5.2 (filling);
- Proposition 2.3 and Theorem 4.1 (read and re-derived by L5, see REVIEW_L5.md).

The 7-dimensional alphabet geometry of Appendix B is machine-checked by referee_L5/geometry_check.py from Lu's
Table 4. The chain starts from Lu's Theorem 1.1 bound as its seed.
