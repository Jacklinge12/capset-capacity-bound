# L5 referee review for the G33 certificate

This bundles three L5 documents. Section 1 was written for G34 (n = 34, te = 17); it applies verbatim to G33 (n = 33, te = 16, D = 36*33 - 8 = 1180, window bounds 4*31 = 124 and 2*31 = 62).

## 1. Gadget steps as rows

Verdict on (a), 8-bit gadget steps as Lu rows: SOUND.
Setup: layout W = 8, source port bit 0, complemented target port bit 1, 7-dim slots {2,3,5,6,7}, scalar {4}.
Deleted output scalar = bit 4 at gadget step 0; embedded level = slot bit 5 at gadget step te.

Why Lu's argument applies unchanged. Nothing in Lu Sec. 2-5 or LaVerdi's general-L appendix uses the 14-bit
layout. It uses only these properties of a "row":
1. Two port bits (source; complemented target) chaining j(r(t)) = i(r(t+1)), and real bits otherwise.
2. The witness property of the row family (any three rows, not all equal, have a bit with exactly two 1s). Lemma 3.1
   is then a statement about the cyclic sequence of steps, for any number of steps and any number of real bits.
   Checked from the raw gadget rows: 0 violations over all 3654 multisets.
3. Prop 2.3(1): a two-colour slot at each real position (7-dim alphabets U/M, or the scalar slot). Any layout.
4. Prop 2.3(2) deletion: needs a 1-dim scalar with both signs realisable. Gadget bit 4 is a scalar. OK.
5. Embedding: a 7-dim slot at step te replaced by the previous level (colour = row bit). Bit 5 is a slot. OK.
6. Score windows (LaVerdi (3)) with the sum over steps 2..n-1: n - 2 = 32 terms, bounds 4*32 - 1 = 127 and
   2*32 + 1 = 65. Trivial score 2 - i - j conserves automatically (6 - 2s per triple). Checked: max sum u = 126,
   min sum l = 66 over the head-type triples derived from raw ordered gadget-row triples (17 resp. 20).
7. Theorem 4.1 with D = (real dims per step) * n - 7 - 1 = 36*34 - 8 = 1216. The certificate states D = 1216.
8. Prices/filling: each 7-dim slot carries X or 64+Y and each scalar 1 or 2, exactly as in Lu. Records' (A, B)
   are unaffected by the layout.

Gadget-unit windows. The admitted walk family is defined directly on gadget steps (34 steps, heads = the first
two gadget steps, 6 row types, 18 head types). It is NOT claimed to equal LaVerdi's 372-row L = 17 family. It is
a different synchronizing word family, and its synchronization is proved directly by items 2 and 6 at the gadget
level. The relation to 14-bit rows (two glued gadgets = one 372-row) is therefore not needed for soundness.
Odd n is also fine.

Referee support: referee.py now reads general layouts (fields gadgets{A:{rows, layout{W, src, tgt, slots,
scalars}}}, pattern 'A', n, te, out_bit, emb_bit, optional D) and fills trivial scores when none are given.
Single-gadget chains only for now; alternating patterns ('AB...') need per-step families, which is easy to add
when one exists.

## 2. Conditions every certificate must satisfy (pipeline/REFEREE.md)

Owner: L5 (referee). A result counts only after `lanes/L5/referee.py` (independent of LaVerdi's and Lu's code,
written from Lu arXiv:2611.30110 and the field list in LaVerdi's note) ACCEPTs it, in addition to the lane's own
two checks. To submit: put the certificate JSON (LaVerdi format: rows, upper, lower, seed{z,s,v,p,q}, t, target,
L, te) somewhere under D:\capset and post its path on BOARD.md.

## A. Combinatorial conditions (base family W0)
Notation: a row is a 14-bit mask; bit 0 = source port i(r), bit 6 = complemented target port j(r) = 1 - r6;
real bits = all other 12 (bits 1-5, 7-11 seven-dimensional, 12-13 scalars; bit 5 hosts the embedded level at
step te, bit 12 at step 0 is the deleted output scalar).

A1. Rows distinct, 14-bit.
A2. Witness property over ALL multisets {a,b,c} of rows (repetition allowed), not all equal: some bit has exactly
    two 1s. (Equivalent to: antichain AND no 3-sunflower. The antichain half is what covers {A,A,B}.)
A3. State triples T_s, s in {1,2}: multisets with no REAL bit carrying exactly two 1s, s ones among source ports,
    s ones among target ports.
A4. Live rows = rows in some triple of T_1 UNION T_2. Every live row has an integer score, every other row has
    none (blocking: always admitted). Lu and LaVerdi require the two live sets to coincide; the union is what
    the proof needs (a row live only in state 2 must still be scored, or soundness fails in state 2).
A5. Conservation: e(a)+e(b)+e(c) = 4 on every triple of T_1 and = 2 on every triple of T_2 (scores may be integers or exact rationals, JSON strings "a/b"; score shaping e = 2-i-j + delta is covered). The constants must
    be exactly these (the window bounds below use 4(L-2), 2(L-2)); a different conservation constant would need
    different window bounds.
A6. Head types are pairs of row types at steps 0,1. Head-type triples H_s must be derived from the raw rows:
    all port-matched pairs of ordered T_s triples at steps 0 and 1 (ports match walk by walk). Counted with
    multiplicity.
A7. Window condition: sum of u_h over every triple of H_1 < 4(L-2); sum of l_h over every triple of H_2
    > 2(L-2) (strict; for integer data the same as <= 4(L-2)-1 and >= 2(L-2)+1). (l_h > u_h is allowed: the head type is then excluded.)
A8. If companion widening (Lu 3.3) is used: l_h <= u_h + 1 for every head type (used silently in Lu Prop 3.2:
    "neither can exceed its upper bound (even if admitted from below via I2)"); I_1, I_2 must meet every triple
    of H_1 resp. H_2 at most once with multiplicity; the exclusion test must range over ALL ordered compatible
    companion head pairs, including repeated walks (triples (P,P,Q)). referee.py supports it: certificate fields I1, I2 (lists of head
    indices); companion head pairs are the union over actual rows of each head type (safe over-approximation); the second
    companion score range is [smin(L-2), smax(L-2)] from the actual scores. lanes/L5/select_I.py chooses I1, I2 greedily.

## B. Prices (Lu Prop 5.2, test A.1)
B1. Seed z must be a proven strict lower bound: Lu Thm 1.1 (2.229206468135675727981404) or the target of an
    already accepted certificate. z > 1.
B2. s, v, p, q > 0 and the four tests h(h - kappa eta_b u) < kappa^2 eta_b B_b (kappa = z/3) for
    (b,u,h) = (252, 251/22, s^251), (641, 640/D, v^640), (144, 137x+6y, p^137 q^6),
    (182, 3R0+178y, p^9 q^718 / U0^3), with D = 12+44s, N = 48+2Dv, x = (4+4z)/N, y = 1/16,
    U0 = kappa eta_183 (3x+180y), R0 = kappa B_183 / U0. Prices X = N p, Y = 128 q.
B3. Node rates: the referee uses LOWER bounds (Lu Table 2 floors at 1e-12) instead of trusting any file.
    Sound because each test is increasing in eta_b, B_b: tests 1-3 directly (H_b is increasing in eta, B);
    test 4: U0 ~ eta_183, R0 ~ 1/eta_183, and with H_182 concave, H(0) > 0, scaling eta_183 by lambda > 1
    multiplies U0^3 by lambda^3 and divides H_182 by at most lambda, so U0^3 H_182 increases; B_183 increases R0.

## C. Transfer matrices and spectral claim (Lu Thm 4.1 for walk length L, D = 72L - 8)
C1. K_ab = sum over closed walks of W0 (ports chain cyclically, time 0 marked) with output colour a = 1 - r12 at
    step 0 and embedded colour b = r5 at step te, of the product of slot factors: X per T seven-dim slot,
    64+Y per O seven-dim slot, 1 per T scalar, 2 per O scalar; the embedded slot (bit 5 at step te) and the
    deleted scalar (bit 12 at step 0) contribute 1. 2 <= te <= L-1.
C2. Admission: walk contains a blocking row, or l_h <= G <= u_h with h its head type and G the score sum over
    steps 2..L-1.
C3. K0 = K(X,Y), K- = K(X t^-718, Y t^9), K+ = K(X t^6, Y t^-137), t > 1 (the 64 isolated choices untilted).
C4. Claim Lambda > target needs rho(K0) > target^D and rho(K0) > max(rho(K-), rho(K+)), K0 > 0.
    The referee proves rho(K0_low) > target^D > max(rho(K-_up), rho(K+_up)) with entries normalised by
    target^(72L-7) and computed in fixed point 2^-320 with directed rounding (down for K0, up for K+-).

## D. Not machine-checked by the referee yet (taken from Lu; audit status in lanes/L5/AUDIT.md)
D1. Prop 2.3 (gluing, scalar deletion), Lemma 3.1 (port states; holds for any L, re-derived), Thm 4.1.
D2. Appendix B geometry (U, M, fibres, stars, (-M-M) cap U empty): checkable by computer from Table 4; TODO.
D3. Lemma 5.1 / Appendix C (grouped nodes, node rates): the deepest part; audit in progress.
D4. Prop 5.2 (filling) and the fibre-merging lemma: audited by reading.

## 3. Soundness audit of Lu's proof (lanes/L5/AUDIT.md)

Status legend: OK = re-derived, no gap; NOTE = correct but uses an unstated condition that certificates must
check; OPEN = not yet audited in depth; ISSUE = possible gap.

## Section 2 (two-colour slots)
- Def 2.1 / Lemma 2.2: OK (3v = 0 argument; (a,a,b) gives y = x).
- Prop 2.3 part 1 (gluing): OK. Needs only: W synchronizing on REAL positions (ports carry no coordinates).
- Prop 2.3 part 2 (scalar deletion): OK. Requires the active scalar to realise both signs with everything else
  fixed: holds because an O scalar is {+1,-1} recorded per realisation and bit 12's status is in the word.

## Section 3 (synchronizing walks)
- Witness claim: OK, but NOTE: needs both antichain (case {A,A,B}) and 3-sunflower-free (distinct case).
  Checkers must test all multisets with repetition (referee.py F2 does).
- Lemma 3.1: OK, re-derived; independent of the cycle length L (LaVerdi's appendix agrees). Consequence: all
  steps of a non-identical compatible triple lie in T_s (same s), none identical.
- Blocking rows: NOTE: must be rows in no triple of T_1 UNION T_2 (Lu/LaVerdi check the two live sets coincide;
  union is the condition the proof needs).
- (3.2) windows: OK for general L with D_1 = 4(L-2), D_2 = 2(L-2). Head-type triples must come from raw
  port-matched ordered triples at two consecutive steps; using types is exact because ports are part of the type
  and steps 0 and 1 are chosen independently subject to ports.
- 3.3 companion widening, Prop 3.2: NOTE: silently needs l_h <= u_h + 1 (a walk admitted from below via I2 must
  not exceed u; symmetric for state 2). Lu's A.3 checks 0 <= l_h <= u_h <= 24, which implies it. Relaxation B_s(P)
  is an over-approximation of first-companion suffix scores: sound. Must include repeated walks (P,P,Q).

## Section 4 (recursion, spectral bound)
- Dimension: 72L - 7 - 1 per level (embedded 7-dim slot replaced by the previous level's space). OK.
- K entries: slot factors X, 64+Y, 2, 1; embedded slot and deleted scalar contribute 1. OK.
- Thm 4.1: OK. Cone inequalities and tilt signs re-derived (a record cannot violate both cone inequalities
  unless A = B = 0, which is inside). Perron-Frobenius on K0 > 0. Disjointness of records' cap sets from Prop 2.3.

## Section 5 (alphabets, filling)
- (5.1) constant L_z: OK for any proven z < Lambda (Lambda = sup).
- Zero fibre (5.2): OK given Appendix B facts (f(v) = v1 + v6 maps each of the 8 lines of C onto F_3, 4
  preimages per value).
- Fibre merging (random sign swap): OK; yields V F(Z/V).
- Prices: N = 48 + 2Dv, D = 12 + 44s, x = (4+4z)/N, y = 8/128 = 1/16 re-derived from the fibre sizes.
- Chain transfer matrix K_b(t) = [[kappa eta t, kappa eta],[kappa B, 0]] re-derived (states: last output
  nonzero / zero); test (A.1) h(h - kappa eta t) < kappa^2 eta B re-derived. Type-1 (144 = 137+6+1) and type-2
  (183 = 3+180, 182 = 3+178+1, per step (9,718)) bookkeeping re-derived. OK.
- Monotonicity of the four tests in (eta_b, B_b): proved (REFEREE.md B3); so Table-2 floors are safe.
- Prop 5.2 leftovers: < 146d marked, < 724d ordinary, fixed nonzero at constant cost: OK.

## Appendix B (geometry): OK, machine-checked (lanes/L5/geometry_check.py, from the paper's Table 4 and E, C, D+-):
  |T0|=160, |U|=200, |M|=182, M and U disjoint, (-M-M) cap U empty; U: 80 lines, 64 isolated, rainbow 3-colouring
  64/8/64 with cap colour classes; M: zero-sum colouring with fibres 83/16/83 (16 sign choices, all valid), 258 rainbow
  lines, zero fibre = E+C with 8 lines in C, f = v1+v6 onto F_3 with 4 preimages; each nonzero fibre: 35 lines,
  24 isolated, second level 29/1/29, each 29-fibre an 11-spoke star on 23 points + 6 isolated. Not re-derived: that T0
  comes from the FunSearch 512-cap (irrelevant for soundness: only the listed properties are used).
## Appendix C (Lemma 5.1): structure read:
- recovery: one-zero words of equal coordinate sum form a cap via matching + no alternating six-cycle (C.1/C.2);
  mixed lines (two one-zero, one all-nonzero) get colours 0, +1, -1 when retained (C.3); all-nonzero words lie in
  {+-1}^b, a cap. Zero-sum triples with one one-zero word and two all-nonzero words have unequal sums. OK.
- acceptance numerics (C.4, C.5, (C.2)-(C.4) formulas, window tables): OPEN. Two implementations exist (Lu's
  verify_appendix_c.py, LaVerdi's rates.py); referee.py uses only the printed Table 2 floors as lower bounds.

## LaVerdi general-L appendix
- Lemma 1, Prop 2, dimension 72L - 8, A.3 bookkeeping f^(72L-7): agree with my derivation. OK.
