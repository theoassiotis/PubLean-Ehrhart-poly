# Corrections and differences from the paper

This document concerns [arXiv:2111.07879v2](https://arxiv.org/abs/2111.07879v2),
dated 20 April 2023. Page numbers refer to the printed paper.
It records corrections, proof differences and qualifications relevant to the
formalisation. [CORRESPONDENCE.md](CORRESPONDENCE.md) gives the complete
release scope and the principal paper-to-Lean mapping.

| ID | Paper location | Difference |
|---|---|---|
| C1 | Theorem 2.9, p. 7 | Interior-count domain correction |
| C2 | §3.1, p. 17 | Missing dilation factor |
| C3 | §3.1, p. 18 | Replacement for an invalid lattice witness |
| C4 | Proposition 4.2, pp. 23–24, (19)–(20), and §4.2 | Corrected shift and inverse |
| C5 | Proposition 2.23, pp. 11–12 | Invalid fixed-content decomposition; replacement proof |
| C6 | Definition 2.4, p. 6 | Row-length wording |
| C7 | Theorem 2.11, p. 7 | Ambient versus relative interior |

## C1. Interior counts at zero dilation

Theorem 2.9 asserts agreement with literal interior lattice counts also at
zero dilation, using the convention `N A = {N v : v ∈ A}`. For `V = [0,1]`,
the positive-dilation interior count is `N − 1`. Its polynomial continuation
has value `−1` at zero, whereas `0 · int(V) = {0}` has one lattice point.
Choosing a quasipolynomial does not remove the obstruction: its residue-zero
constituent is determined by its values at positive multiples of its period.

The repair requires agreement of the interior continuation with literal
counts only at **positive dilation**. Its value at zero is a continuation,
rather than the count of the zero dilation. This does not require dropping
the zero-dilation closed count for a nonempty polytope.

**Lean implementation.**
`EhrhartPoly.Unitary.first_interior_continuation_zero_ne_literal` records the
example. The general applications compare interior counts at positive ranks.
See [FirstEhrhart.lean](EhrhartPoly/Unitary/FirstEhrhart.lean),
[unitary reciprocity](EhrhartPoly/Unitary/Reciprocity.lean) and
[symplectic reciprocity](EhrhartPoly/Symplectic/Reciprocity.lean).

**Effect.** This repairs a background counting convention. The principal
positive-rank conclusions are unchanged.

## C2. Scale the unitary reconstruction constant

The reconstruction displayed for `N int(Vᵁ)` in §3.1 repeats the constant
from the undilated region. The entire affine row-sum equation must scale.
With `r(j) = kq − |kq − j|`, the reconstructed pivot in a constrained row is

```text
v₁^(2qℓ) = N r(2qℓ)/2 − Σᵢ₌₂^r(2qℓ) vᵢ^(2qℓ).
```

The missing factor is `N`. Leaving it out fixes the row sum at its
height-one value while the other coordinates scale.

**Lean implementation.** `Elimination.reconstruct` includes the scale, and
`Polytope.reconstruct_smul` proves compatibility with dilation. See
[Elimination.lean](EhrhartPoly/Unitary/Elimination.lean) and
[Polytope.lean](EhrhartPoly/Unitary/Polytope.lean).

**Effect.** The repaired formula identifies the dilated region used in the
proof. No principal theorem statement is changed.

## C3. Use a genuine unitary lattice witness

The claim that the origin belongs to every dilate of the reduced unitary
polytope is false in general. At `k = 4`, `q = N = 1`, setting all retained
coordinates to zero reconstructs an eliminated coordinate equal to `2`,
outside the required interval `[0,1]`.

A canonical integral Gelfand–Tsetlin pattern supplies the required witness
instead. In the full-triangle convention, row `r` has `N` in its first
`floor(r/2)` entries and zero in the remaining entries. It interlaces, has
the required top row, and its constrained row `2jq` sums to `Njq`.
Transport through the chart equivalence gives an actual lattice point.

**Lean implementation.** `EhrhartPoly.Unitary.canonicalGT` constructs the
pattern; `lattice_card_pos` and `lattice_card_pos_all` give positivity of the
lattice count in their stated domains. See
[Nonempty.lean](EhrhartPoly/Unitary/Nonempty.lean).

**Effect.** This replaces the invalid witness in the nonvanishing argument;
the desired conclusion is retained.

## C4. Centre the symplectic shift at row `2kq`

In Proposition 4.2, the printed forward offset is
`2kq + 2 − 2i − |kq − j|`. With `m = kq`, the corrected offset is

```text
δ(m,j,i) = 2m + 2 − 2i − |2m − j|.
```

The forward map adds this offset and the inverse subtracts the same offset.
The same correction applies where the shift is reused in §4.2.
For `m = 1`, the printed offsets are `(2,1,0)`, which do not give the
asserted strict pattern from the zero pattern. The corrected offsets are
`(1,2,1)`, agreeing with Figure 10. Their even- and odd-row sums make the
balance-bracket increments vanish.

**Lean implementation.** `EhrhartPoly.Symplectic.delta` is the corrected
offset. Its row-sum and balance identities are in
[ShiftBalance.lean](EhrhartPoly/Symplectic/ShiftBalance.lean).
`shiftData` and `unshiftData`, with the forward/inverse pattern proofs, are in
[PatternsAndShift.lean](EhrhartPoly/Symplectic/PatternsAndShift.lean).

**Effect.** This repairs the proof bijection and its inverse. The three
principal conclusions are unchanged.

## C5. Replace the unitary fixed-content polynomiality argument

The proof of Proposition 2.23 sums over fixed integral stretched contents.
That sum does not count every admissible unitary pattern: only selected row
sums are constrained, and the other row sums need not be divisible by `N`.
For `k = q = 1`, the actual patterns have a lower entry in `{0,…,N}` and
therefore count `N + 1`. The displayed fixed-content sum counts only lower
entries `0` and `N`; at `N = 2` it gives `2` instead of `3`.

Allowing the contents to depend on `N` repairs this counting omission but
does not establish polynomiality by a finite sum over fixed stretched
contents. The formalisation instead uses ordinary Schur/tableau branching,
a cleared rectangular bialternant, finite collision jets and coefficient-tail
estimates to obtain a rational polynomial tail. Positive Ehrhart
quasipolynomiality then extends that agreement to every positive rank.

**Lean implementation.** `EhrhartPoly.Unitary.moment_eventually_polynomial`
establishes the tail; `EhrhartPoly.unitaryMoMPolynomial_existsUnique`
constructs the unique polynomial with the exact degree. See
[PolynomialExistence.lean](EhrhartPoly/Unitary/PolynomialExistence.lean) and
[EventualPolynomialBridge.lean](EhrhartPoly/Unitary/EventualPolynomialBridge.lean).

**Effect.** The polynomiality conclusion is retained with a different proof.
It is proved, rather than assumed as an additional input to the main results.

## C6. Unequal row lengths in Definition 2.4

The first unequal-length clause assigns length `M` to `μ` and length `M−1`
to `λ`, but its displayed inequalities use `λ_M` and end the `μ` indices at
`M−1`. The growing-row chains in Definitions 2.12 and 2.24 also use a longer
`λ` row and a shorter `μ` row.

The formalisation follows the coherent displayed order: `λ` has length `M`
and `μ` has length `M−1`. See the unitary row interfaces in
[Diamond.lean](EhrhartPoly/Unitary/Diamond.lean) and the symplectic
`HalfInterlaces` definition in
[PatternsAndShift.lean](EhrhartPoly/Symplectic/PatternsAndShift.lean).

**Effect.** Correcting the row lengths in the prose reconciles the wording
with the displayed inequalities and the row conventions used in the
formalisation.

## C7. Reciprocity for lower-dimensional regions

Theorem 2.11 needs a qualification if interior means ordinary ambient
interior for a polytope of arbitrary dimension. For `V = {0} ⊂ ℝ`, the
polytope has dimension zero and closed counting polynomial `1`, while its
ambient interior is empty. Thus the signed negative evaluation is `1` but
the positive-dilation ambient-interior count is `0`.

The general formulation can use **relative interior**, or require
**full dimensionality** while keeping ordinary interior. This issue is
separate from the zero-dilation problem in C1.

**Lean implementation.** Both regions used for the principal results have
proved nonempty ordinary interiors and full dimension. See
[unitary dimension](EhrhartPoly/Unitary/Dimension.lean),
[symplectic dimension](EhrhartPoly/Symplectic/Dimension.lean) and
[the general halfspace interface](EhrhartPoly/Geometry/HalfspaceReciprocity.lean).

**Effect.** The two main applications
satisfy the full-dimensional hypotheses already used in Lean.

## Scope of these differences

These findings do not change the advertised conclusions of Theorems
1.1–1.3 on positive parameters and ranks. They do not establish every
auxiliary result in the paper. In particular, the non-integrality claims,
most explicit examples and broader Ehrhart background remain outside the
principal release scope listed in [CORRESPONDENCE.md](CORRESPONDENCE.md).
