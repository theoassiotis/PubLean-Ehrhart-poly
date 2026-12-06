# Paper-to-Lean correspondence

Source: [arXiv:2111.07879v2](https://arxiv.org/abs/2111.07879v2),
20 April 2023. The principal statements use positive natural parameters `k,q`
and positive natural ranks `N`.

[CORRECTIONS.md](CORRECTIONS.md) records the proof corrections, additional
source findings for this version of the paper.

| Paper result | Lean declaration | Mathematical content |
|---|---|---|
| Theorem 1.1, p. 2 | `EhrhartPoly.unitaryMoMPolynomial_existsUnique`, `EhrhartPoly.symplecticMoMPolynomial_existsUnique` | Unique complex polynomial witnesses and the printed exact degrees. |
| Theorem 1.2, p. 4 | `EhrhartPoly.unitary_theorem12` | The complete integer-root classification and complex reflection for every polynomial interpolating the unitary moments. |
| Theorem 1.3, p. 4 | `EhrhartPoly.symplectic_theorem13` | The corresponding integer-root classification and complex reflection for the symplectic moments. |
| Theorems 1.1–1.3 | `EhrhartPoly.mainResults : EhrhartPoly.Draft.MainResults` | The combined existence and structural results, without an unproved polynomiality or reciprocity premise. |

The comparator restates these results as
`EhrhartPoly.Comparator.theorem1_1`, `theorem1_2` and `theorem1_3`.
The latter two require only the interpolation property; Theorem 1.1 supplies
the witnesses. Uniqueness follows from equality at infinitely many ranks.

## Conventions

`U(N)` uses matrices indexed by `Fin N`. `Sp(2N)` uses
`Fin N ⊕ Fin N`. Both measures are probability Haar measures. The normalized
angular average of the `2q`-th power of the characteristic-polynomial norm
is raised to `k` before integration over the group. Lattice counts are proved
equal to these integrals and are not substituted into their definitions.

The unitary degree is `k²q² − (k−1)` and the symplectic degree is
`kq(2kq+1) − k`. Natural subtraction agrees with the printed expressions
for the positive parameter range. Reflections hold at complex arguments.
The integer-root equivalences make no multiplicity claim.

## Proof structure

The proofs identify the Haar moments with constrained Gelfand–Tsetlin counts,
establish polynomiality, and apply lattice reciprocity to the associated
regions. The unitary polynomial-existence proof uses ordinary tableau
branching, a cleared rectangular bialternant, finite collision jets,
coefficient-tail estimates and positive Ehrhart quasipolynomial collapse.
It supplies a replacement for the printed fixed-content argument.
The symplectic polynomial and asymptotic inputs are included as source
modules in this repository. Analytic model transfers and coefficient
conventions have explicit Lean proofs.

The symplectic proof uses the corrected shift for Proposition 4.2,
equations (19)–(20): with `m = kq`, the shift in row `j`, column `i` is
`δ(m,j,i) = 2m + 2 − 2i − |2m − j|`. The absolute value is centred at
row `2m`. `EhrhartPoly.Symplectic.ShiftBalance` proves the row-sum and
balance identities, and `PatternsAndShift` supplies the pattern interface.
This is a correction to the printed proof formula, not a restriction of the
three principal conclusions.

## Coverage limits

The comparator endpoints are the three principal theorems. Supporting
bijections, polytope results and reciprocity lemmas enter their proof
dependencies but are not separate comparator endpoints.

General Ehrhart background beyond the cases used here, the nonintegrality
claims in Propositions 2.20, 2.22 and 2.32, most explicit examples, and the
extensions in the remarks are outside the advertised principal scope.
The comparator statements exclude rank-zero supplements, root multiplicities,
noninteger-root classification and the proposed orthogonal extension.

## Trusted definitions

The challenge imports `EhrhartPoly.Analytic.Moments` and Mathlib's polynomial
root interface. The analytic import supplies the actual normalized unitary
and symplectic moment definitions and their instances. Its unitary companion
imports include preparatory counting lemmas. The challenge does not import
the production modules proving the principal results. There are no
definition holes and no substantive unproved external hypotheses in the
three comparator statements.
