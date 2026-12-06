import EhrhartPoly.Unitary.Schur.WeylGT
import EhrhartPoly.Unitary.Schur.Denominator
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Schur
open Finset Matrix MvPolynomial

/-- Universal polynomial form of the actual rectangular tableau bialternant. -/
theorem tableau_polynomial_bialternant (m N : ℕ) :
    (Matrix.of (fun i j : Fin (2 * m) =>
      (X j : MvPolynomial (Fin (2 * m)) ℤ) ^ (2 * m - 1 - i.val))).det *
        (∑ T : Moments.Tableaux.Rect m N,
          ∏ q : Fin m × Fin N, (X (T.entry q.1 q.2) : MvPolynomial (Fin (2 * m)) ℤ)) =
      (Matrix.of (fun i j : Fin (2 * m) =>
        (X j : MvPolynomial (Fin (2 * m)) ℤ) ^
          ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  let A := MvPolynomial (Fin (2 * m)) ℤ
  let F := FractionRing A
  let f : A →+* F := algebraMap A F
  let u : Fin (2 * m) → Fˣ := fun i => Units.mk0 (f (X i)) (by
    apply (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr
    exact X_ne_zero i)
  apply IsFractionRing.injective A F
  have h := tableau_sum_bialternant m N u
  simpa only [map_mul, map_sum, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map, Function.comp_def, Matrix.of_apply, map_pow, u, Units.val_mk0, f] using h

/-- Division-free identity for the literal source tableau sum, over arbitrary
commutative rings and with no restrictions on the nodes. -/
theorem tableau_sum_bialternant_allRings {R : Type*} [CommRing R] (m N : ℕ)
    (x : Fin (2 * m) → R) :
    (Matrix.of (fun i j : Fin (2 * m) => x j ^ (2 * m - 1 - i.val))).det *
        (∑ T : Moments.Tableaux.Rect m N,
          ∏ q : Fin m × Fin N, x (T.entry q.1 q.2)) =
      (Matrix.of (fun i j : Fin (2 * m) =>
        x j ^ ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x)
    (tableau_polynomial_bialternant m N)
  simpa only [map_mul, map_sum, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map, Function.comp_def, Matrix.of_apply, map_pow, MvPolynomial.eval₂Hom_X'] using h

/-- The same cleared identity with the exact product denominator used in
collision calculations. The order `i < j` gives the factor `x i - x j`. -/
theorem tableau_sum_vandermonde_allRings {R : Type*} [CommRing R] (m N : ℕ)
    (x : Fin (2 * m) → R) :
    (∏ i : Fin (2 * m), ∏ j ∈ Ioi i, (x i - x j)) *
        (∑ T : Moments.Tableaux.Rect m N,
          ∏ q : Fin m × Fin N, x (T.entry q.1 q.2)) =
      (Matrix.of (fun i j : Fin (2 * m) =>
        x j ^ ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  rw [← descending_vandermonde_det]
  exact tableau_sum_bialternant_allRings m N x

theorem rectSchur_bialternant_allNodes (m N : ℕ) (x : Fin (2 * m) → ℂ) :
    (∏ i : Fin (2 * m), ∏ j ∈ Ioi i, (x i - x j)) *
        Moments.Tableaux.rectSchur m N x =
      (Matrix.of (fun i j : Fin (2 * m) =>
        x j ^ ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  exact tableau_sum_vandermonde_allRings m N x

end EhrhartPoly.Unitary.Schur
