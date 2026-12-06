import EhrhartPoly.Unitary.Schur.Patterns
import Mathlib.LinearAlgebra.Vandermonde

/-! # The ordinary descending Weyl denominator

The determinant uses descending exponents in its rows and the original node
order in its columns. Thus its pair factors are `x i - x j` for `i < j`.
The proof uses simultaneous reversal, so no untracked permutation sign occurs.
-/

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Schur
open Finset Matrix

/-- The Type-A denominator identity over an arbitrary commutative ring, including
colliding or zero nodes and rank zero. -/
theorem descending_vandermonde_det {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) :
    (Matrix.of (fun i j : Fin n => x j ^ (n - 1 - i.val))).det =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j) := by
  have he : Matrix.of (fun i j : Fin n => x j ^ (n - 1 - i.val)) =
      (Matrix.vandermonde (fun i => x i.rev)).transpose.submatrix
        Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, submatrix_apply, transpose_apply,
      Fin.revPerm_apply, Matrix.vandermonde_apply, Fin.rev_rev, Fin.val_rev]
    congr 1
    omega
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_transpose,
    Matrix.det_vandermonde]
  exact BaileyKeating.TypeC.prod_Ioi_rev (fun i j => x j - x i)

end EhrhartPoly.Unitary.Schur
