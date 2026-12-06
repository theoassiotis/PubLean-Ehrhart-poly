import Moments.MinorNormValue

namespace Moments.RectangularDeterminant
open Matrix Finset Equiv
noncomputable section
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Replacing the rows outside S by identity rows leaves the principal S-minor. -/
theorem det_piecewise_one (A : Matrix n n R) (S : Finset n) :
    Matrix.det (S.piecewise A (1 : Matrix n n R)) =
      (A.submatrix (fun a : S => a.val) (fun a : S => a.val)).det := by
  classical
  let e := Equiv.sumCompl (fun i : n => i∈S)
  have he : Matrix.submatrix (S.piecewise A (1 : Matrix n n R)) e e =
      fromBlocks
        (A.submatrix (fun a : S => a.val) (fun a : S => a.val))
        (A.submatrix (fun a : S => a.val) (fun a : {i // i∉S} => a.val))
        (0 : Matrix {i // i∉S} S R) (1 : Matrix {i // i∉S} {i // i∉S} R) := by
    ext a b
    cases a with
    | inl a => cases b with
      | inl b => simp [e,submatrix_apply,Finset.piecewise, a.property]
      | inr b => simp [e,submatrix_apply,Finset.piecewise, a.property]
    | inr a => cases b with
      | inl b =>
        have hab : a.val≠b.val := by intro h; exact a.property (h ▸ b.property)
        simp [e,submatrix_apply,Finset.piecewise,a.property,hab]
      | inr b =>
        simp [e,submatrix_apply,Finset.piecewise,a.property,Matrix.one_apply,Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₂₁,det_one,mul_one]

/-- The secular polynomial as the sum of all principal minors. -/
theorem det_add_one (A : Matrix n n R) :
    (A+1).det = ∑ S : Finset n,
      (A.submatrix (fun a : S => a.val) (fun a : S => a.val)).det := by
  have h := (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap.map_add_univ
    A (1 : Matrix n n R)
  change (A+1).det = ∑ S : Finset n, Matrix.det (S.piecewise A (1 : Matrix n n R)) at h
  simpa only [det_piecewise_one] using h

/-- Exact characteristic-polynomial expansion; the empty principal minor is one. -/
theorem det_one_sub_smul (A : Matrix n n R) (z : R) :
    (1-z • A).det = ∑ S : Finset n, (-z)^S.card *
      (A.submatrix (fun a : S => a.val) (fun a : S => a.val)).det := by
  have h := det_add_one ((-z) • A)
  rw [show (-z) • A+1=1-z • A by simp only [neg_smul,sub_eq_add_neg,add_comm]] at h
  rw [h]
  apply sum_congr rfl
  intro S hS
  change ((-z) • (A.submatrix (fun a : S => a.val) (fun a : S => a.val))).det = _
  rw [det_smul,Fintype.card_coe]

end
end Moments.RectangularDeterminant
