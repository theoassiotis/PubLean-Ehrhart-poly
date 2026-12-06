import Moments.UnitaryMoments

/-!
Cauchy–Binet without choosing an order on intermediate subsets. Summing over
all maps repeats each nonzero minor once for every permutation of its indices.
This form is useful for tensor-power and exterior-character integration.
-/
namespace Moments.RectangularDeterminant
open Matrix Finset Equiv
noncomputable section
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
  [Fintype m]

/-- Multilinearity expands a rectangular product over all intermediate index maps. -/
theorem det_mul_expansion (A : Matrix n m R) (B : Matrix m n R) :
    (A*B).det = ∑ f : n → m, (A.submatrix id f).det * ∏ i, B (f i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, Fintype.piFinset_univ,
    mul_sum, submatrix_apply, id_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  rw [sum_mul]
  apply sum_congr rfl
  intro σ hσ
  rw [prod_mul_distrib]
  ring

/-- Precomposition by a permutation permutes the finite family of index maps. -/
def permuteMaps (σ : Perm n) : (n → m) ≃ (n → m) where
  toFun f := f ∘ σ
  invFun f := f ∘ (σ⁻¹ : Perm n)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

/-- Cauchy–Binet as a sum over maps: each subset minor occurs `card(Perm n)` times. -/
theorem cauchyBinet_maps (A : Matrix n m R) (B : Matrix m n R) :
    (∑ f : n → m, (A.submatrix id f).det * (B.submatrix f id).det) =
      (Fintype.card (Perm n):R) * (A*B).det := by
  classical
  simp_rw [det_apply' (B.submatrix _ _), mul_sum, submatrix_apply, id_eq]
  rw [sum_comm]
  have hσ (σ : Perm n) :
      (∑ f : n → m, (A.submatrix id f).det *
        ((Equiv.Perm.sign σ:R) * ∏ i, B (f (σ i)) i)) = (A*B).det := by
    rw [det_mul_expansion]
    apply Fintype.sum_equiv (permuteMaps σ)
    intro f
    change (A.submatrix id f).det * ((Equiv.Perm.sign σ:R) * ∏ i, B (f (σ i)) i) =
      (A.submatrix id (f ∘ σ)).det * ∏ i, B (f (σ i)) i
    have hd : (A.submatrix id (f ∘ σ)).det =
        (Equiv.Perm.sign σ:R) * (A.submatrix id f).det := by
      exact Matrix.det_permute' σ (A.submatrix id f)
    rw [hd]
    ring
  simp_rw [hσ,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype n] in
/-- The rectangular Gram matrix of distinct rows of a unitary matrix is the identity. -/
theorem unitary_row_gram {N : ℕ} (U : Analytic.Unitary N) (g : n → Fin N)
    (hg : Function.Injective g) :
    U.val.submatrix g id * (star U.val).submatrix id g = 1 := by
  rw [← Matrix.submatrix_mul _ _ g id g Function.bijective_id, U.property.2]
  exact Matrix.submatrix_one g hg

/-- Pointwise exterior-power normalization, with no integration hypothesis. -/
theorem unitary_minors_norm {N : ℕ} (U : Analytic.Unitary N) (g : n → Fin N)
    (hg : Function.Injective g) :
    (∑ f : n → Fin N, (U.val.submatrix g f).det * star (U.val.submatrix g f).det) =
      (Fintype.card (Perm n):ℂ) := by
  have h := cauchyBinet_maps (U.val.submatrix g id) ((star U.val).submatrix id g)
  rw [unitary_row_gram U g hg, det_one, mul_one] at h
  convert h using 1
  apply sum_congr rfl
  intro f hf
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]
  rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_submatrix]
  rfl

end
end Moments.RectangularDeterminant
