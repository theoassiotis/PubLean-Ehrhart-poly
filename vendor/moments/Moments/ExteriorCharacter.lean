import Moments.MatrixCharacters
import Moments.DeterminantExpansion

namespace Moments.PolynomialCharacters
open Matrix Finset TensorPower PermutationRepresentation
noncomputable section
variable {q r : ℕ}

/-- Principal minor of an arbitrary matrix, independent of any group structure. -/
def principalMatrixMinor (A : Matrix (Fin q) (Fin q) ℂ) (S : Finset (Fin q)) : ℂ :=
  (A.submatrix (fun a : S => a.val) (fun a : S => a.val)).det

/-- A tensor permutation followed by A has the Leibniz monomials on its diagonal. -/
theorem trace_permOp_tensorPow (τ : Equiv.Perm (Fin r)) (A : Matrix (Fin q) (Fin q) ℂ) :
    (permOp (copyPerm (Fin q) r) τ * tensorPow A).trace =
      ∑ f : Fin r → Fin q, ∏ j, A (f (τ j)) (f j) := by
  rw [permOp_apply,PEquiv.toMatrix_toPEquiv_mul]
  simp only [Matrix.trace,Matrix.diag_apply,submatrix_apply,TensorPower.tensorPow_apply]
  apply sum_congr rfl
  intro f hf
  have he : ((copyPerm (Fin q) r) τ).symm f = fun j => f (τ j) := by
    change ((copyPerm (Fin q) r) τ)⁻¹ f = _
    rw [← map_inv]
    funext j
    simp only [copyPerm_apply,inv_inv]
  change (∏ j, A (((copyPerm (Fin q) r) τ).symm f j) (f j)) = _
  rw [he]

/-- Antisymmetrization is exactly the determinant expansion on each configuration. -/
theorem exteriorCharacter_sum_maps (A : Matrix (Fin q) (Fin q) ℂ) :
    exteriorCharacter r A = (1/(r.factorial:ℂ)) *
      ∑ f : Fin r → Fin q, (A.submatrix f f).det := by
  rw [exteriorCharacter,antisym,map_sum,sum_mul,trace_sum]
  simp only [map_smul,groupAlgebraRep_single,one_smul,smul_mul_assoc,trace_smul,
    trace_permOp_tensorPow,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  rw [Matrix.det_apply',mul_sum]
  apply sum_congr rfl
  intro τ hτ
  simp only [submatrix_apply]
  ring

 theorem principalMinor_eq_of_image (A : Matrix (Fin q) (Fin q) ℂ) (f : Fin r → Fin q)
    (hf : Function.Injective f) (S : Finset (Fin q)) (hS : univ.image f=S) :
    (A.submatrix f f).det = principalMatrixMinor A S := by
  classical
  let e : Fin r ≃ S := Equiv.ofBijective (fun j => ⟨f j,by
    have h := mem_image_of_mem f (mem_univ j)
    rwa [hS] at h⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h),by
      intro b
      have hb : b.val∈univ.image f := by rw [hS]; exact b.property
      obtain ⟨j,hj,he⟩ := mem_image.mp hb
      exact ⟨j,Subtype.ext he⟩⟩
  have he : (A.submatrix (fun a : S => a.val) (fun a : S => a.val)).submatrix e e =
      A.submatrix f f := by ext i j; rfl
  rw [← he,det_submatrix_equiv_self]
  rfl

 theorem minor_zero_of_not_injective (A : Matrix (Fin q) (Fin q) ℂ) (f : Fin r → Fin q)
    (hf : ¬Function.Injective f) : (A.submatrix f f).det=0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i,j,hij,hn⟩ := hf
  exact det_zero_of_row_eq hn (by funext a; simp only [submatrix_apply,hij])

/-- Grouping configurations by image gives exactly r! copies of each principal minor. -/
theorem sum_principalMinors_maps (A : Matrix (Fin q) (Fin q) ℂ) :
    (∑ f : Fin r → Fin q, (A.submatrix f f).det) =
      (r.factorial:ℂ) * ∑ S ∈ powersetCard r (univ : Finset (Fin q)), principalMatrixMinor A S := by
  classical
  have hfilter : (∑ f : Fin r → Fin q, (A.submatrix f f).det) =
      ∑ f ∈ (univ : Finset (Fin r → Fin q)).filter Function.Injective, (A.submatrix f f).det := by
    symm
    apply sum_subset (filter_subset _ _)
    intro f hf hnf
    exact minor_zero_of_not_injective A f (by simpa only [mem_filter,mem_univ,true_and] using hnf)
  rw [hfilter,mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun f => univ.image f)
    (t := powersetCard r (univ : Finset (Fin q)))]
  · apply sum_congr rfl
    intro S hS
    have hcard : S.card=r := (mem_powersetCard.mp hS).2
    rw [filter_filter]
    have he : ∀ f∈univ.filter (fun f : Fin r → Fin q => Function.Injective f ∧ univ.image f=S),
        (A.submatrix f f).det=principalMatrixMinor A S := by
      intro f hf
      have hh := (mem_filter.mp hf).2
      exact principalMinor_eq_of_image A f hh.1 S hh.2
    rw [sum_congr rfl he,sum_const,card_injective_image_eq hcard,nsmul_eq_mul]
  · intro f hf
    rw [mem_powersetCard]
    exact ⟨subset_univ _,by
      rw [card_image_of_injective _ (mem_filter.mp hf).2]
      simp⟩

/-- The exterior character is the sum of principal minors of its degree, for all matrices. -/
theorem exteriorCharacter_eq_principalMinors (A : Matrix (Fin q) (Fin q) ℂ) :
    exteriorCharacter r A = ∑ S ∈ powersetCard r (univ : Finset (Fin q)), principalMatrixMinor A S := by
  rw [exteriorCharacter_sum_maps,sum_principalMinors_maps,one_div,
    inv_mul_cancel_left₀ (by exact_mod_cast r.factorial_ne_zero)]

end
end Moments.PolynomialCharacters
