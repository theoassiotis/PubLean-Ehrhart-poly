import Moments.RectangularDeterminant

namespace Moments.Analytic
open Matrix MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section

/-- A Haar-integrable coefficient that changes sign under a left translate has mean zero.
The Bochner integral convention makes integrability unnecessary in this statement. -/
theorem integral_eq_zero_of_neg_translate {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f : G → ℂ)
    (hf : ∀ x, f (g*x) = -f x) : (∫ x, f x ∂μ) = 0 := by
  have h := integral_mul_left_eq_self f g (μ := μ)
  simp_rw [hf,integral_neg] at h
  have hh : (2:ℂ)*(∫ x, f x ∂μ)=0 := by linear_combination -h
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

/-- Flip the sign of a single row; this diagonal matrix is unitary. -/
def rowFlip {N : ℕ} (j : Fin N) : Unitary N :=
  ⟨diagonal (fun i => if i=j then (-1:ℂ) else 1), by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
    have hs : (diagonal (fun i => if i=j then (-1:ℂ) else 1))ᴴ =
        diagonal (fun i => if i=j then (-1:ℂ) else 1) := by
      ext a b
      simp [conjTranspose_apply,diagonal_apply]
      split_ifs <;> simp_all
    rw [hs,diagonal_mul_diagonal]
    ext a b
    by_cases hab : a=b
    · subst b; by_cases ha : a=j <;> simp [ha]
    · simp [hab]⟩

/-- Principal minors use the finite subset itself as the row/column index type. -/
def principalMinor {N : ℕ} (U : Unitary N) (S : Finset (Fin N)) : ℂ :=
  (U.val.submatrix (fun a : S => a.val) (fun a : S => a.val)).det

 theorem principalMinor_continuous (N : ℕ) (S : Finset (Fin N)) :
    Continuous (fun U : Unitary N => principalMinor U S) := by
  unfold principalMinor
  fun_prop

 theorem principalMinor_rowFlip {N : ℕ} (U : Unitary N) (S : Finset (Fin N)) (j : Fin N) :
    principalMinor (rowFlip j*U) S = (if j∈S then (-1:ℂ) else 1)*principalMinor U S := by
  classical
  have he : ((rowFlip j*U).val.submatrix (fun a : S => a.val) (fun a : S => a.val)) =
      (diagonal (fun a : S => if a.val=j then (-1:ℂ) else 1)) *
        (U.val.submatrix (fun a : S => a.val) (fun a : S => a.val)) := by
    ext a b
    simp [rowFlip,submatrix_apply,diagonal_mul]
  unfold principalMinor
  rw [he,det_mul,det_diagonal]
  congr 1
  by_cases hj : j∈S
  · rw [if_pos hj]
    let a : S := ⟨j,hj⟩
    rw [prod_eq_single a]
    · simp [a]
    · intro b hb hba
      have hn : b.val≠j := by intro h; apply hba; exact Subtype.ext h
      simp [hn]
    · simp
  · rw [if_neg hj]
    apply prod_eq_one
    intro a ha
    have hn : a.val≠j := by intro h; exact hj (h ▸ a.property)
    simp [hn]

/-- Distinct principal minors are orthogonal for Haar probability on U(N). -/
theorem integral_principalMinor_orthogonal {N : ℕ} (S T : Finset (Fin N)) (hST : S≠T) :
    (∫ U : Unitary N, principalMinor U S * conj (principalMinor U T) ∂unitaryHaar N) = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin N, ¬(j∈S ↔ j∈T) := by
    by_contra h
    push_neg at h
    exact hST (Finset.ext h)
  apply integral_eq_zero_of_neg_translate (unitaryHaar N) (rowFlip j)
  intro U
  rw [principalMinor_rowFlip,principalMinor_rowFlip]
  by_cases hs : j∈S <;> by_cases ht : j∈T <;> simp_all

end
end Moments.Analytic
