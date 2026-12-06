import Moments.DeterminantExpansion
import Mathlib.Data.Fintype.Powerset

namespace Moments.Analytic
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

/-- The complete Haar scalar product of principal minors. -/
theorem integral_principalMinor_pair {N : ℕ} (S T : Finset (Fin N)) :
    (∫ U : Unitary N, principalMinor U S * star (principalMinor U T) ∂unitaryHaar N) =
      if S=T then 1/(N.choose S.card:ℂ) else 0 := by
  classical
  by_cases h : S=T
  · subst T
    rw [if_pos rfl]
    exact integral_minorSquare_eq (fun a : S => a.val) Subtype.val_injective |>.trans (by simp)
  · rw [if_neg h]
    exact integral_principalMinor_orthogonal S T h

/-- There are exactly binomial(N,p) subsets of each size p. -/
theorem sum_reciprocal_choose (N : ℕ) :
    (∑ S : Finset (Fin N), 1/(N.choose S.card:ℂ)) = (N+1:ℕ) := by
  classical
  let g : Finset (Fin N) → Fin (N+1) := fun S => ⟨S.card, by
    have h := Finset.card_le_univ S
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le h⟩
  have hg (p : Fin (N+1)) : (univ.filter (fun S : Finset (Fin N) => g S=p)).card = N.choose p.val := by
    rw [← Fintype.card_subtype]
    let e : {S : Finset (Fin N) // g S=p} ≃ {S : Finset (Fin N) // S.card=p.val} :=
      Equiv.subtypeEquivRight (fun S => Fin.ext_iff)
    rw [Fintype.card_congr e,Fintype.card_finset_len,Fintype.card_fin]
  have hsum := Finset.sum_fiberwise' univ g (fun p : Fin (N+1) => 1/(N.choose p.val:ℂ))
  change (∑ S : Finset (Fin N), 1/(N.choose (g S).val:ℂ)) = _
  rw [← hsum]
  calc
    (∑ p : Fin (N+1), ∑ S ∈ univ.filter (fun S => g S=p), 1/(N.choose p.val:ℂ)) =
        ∑ _p : Fin (N+1), (1:ℂ) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_const,nsmul_eq_mul,hg]
      have hpos := Nat.choose_pos (Nat.le_of_lt_succ p.isLt)
      have hn : (N.choose p.val:ℂ)≠0 := by exact_mod_cast hpos.ne'
      exact mul_one_div_cancel hn
    _ = _ := by simp

/-- The first characteristic-polynomial moment, proved from actual Haar invariance. -/
theorem integral_characteristic_sqnorm (N : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    (∫ U : Unitary N, ‖(1-z • U.val).det‖^2 ∂unitaryHaar N) = (N+1:ℕ) := by
  classical
  let a : Finset (Fin N) → ℂ := fun S => (-z)^S.card
  have hdet (U : Unitary N) : (1-z • U.val).det = ∑ S, a S * principalMinor U S :=
    RectangularDeterminant.det_one_sub_smul U.val z
  have hterm (U : Unitary N) : ((‖(1-z • U.val).det‖^2:ℝ):ℂ) =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a S*star (a T))*(principalMinor U S*star (principalMinor U T)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',hdet]
    simp only [map_sum,map_mul,sum_mul,mul_sum,starRingEnd_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T hT
    ring
  have hi (S T : Finset (Fin N)) : Integrable (fun U : Unitary N =>
      (a S*star (a T))*(principalMinor U S*star (principalMinor U T))) (unitaryHaar N) :=
    (continuous_const.mul ((principalMinor_continuous N S).mul
      (principalMinor_continuous N T).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hterm]
  rw [integral_finsetSum]
  · calc
      (∑ S : Finset (Fin N), ∫ U : Unitary N,
          ∑ T : Finset (Fin N), (a S*star (a T))*(principalMinor U S*star (principalMinor U T))
          ∂unitaryHaar N) = ∑ S : Finset (Fin N), 1/(N.choose S.card:ℂ) := by
        apply sum_congr rfl
        intro S hS
        rw [integral_finsetSum _ (fun T hT => hi S T)]
        simp_rw [integral_const_mul,integral_principalMinor_pair,mul_ite,mul_zero]
        rw [Finset.sum_ite_eq,if_pos (mem_univ S)]
        have ha : a S*star (a S) = 1 := by
          simpa only [a,norm_pow,norm_neg,hz,one_pow,Complex.ofReal_one,starRingEnd_apply] using Complex.mul_conj' (a S)
        rw [ha,one_mul]
      _ = _ := by rw [sum_reciprocal_choose]; simp
  · intro S hS
    exact integrable_finsetSum _ (fun T hT => hi S T)

end
end Moments.Analytic
