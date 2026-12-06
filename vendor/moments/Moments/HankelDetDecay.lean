import Moments.HankelMomentDecay
import Moments.SliceDensityFourier

namespace Moments.Hankel
open Finset
noncomputable section

 theorem norm_det_le_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (hB : 0≤B) (hA : ∀ i j, ‖A i j‖≤B) :
    ‖A.det‖≤(n.factorial:ℝ)*B^n := by
  classical
  rw [DeterminantIntegration.det_columns_general]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((σ.sign:ℤ):ℂ)*∏ i,A i (σ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B^n := by
      apply sum_le_sum
      intro σ hσ
      have hs : ‖((σ.sign:ℤ):ℂ)‖=1 := by
        rcases Int.units_eq_one_or σ.sign with hs|hs <;> simp [hs]
      rw [norm_mul,hs,one_mul,norm_prod]
      calc
        _ ≤ ∏ _i : Fin n,B  := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i (σ i))
        _ = B^n := by simp
    _ = _ := by simp [Fintype.card_perm]

 def determinantDecayConstant (n : ℕ) : ℝ :=
   (n.factorial:ℝ)*(decayConstant (2*n):ℝ)^n

 theorem hankelDet_decay (n : ℕ) (t : ℂ) (ht : 1≤‖t‖)
    (he : ‖Complex.exp (-t)‖≤1) :
    ‖hankelDet n t‖≤determinantDecayConstant n/‖t‖^n := by
  have hb : ∀ i j : Fin n, ‖laplaceMoment (i.val+j.val) t‖≤(decayConstant (2*n):ℝ)/‖t‖ := by
    intro i j
    refine (laplaceMoment_decay _ t ht he).trans ?_
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact_mod_cast decayConstant_monotone (show i.val+j.val≤2*n by omega)
  have h := norm_det_le_entry_bound (fun i j : Fin n => laplaceMoment (i.val+j.val) t)
    ((decayConstant (2*n):ℝ)/‖t‖) (by positivity) hb
  simpa only [hankelDet,determinantDecayConstant,div_pow,mul_div_assoc] using h

 theorem hankelDet_fourier_decay {n : ℕ} (hn : 2≤n) (u : ℝ) (hu : 1≤|u|) :
    ‖hankelDet n (Slices.fourierParameter u)‖≤determinantDecayConstant n/|u|^2 := by
  have hpi : 1≤2*Real.pi := by linarith [Real.two_le_pi]
  have ht : |u|≤‖Slices.fourierParameter u‖ := by
    rw [Slices.norm_fourierParameter]
    nlinarith [abs_nonneg u]
  have htn : |u|^2≤‖Slices.fourierParameter u‖^n :=
    (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans
      (pow_le_pow_right₀ (hu.trans ht) hn)
  refine (hankelDet_decay n _ (hu.trans ht)
    (by rw [Slices.norm_exp_neg_fourierParameter])).trans ?_
  apply div_le_div_of_nonneg_left (by unfold determinantDecayConstant; positivity) ?_ htn
  positivity

end
end Moments.Hankel
