import Moments.HankelDetDecay
import Moments.HankelDerivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Moments.Hankel
open Set MeasureTheory
noncomputable section

 theorem hankelDet_continuous (n : ℕ) : Continuous (hankelDet n) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_iff_continuousAt.mpr (fun t => (laplaceMoment_hasDerivAt _ t).continuousAt)

 theorem fourierParameter_continuous : Continuous Slices.fourierParameter := by
  unfold Slices.fourierParameter
  fun_prop

/-- A continuous function with square-decaying tails is genuinely Bochner
integrable; this avoids treating the delta/Fourier notation as a hypothesis. -/
theorem integrable_of_square_decay (f : ℝ → ℂ) (hf : Continuous f)
    (K : ℝ) (hK : 0≤K) (htail : ∀ u, 1≤|u| → ‖f u‖≤K/|u|^2) : Integrable f := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hf.norm).bddAbove
  let T := |B|+K
  have hT : 0≤T := add_nonneg (abs_nonneg _) hK
  have hdom (u : ℝ) : ‖f u‖≤(2*T)*(1+u^2)⁻¹ := by
    have hpos : 0<1+u^2 := by positivity
    rw [← div_eq_mul_inv,le_div_iff₀ hpos]
    by_cases hu : |u|≤1
    · have hb : ‖f u‖≤B := hB ⟨u,abs_le.mp hu,rfl⟩
      have hbT : B≤T := (le_abs_self B).trans (le_add_of_nonneg_right hK)
      have hu2 : u^2≤1 := by nlinarith [sq_abs u,abs_nonneg u]
      nlinarith [norm_nonneg (f u)]
    · have hu1 : 1≤|u| := le_of_lt (lt_of_not_ge hu)
      have hu2 : 1≤|u|^2 := one_le_pow₀ hu1
      have hbound := (le_div_iff₀ (by positivity : 0 < |u|^2)).mp (htail u hu1)
      have hn : ‖f u‖≤K := by nlinarith [norm_nonneg (f u)]
      have heq : |u|^2=u^2 := sq_abs u
      dsimp [T]
      nlinarith [abs_nonneg B]
  refine ((integrable_inv_one_add_sq.const_mul (2*T))).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hdom

 theorem hankelDet_fourier_integrable {n : ℕ} (hn : 2≤n) :
    Integrable (fun u : ℝ => hankelDet n (Slices.fourierParameter u)) := by
  apply integrable_of_square_decay _ ((hankelDet_continuous n).comp fourierParameter_continuous)
    (determinantDecayConstant n) (by unfold determinantDecayConstant; positivity)
  exact fun u hu => hankelDet_fourier_decay hn u hu

end
end Moments.Hankel
