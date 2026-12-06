import EhrhartPoly.Analytic.Moments

noncomputable section
namespace EhrhartPoly
open MeasureTheory Set

@[fun_prop] theorem continuous_characteristicSp (N : ℕ) :
    Continuous (fun p : Analytic.Sp N × ℝ => characteristicSp p.1 p.2) := by
  unfold characteristicSp
  fun_prop

theorem characteristicSp_power_continuous (N q : ℕ) :
    Continuous (Function.uncurry (fun (g : Analytic.Sp N) (θ : ℝ) =>
      ‖characteristicSp g θ‖ ^ (2 * q))) :=
  (continuous_characteristicSp N).norm.pow _

theorem sp_inner_intervalIntegrable {N : ℕ} (g : Analytic.Sp N) (q : ℕ) :
    IntervalIntegrable (fun θ => ‖characteristicSp g θ‖ ^ (2 * q)) volume 0 (2 * Real.pi) :=
  ((characteristicSp_power_continuous N q).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem sp_inner_continuous (N q : ℕ) :
    Continuous (fun g : Analytic.Sp N =>
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖characteristicSp g θ‖ ^ (2 * q)) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (characteristicSp_power_continuous N q) 0 (2 * Real.pi))

theorem momSp_integrable (N k q : ℕ) :
    Integrable (fun g : Analytic.Sp N =>
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖characteristicSp g θ‖ ^ (2 * q)) ^ k) (Analytic.spHaar N) :=
  ((sp_inner_continuous N q).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end EhrhartPoly
