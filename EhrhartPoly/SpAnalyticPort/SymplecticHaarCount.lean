import EhrhartPoly.SpAnalyticPort.RepeatedPhaseParameters

/-! # The full symplectic Haar moment and the literal source array count -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

theorem repeatedPhase_monomial {N k β : ℕ} (p : RectSp N k β) (θ : Fin k → Angle) :
    (∏ j, (repeatedPhaseParameters β θ j : ℂ)^weight p.val (j.val+1)) = patternPhase p θ := by
  rw [prod_phaseBlock, patternPhase_eq_weightProduct]
  apply Finset.prod_congr rfl
  intro i _
  have h0 (t : Fin β) :
      (repeatedPhaseParameters β θ (phaseBlockEquiv k β ((i,0),t)) : ℂ) ^
        weight p.val ((phaseBlockEquiv k β ((i,0),t)).val+1) =
      fourier (-weight p.val (2*i.val*β+t.val+1)) (θ i) := by
    simp only [repeatedPhaseParameters_apply, ite_true, coe_phaseUnits, phase_neg_zpow,
      phaseBlockEquiv_val, Fin.val_zero, add_zero]
  have h1 (t : Fin β) :
      (repeatedPhaseParameters β θ (phaseBlockEquiv k β ((i,1),t)) : ℂ) ^
        weight p.val ((phaseBlockEquiv k β ((i,1),t)).val+1) =
      fourier (weight p.val ((2*i.val+1)*β+t.val+1)) (θ i) := by
    simp [phase_zpow]
  rw [Fin.prod_univ_two]
  simp_rw [h0, h1]
  congr 1
  · exact Fin.prod_univ_eq_prod_range (fun t => fourier (-weight p.val (2*i.val*β+t+1)) (θ i)) β
  · exact Fin.prod_univ_eq_prod_range (fun t => fourier (weight p.val ((2*i.val+1)*β+t+1)) (θ i)) β

theorem rectangularSymplecticSchur_repeatedPhases (N k β : ℕ) (θ : Fin k → Angle) :
    rectangularSymplecticSchur N (2*(k*β)) (repeatedPhaseParameters β θ) =
      patternGenerating N k β θ := by
  unfold rectangularSymplecticSchur patternGenerating
  apply Finset.sum_congr rfl
  intro p _
  exact repeatedPhase_monomial p θ

/-- The previously separate analytic and finite generating functions agree pointwise. -/
theorem jointHaarGenerating_eq_patternGenerating (N k β : ℕ) (θ : Fin k → Angle) :
    jointHaarGenerating N k β θ = patternGenerating N k β θ := by
  have h : jointHaarGenerating N k β θ = averageCharacteristicProduct N (2*(k*β))
      (fun j => (repeatedPhaseParameters β θ j : ℂ)) := by
    unfold jointHaarGenerating averageCharacteristicProduct
    simp only [prod_charDet_repeatedPhaseParameters]
  rw [h, averageCharacteristicProduct_eq_rectangle, prod_repeatedPhaseParameters,
    one_pow, one_mul, rectangularSymplecticSchur_repeatedPhases]

/-- The original normalized Haar moment is the source's full constrained GT count. -/
theorem momentSp_complex_eq_gt_count (N k β : ℕ) :
    (momentSp N k β : ℂ) = (Nat.card (GTSp N k β) : ℂ) := by
  rw [momentSp_eq_jointHaar]
  simp_rw [jointHaarGenerating_eq_patternGenerating]
  exact integral_patternGenerating N k β

/-- The actual symplectic Haar moment is the literal printed integer-array count. -/
theorem momentSp_complex_eq_printed_count (N k β : ℕ) :
    (momentSp N k β : ℂ) = (Nat.card (PrintedISp N k β) : ℂ) := by
  rw [momentSp_eq_jointHaar]
  simp_rw [jointHaarGenerating_eq_patternGenerating]
  exact integral_patternGenerating_arrays N k β

/-- Proposition 4.2, with the real-valued moment from the paper's original definition. -/
theorem momentSp_eq_printed_count (N k β : ℕ) :
    momentSp N k β = (Nat.card (PrintedISp N k β) : ℝ) := by
  exact_mod_cast momentSp_complex_eq_printed_count N k β

end BaileyKeating.Analytic
