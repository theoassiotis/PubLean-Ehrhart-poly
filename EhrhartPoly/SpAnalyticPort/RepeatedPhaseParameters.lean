import EhrhartPoly.SpAnalyticPort.SymplecticHaarCharacterIdentity
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The source's repeated inverse-pair phase parameters with exact block indices -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

theorem phase_ne_zero (θ : Angle) : phase θ ≠ 0 := by
  intro h
  have hn := norm_phase θ
  rw [h, norm_zero] at hn
  norm_num at hn

def phaseUnits (θ : Angle) : ℂˣ := Units.mk0 (phase θ) (phase_ne_zero θ)

@[simp] theorem coe_phaseUnits (θ : Angle) : (phaseUnits θ : ℂ) = phase θ := rfl

theorem phase_neg (θ : Angle) : phase (-θ) = star (phase θ) := by
  simpa only [phase, fourier_apply, one_zsmul, neg_one_zsmul, starRingEnd_apply] using
    (fourier_neg (n := 1) (x := θ))

theorem phase_mul_neg (θ : Angle) : phase θ * phase (-θ) = 1 := by
  rw [phase_neg]
  simpa only [norm_phase, one_pow, Complex.ofReal_one, starRingEnd_apply] using Complex.mul_conj' (phase θ)

theorem characteristic_eq_phase_neg {N : ℕ} (g : Sp N) (θ : Angle) :
    characteristic g θ = charDet g (phase (-θ)) := by
  rw [phase_neg]
  rfl

theorem phase_neg_zpow (n : ℤ) (θ : Angle) : phase (-θ)^n = fourier (-n) θ := by
  rw [phase_zpow]
  simp only [fourier_apply, smul_neg, neg_smul]

/-- Lexicographic `(angle, sign, repetition)` index, preserving the printed phase blocks. -/
def phaseBlockEquiv (k β : ℕ) : (Fin k × Fin 2) × Fin β ≃ Fin (2*(k*β)) :=
  ((Equiv.prodCongr (finProdFinEquiv : Fin k × Fin 2 ≃ Fin (k*2)) (Equiv.refl (Fin β))).trans
    (finProdFinEquiv : Fin (k*2) × Fin β ≃ Fin ((k*2)*β))).trans (finCongr (by ring))

@[simp] theorem phaseBlockEquiv_val (k β : ℕ) (i : Fin k) (s : Fin 2) (t : Fin β) :
    (phaseBlockEquiv k β ((i,s),t)).val = (2*i.val+s.val)*β+t.val := by
  change t.val+β*(s.val+2*i.val) = _
  ring

def repeatedPhaseParameters {k : ℕ} (β : ℕ) (θ : Fin k → Angle) : Fin (2*(k*β)) → ℂˣ :=
  fun j => let p := (phaseBlockEquiv k β).symm j
    if p.1.2 = 0 then phaseUnits (-(θ p.1.1)) else phaseUnits (θ p.1.1)

@[simp] theorem repeatedPhaseParameters_apply {k : ℕ} (β : ℕ) (θ : Fin k → Angle)
    (i : Fin k) (s : Fin 2) (t : Fin β) :
    repeatedPhaseParameters β θ (phaseBlockEquiv k β ((i,s),t)) =
      if s = 0 then phaseUnits (-(θ i)) else phaseUnits (θ i) := by
  simp only [repeatedPhaseParameters, Equiv.symm_apply_apply]

theorem phase_neg_mul (θ : Angle) : phase (-θ) * phase θ = 1 := by
  rw [mul_comm, phase_mul_neg]

theorem prod_phaseBlock {A : Type*} [CommMonoid A] (k β : ℕ) (f : Fin (2*(k*β)) → A) :
    (∏ j, f j) = ∏ i : Fin k, ∏ s : Fin 2, ∏ t : Fin β, f (phaseBlockEquiv k β ((i,s),t)) := by
  rw [← Equiv.prod_comp (phaseBlockEquiv k β) f]
  simp only [Fintype.prod_prod_type]

theorem prod_repeatedPhaseParameters {k : ℕ} (β : ℕ) (θ : Fin k → Angle) :
    (∏ j, (repeatedPhaseParameters β θ j : ℂ)) = 1 := by
  rw [prod_phaseBlock]
  simp only [repeatedPhaseParameters_apply]
  apply Finset.prod_eq_one
  intro i _
  simp [Fin.prod_univ_two, ← mul_pow, phase_neg_mul]

theorem prod_charDet_repeatedPhaseParameters {N k : ℕ} (β : ℕ) (θ : Fin k → Angle) (g : Sp N) :
    (∏ j, charDet g (repeatedPhaseParameters β θ j : ℂ)) = jointCharacteristicProduct β g θ := by
  rw [prod_phaseBlock]
  simp only [repeatedPhaseParameters_apply]
  unfold jointCharacteristicProduct
  apply Finset.prod_congr rfl
  intro i _
  have hneg : charDet g (phase (-(θ i))) = characteristic g (θ i) :=
    (characteristic_eq_phase_neg g (θ i)).symm
  have hpos : charDet g (phase (θ i)) = characteristic g (-(θ i)) := by
    rw [characteristic_eq_phase_neg, neg_neg]
  simp [Fin.prod_univ_two, hneg, hpos]

end BaileyKeating.Analytic
