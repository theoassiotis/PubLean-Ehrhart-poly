import Moments.UnitCubes

namespace Moments
namespace Cubes
open Set MeasureTheory Filter Asymptotics
open scoped Pointwise
noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev Points (P : Set (ι → ℝ)) (t : ℝ) := {z : ι → ℤ // point z ∈ t • P}

 theorem volume_smul_real (P : Set (ι → ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    (volume (t • P)).toReal = t^(Fintype.card ι) * (volume P).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp

 theorem count_sandwich {P : Set (ι → ℝ)} {c : ι → ℝ} {C t : ℝ}
    (hP : Convex ℝ P) (hK : IsCompact P) (hC : 0 ≤ C) (ht : C ≤ t)
    (hb : Buffer P c C) [Finite (Points P t)] :
    (t-C)^(Fintype.card ι) * (volume P).toReal ≤ (Nat.card (Points P t):ℝ) ∧
    (Nat.card (Points P t):ℝ) ≤ (t+C)^(Fintype.card ι) * (volume P).toReal := by
  letI : Finite (↥{z : ι → ℤ | point z ∈ t • P}) := ‹Finite (Points P t)›
  have hl := measure_mono (μ := volume) (inner_subset_tiles hP hC ht hb)
  have hu := measure_mono (μ := volume) (tiles_subset_outer hP hC (hC.trans ht) hb)
  have hv : volume (tiles {z : ι → ℤ | point z ∈ t • P}) = (Nat.card (Points P t):ENNReal) :=
    tiles_volume _
  rw [show (fun x : ι → ℝ => x-C • c) = (fun x => x+(-(C • c))) by funext x; abel,
    measure_preimage_add_right, hv] at hl
  rw [measure_preimage_add_right, hv] at hu
  have hl' := ENNReal.toReal_mono (by simp : (Nat.card (Points P t):ENNReal) ≠ ⊤) hl
  have hu' := ENNReal.toReal_mono ((hK.smul (t+C)).measure_lt_top.ne) hu
  simpa only [ENNReal.toReal_natCast, volume_smul_real _ _ (sub_nonneg.mpr ht),
    volume_smul_real _ _ (by linarith : 0 ≤ t+C)] using And.intro hl' hu'

/-- A uniform bound for the two power errors in the volume sandwich. -/
 theorem power_error (d : ℕ) {t e C : ℝ} (hC : 0 ≤ C) (ht : C ≤ t) (he : |e| ≤ C) :
    |(t+e)^d-t^d| ≤ C*d*2^(d-1)*t^(d-1) := by
  have ht0 : 0 ≤ t := hC.trans ht
  have hm : max |t+e| |t| ≤ 2*t := by
    apply max_le
    · calc
        |t+e| ≤ |t|+|e| := abs_add_le _ _
        _ ≤ t+C := by rw [abs_of_nonneg ht0]; linarith
        _ ≤ 2*t := by linarith
    · rw [abs_of_nonneg ht0]; linarith
  calc
    _ ≤ |(t+e)-t| *d*max |t+e| |t| ^(d-1) := abs_pow_sub_pow_le _ _ _
    _ = |e| *d*max |t+e| |t| ^(d-1) := by congr 3; ring
    _ ≤ C*d*(2*t)^(d-1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

 theorem count_error_bound {P : Set (ι → ℝ)} {c : ι → ℝ} {C t : ℝ}
    (hP : Convex ℝ P) (hK : IsCompact P) (hC : 0 ≤ C) (ht : C ≤ t)
    (hb : Buffer P c C) [Finite (Points P t)] :
    |(Nat.card (Points P t):ℝ) - t^(Fintype.card ι)*(volume P).toReal| ≤
      ((volume P).toReal*C*(Fintype.card ι)*2^(Fintype.card ι-1))*t^(Fintype.card ι-1) := by
  let d := Fintype.card ι
  let V := (volume P).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hs := count_sandwich hP hK hC ht hb
  have hu := power_error d hC ht (show |C| ≤ C by rw [abs_of_nonneg hC])
  have hl := power_error d hC ht (show |-C| ≤ C by rw [abs_neg, abs_of_nonneg hC])
  rw [show t+(-C)=t-C by ring] at hl
  have hu' := le_trans (le_abs_self ((t+C)^d-t^d)) hu
  have hl' := le_trans (neg_le_abs ((t-C)^d-t^d)) hl
  apply abs_le.mpr
  constructor <;> dsimp [d,V] at * <;> nlinarith

/-- Quantitative lattice estimate for any compact convex body containing a ball.
The implicit constant may depend on the body, as required for fixed k and β. -/
 theorem lattice_isBigO_of_ball (P : Set (ι → ℝ)) (hP : Convex ℝ P) (hK : IsCompact P)
    (c : ι → ℝ) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall c r ⊆ P)
    (hfinite : ∀ N : ℕ, Finite (Points P N)) :
    (fun N : ℕ => (Nat.card (Points P N):ℝ)-(volume ((N:ℝ) • P)).toReal)
      =O[atTop] (fun N : ℕ => (N:ℝ)^(Fintype.card ι-1)) := by
  let C := r⁻¹
  have hC : 0 ≤ C := le_of_lt (inv_pos.mpr hr)
  have hb : Buffer P c C := buffer_of_ball hr hball
  apply IsBigO.of_bound ((volume P).toReal*C*(Fintype.card ι)*2^(Fintype.card ι-1))
  filter_upwards [eventually_ge_atTop (⌈C⌉₊)] with N hN
  have ht : C ≤ (N:ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hN)
  letI := hfinite N
  have he := count_error_bound hP hK hC ht hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (N:ℝ)^(Fintype.card ι-1) by positivity),
    volume_smul_real P N (by positivity)] using he

end
end Cubes
end Moments
