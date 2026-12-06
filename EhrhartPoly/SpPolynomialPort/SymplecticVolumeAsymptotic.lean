import EhrhartPoly.SpPolynomialPort.SourceVolumeScaling
import EhrhartPoly.SpPolynomialPort.SourceRegionLattice
import EhrhartPoly.SpPolynomialPort.ConvexLatticeEstimate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # The symplectic Haar moment has the source volume as its leading coefficient -/

noncomputable section
namespace BaileyKeating
open MeasureTheory Set Filter Asymptotics
open scoped Pointwise Topology
variable {k β : ℕ}

/-- The quantitative source asymptotic, with constants depending only on `k,beta`. -/
theorem momentSp_volume_error_bound (hk : 0<k) (hβ : 0<β) :
    ∃ B : ℝ, 0≤B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      |Analytic.momentSp N k β-sourceRegionVolume hk hβ*(N : ℝ)^((k*β)*(2*(k*β)+1)-k)| ≤
        B*(N : ℝ)^((k*β)*(2*(k*β)+1)-k-1) := by
  obtain ⟨ε, hε, hc⟩ := sourceInteriorPoint_cube hk hβ
  let d := (k*β)*(2*(k*β)+1)-k
  let B := sourceRegionVolume hk hβ*ε⁻¹*(d : ℝ)*2^(d-1)
  refine ⟨B, ?_, ⌈ε⁻¹⌉₊, ?_⟩
  · dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sourceRegionVolume_pos hk hβ).le
      (inv_nonneg.mpr hε.le)) (Nat.cast_nonneg d)) (by positivity)
  · intro N hN
    have hNr : ε⁻¹≤(N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
    have hregion : sourceRealRegion hk hβ (N : ℝ) =
        (N : ℝ) • sourceRealRegion hk hβ 1 := sourceRealRegion_nat_dilate hk hβ N
    letI : Finite {z : SourceFreeCell k β → ℤ // (fun i => (z i : ℝ)) ∈
        (N : ℝ) • sourceRealRegion hk hβ 1} := by
      rw [← hregion]
      exact sourceIntegerRegionPoints_finite hk hβ N
    have h := convex_lattice_count_error (convex_sourceRealRegion hk hβ 1)
      (isCompact_sourceRealRegion hk hβ 1) hε hNr hc
    rw [card_sourceFreeCell hk hβ, ← hregion] at h
    change |(Nat.card (SourceIntegerRegionPoints hk hβ N) : ℝ)-(N : ℝ)^d*sourceRegionVolume hk hβ| ≤
      B*(N : ℝ)^(d-1) at h
    rw [← momentSp_eq_sourceIntegerRegionPoints hk hβ N] at h
    change |Analytic.momentSp N k β-sourceRegionVolume hk hβ*(N : ℝ)^d| ≤ B*(N : ℝ)^(d-1)
    rw [mul_comm (sourceRegionVolume hk hβ) ((N : ℝ)^d)]
    exact h

/-- The `O_(k,beta)(N^(d-1))` remainder in the source's symplectic theorem. -/
theorem momentSp_volume_isBigO (hk : 0<k) (hβ : 0<β) :
    (fun N : ℕ => Analytic.momentSp N k β-
      sourceRegionVolume hk hβ*(N : ℝ)^((k*β)*(2*(k*β)+1)-k)) =O[atTop]
    (fun N : ℕ => (N : ℝ)^((k*β)*(2*(k*β)+1)-k-1)) := by
  obtain ⟨B, _, N₀, h⟩ := momentSp_volume_error_bound hk hβ
  apply Asymptotics.IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hp : (0 : ℝ) ≤ (N : ℝ)^((k*β)*(2*(k*β)+1)-k-1) := pow_nonneg (Nat.cast_nonneg N) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using h N hN

theorem sourceFreeDimension_pos (hk : 0<k) (hβ : 0<β) :
    0 < (k*β)*(2*(k*β)+1)-k := by
  have hq := Nat.le_mul_of_pos_right k hβ
  have hp := Nat.mul_pos hk hβ
  have hs := Nat.mul_pos hp hp
  apply Nat.sub_pos_of_lt
  nlinarith

theorem normalized_power_error {f A B N : ℝ} {d : ℕ} (hd : 0<d) (hN : 0<N)
    (h : |f-A*N^d| ≤ B*N^(d-1)) : |f/N^d-A| ≤ B/N := by
  have he : f/N^d-A=(f-A*N^d)/N^d := by field_simp
  rw [he, abs_div, abs_of_pos (pow_pos hN d)]
  calc
    _ ≤ (B*N^(d-1))/N^d := div_le_div_of_nonneg_right h (pow_nonneg hN.le _)
    _ = B/N := by
      rw [show N^d=N^(d-1)*N by rw [← pow_succ, Nat.sub_add_cancel hd]]
      field_simp

/-- The actual normalized Haar moment converges to the positive source volume. -/
theorem momentSp_normalized_tendsto (hk : 0<k) (hβ : 0<β) :
    Tendsto (fun N : ℕ => Analytic.momentSp N k β/(N : ℝ)^((k*β)*(2*(k*β)+1)-k))
      atTop (𝓝 (sourceRegionVolume hk hβ)) := by
  obtain ⟨B, _, N₀, h⟩ := momentSp_volume_error_bound hk hβ
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop B)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  rw [Real.norm_eq_abs]
  exact normalized_power_error (sourceFreeDimension_pos hk hβ)
    (Nat.cast_pos.mpr (by omega)) (h N (by omega))

/-- The leading coefficient is exactly the positive Euclidean volume. -/
theorem momentSp_isEquivalent_volume (hk : 0<k) (hβ : 0<β) :
    (fun N : ℕ => Analytic.momentSp N k β) ~[atTop]
    (fun N : ℕ => sourceRegionVolume hk hβ*(N : ℝ)^((k*β)*(2*(k*β)+1)-k)) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · change Tendsto (fun N : ℕ => Analytic.momentSp N k β /
      (sourceRegionVolume hk hβ * (N : ℝ)^((k*β)*(2*(k*β)+1)-k))) atTop (𝓝 1)
    have h := (momentSp_normalized_tendsto hk hβ).div_const (sourceRegionVolume hk hβ)
    simpa only [div_self (ne_of_gt (sourceRegionVolume_pos hk hβ)), div_div, mul_comm] using h
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact mul_ne_zero (ne_of_gt (sourceRegionVolume_pos hk hβ))
      (pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr (by omega) : (0 : ℝ)<(N : ℝ))))

end BaileyKeating
