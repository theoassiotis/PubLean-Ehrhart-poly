import EhrhartPoly.SpPolynomialPort.ConvexTileSandwich
import Mathlib.Analysis.Asymptotics.Defs

/-! # A quantitative lattice count for a convex body containing a coordinate cube -/

noncomputable section
namespace BaileyKeating
open MeasureTheory Set
open scoped Pointwise
variable {ι : Type*} [Fintype ι]

theorem lattice_count_sandwich {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hcompact : IsCompact K)
    {p : ι → ℝ} {ε N : ℝ} (hε : 0<ε) (hN : ε⁻¹≤N)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K)
    [Finite {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K}] :
    (N-ε⁻¹)^(Fintype.card ι)*(volume K).toReal ≤
      (Nat.card {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K} : ℝ) ∧
    (Nat.card {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K} : ℝ) ≤
      (N+ε⁻¹)^(Fintype.card ι)*(volume K).toReal := by
  have hN0 : 0≤N := (inv_nonneg.mpr hε.le).trans hN
  have hfinite : volume (integerTiles (N • K)) ≠ ⊤ := by
    rw [volume_integerTiles]
    exact ENNReal.natCast_ne_top _
  have houter : volume (shiftedDilate K (N+ε⁻¹) (-ε⁻¹ • p)) ≠ ⊤ := by
    exact (hcompact.image (show Continuous
      (fun v : ι → ℝ => (N + ε⁻¹) • v + (-ε⁻¹ • p)) from by fun_prop)).measure_ne_top
  have hl := ENNReal.toReal_mono hfinite (measure_mono (integerTiles_inner hK hε hN hc))
  have hu := ENNReal.toReal_mono houter (measure_mono (integerTiles_outer hK hε hN0 hc))
  rw [realVolume_shiftedDilate K _ (sub_nonneg.mpr hN), volume_integerTiles] at hl
  rw [realVolume_shiftedDilate K _ (by positivity), volume_integerTiles] at hu
  exact ⟨hl, hu⟩

theorem lattice_sandwich_error (d : ℕ) {A C N n : ℝ} (hA : 0≤A) (hC : 0≤C)
    (hN : C≤N) (hl : (N-C)^d*A≤n) (hu : n≤(N+C)^d*A) :
    |n-N^d*A| ≤ A*C*(d : ℝ)*2^(d-1)*N^(d-1) := by
  have hN0 : 0≤N := hC.trans hN
  have hp : |(N+C)^d-N^d| ≤ C*(d : ℝ)*(2*N)^(d-1) := by
    have h := abs_pow_sub_pow_le (a := N+C) (b := N) (n := d)
    rw [show N+C-N=C by ring, abs_of_nonneg hC,
      abs_of_nonneg (add_nonneg hN0 hC), abs_of_nonneg hN0, max_eq_left (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : N+C≤2*N) _) (by positivity))
  have hm : |N^d-(N-C)^d| ≤ C*(d : ℝ)*(2*N)^(d-1) := by
    have h := abs_pow_sub_pow_le (a := N) (b := N-C) (n := d)
    rw [show N-(N-C)=C by ring, abs_of_nonneg hC, abs_of_nonneg hN0,
      abs_of_nonneg (sub_nonneg.mpr hN), max_eq_left (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hN0 (by linarith : N≤2*N) _) (by positivity))
  have hp' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp) hA
  have hm' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) hA
  rw [mul_pow] at hp' hm'
  apply abs_le.mpr
  constructor <;> nlinarith [hp', hm']

theorem convex_lattice_count_error {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hcompact : IsCompact K)
    {p : ι → ℝ} {ε N : ℝ} (hε : 0<ε) (hN : ε⁻¹≤N)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K)
    [Finite {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K}] :
    |(Nat.card {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K} : ℝ) -
      N^(Fintype.card ι)*(volume K).toReal| ≤
    (volume K).toReal*ε⁻¹*(Fintype.card ι : ℝ)*2^(Fintype.card ι-1)*N^(Fintype.card ι-1) := by
  obtain ⟨hl, hu⟩ := lattice_count_sandwich hK hcompact hε hN hc
  exact lattice_sandwich_error _ ENNReal.toReal_nonneg (inv_nonneg.mpr hε.le) hN hl hu

end BaileyKeating
