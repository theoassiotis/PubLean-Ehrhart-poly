import EhrhartPoly.SpPolynomialPort.IntegerUnitTiles
import Mathlib.Analysis.Convex.Measure

/-! # Inner and outer dilates bound the union of integer unit cells -/

noncomputable section
namespace BaileyKeating
open MeasureTheory Set
open scoped Pointwise
variable {ι : Type*} [Fintype ι]

def shiftedDilate (K : Set (ι → ℝ)) (a : ℝ) (b : ι → ℝ) : Set (ι → ℝ) :=
  (fun v => a • v+b) '' K

theorem realVolume_shiftedDilate (K : Set (ι → ℝ)) (a : ℝ) (ha : 0≤a) (b : ι → ℝ) :
    (volume (shiftedDilate K a b)).toReal = a^(Fintype.card ι) * (volume K).toReal := by
  have he : shiftedDilate K a b = (fun x => x+b) '' (a • K) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨a • v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
  rw [he, Set.image_add_right, measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_smul_of_nonneg volume ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha _), Module.finrank_pi]

omit [Fintype ι] in
theorem cube_perturbation_mem {K : Set (ι → ℝ)} {p u : ι → ℝ} {ε : ℝ}
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K)
    (hu : ∀ i, -1≤u i ∧ u i≤1) (hε : 0≤ε) : p+ε • u ∈ K := by
  apply hc
  constructor <;> intro i
  · have h := mul_le_mul_of_nonneg_left (hu i).1 hε
    change p i-ε ≤ p i+ε*u i
    linarith
  · have h := mul_le_mul_of_nonneg_left (hu i).2 hε
    change p i+ε*u i ≤ p i+ε
    linarith

omit [Fintype ι] in
theorem convex_perturbation {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {p u v : ι → ℝ} {ε t : ℝ} (hε : 0<ε) (ht : 0≤t)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K)
    (hv : v ∈ K) (hu : ∀ i, -1≤u i ∧ u i≤1) :
    ∃ w ∈ K, (t+ε⁻¹) • w = t • v+ε⁻¹ • p+u := by
  obtain ⟨w, hw, he⟩ := hK.exists_mem_add_smul_eq hv
    (cube_perturbation_mem hc hu hε.le) ht (inv_nonneg.mpr hε.le)
  refine ⟨w, hw, ?_⟩
  rw [he, smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  abel

omit [Fintype ι] in
theorem integerTiles_outer {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {p : ι → ℝ} {ε N : ℝ} (hε : 0<ε) (hN : 0≤N)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K) :
    integerTiles (N • K) ⊆ shiftedDilate K (N+ε⁻¹) (-ε⁻¹ • p) := by
  intro x hx
  obtain ⟨v, hv, he⟩ := (mem_integerTiles (N • K) x).mp hx
  change N • v = (fun i => (⌊x i⌋ : ℝ)) at he
  let u : ι → ℝ := fun i => x i-(⌊x i⌋ : ℝ)
  obtain ⟨w, hw, hwx⟩ := convex_perturbation hK hε hN hc hv (fun i => integerTile_offset x i)
  refine ⟨w, hw, ?_⟩
  have hh : N • v+u=x := by
    rw [he]
    funext i
    change (⌊x i⌋ : ℝ)+(x i-(⌊x i⌋ : ℝ))=x i
    ring
  change (N+ε⁻¹) • w+(-ε⁻¹) • p=x
  rw [hwx]
  change N • v+ε⁻¹ • p+u+(-ε⁻¹) • p=x
  rw [neg_smul]
  calc
    _ = N • v+u := by abel
    _ = x := hh

omit [Fintype ι] in
theorem integerTiles_inner {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    {p : ι → ℝ} {ε N : ℝ} (hε : 0<ε) (hN : ε⁻¹≤N)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K) :
    shiftedDilate K (N-ε⁻¹) (ε⁻¹ • p) ⊆ integerTiles (N • K) := by
  rintro x ⟨v, hv, rfl⟩
  rw [mem_integerTiles]
  let x : ι → ℝ := (N-ε⁻¹) • v+ε⁻¹ • p
  let u : ι → ℝ := fun i => (⌊x i⌋ : ℝ)-x i
  have hu (i : ι) : -1≤u i ∧ u i≤1 := by
    have h := integerTile_offset x i
    dsimp [u]
    constructor <;> linarith
  obtain ⟨w, hw, he⟩ := convex_perturbation hK hε (sub_nonneg.mpr hN) hc hv hu
  refine ⟨w, hw, ?_⟩
  rw [sub_add_cancel] at he
  change N • w = (fun i => (⌊x i⌋ : ℝ))
  rw [he]
  funext i
  dsimp [u, x]
  ring

end BaileyKeating
