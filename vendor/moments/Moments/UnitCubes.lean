import Moments.MainReduction
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

namespace Moments
namespace Cubes
open Set MeasureTheory
open scoped Pointwise
noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev point (z : ι → ℤ) : ι → ℝ := fun i => (z i:ℝ)
def round (x : ι → ℝ) : ι → ℤ := fun i => ⌈x i⌉

/-- Half-open unit cube, labelled by its integral upper vertex. -/
def tile (z : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi (fun i => Set.Ioc ((z i:ℝ)-1) (z i:ℝ))

omit [Fintype ι] in
theorem mem_tile {x : ι → ℝ} {z : ι → ℤ} :
    x ∈ tile z ↔ round x = z := by
  simp only [tile, mem_pi, mem_univ, forall_const, mem_Ioc, round, funext_iff, Int.ceil_eq_iff]

omit [Fintype ι] in
theorem mem_tile_round (x : ι → ℝ) : x ∈ tile (round x) := mem_tile.mpr rfl

omit [Fintype ι] in
theorem tile_disjoint {z w : ι → ℤ} (h : z ≠ w) : Disjoint (tile z) (tile w) := by
  apply Set.disjoint_left.mpr
  intro x hx hw
  exact h ((mem_tile.mp hx).symm.trans (mem_tile.mp hw))

 theorem tile_measurable (z : ι → ℤ) : MeasurableSet (tile z) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

 theorem tile_volume (z : ι → ℤ) : volume (tile z) = 1 := by
  simp [tile, volume_pi, Measure.pi_pi, Real.volume_Ioc]

 theorem norm_sub_point_le_one {z : ι → ℤ} {x : ι → ℝ} (hx : x ∈ tile z) :
    ‖x-point z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := hx i (mem_univ i)
  change (z i:ℝ)-1 < x i ∧ x i ≤ (z i:ℝ) at h
  change ‖x i-(z i:ℝ)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

 theorem norm_point_round_sub_le_one (x : ι → ℝ) : ‖point (round x)-x‖ ≤ 1 := by
  rw [norm_sub_rev]
  exact norm_sub_point_le_one (mem_tile_round x)

/-- The cubical set associated to a set of lattice points. -/
def tiles (A : Set (ι → ℤ)) : Set (ι → ℝ) := ⋃ z : A, tile z.val

 theorem tiles_volume (A : Set (ι → ℤ)) [Finite A] : volume (tiles A) = (Nat.card A : ENNReal) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  rw [tiles, measure_iUnion]
  · simp [tile_volume, tsum_fintype, Nat.card_eq_fintype_card]
  · intro z w h
    exact tile_disjoint (fun he => h (Subtype.ext he))
  · intro z; exact tile_measurable z.val

/-- A fixed buffer around a dilated interior point. -/
def Buffer (P : Set (ι → ℝ)) (c : ι → ℝ) (C : ℝ) : Prop :=
  ∀ h : ι → ℝ, ‖h‖ ≤ 1 → C • c+h ∈ C • P

 theorem buffer_of_ball {P : Set (ι → ℝ)} {c : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall c r ⊆ P) : Buffer P c r⁻¹ := by
  intro h hh
  refine ⟨c+r • h, hball ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have he : c+r • h-c = r • h := by abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  · simp [smul_add, smul_smul, hr.ne']

 theorem buffered_add {P : Set (ι → ℝ)} {c : ι → ℝ} {C t : ℝ}
    (hP : Convex ℝ P) (hC : 0 ≤ C) (ht : 0 ≤ t) (hb : Buffer P c C)
    {x h : ι → ℝ} (hx : x ∈ t • P) (hh : ‖h‖ ≤ 1) :
    x+C • c+h ∈ (t+C) • P := by
  rw [hP.add_smul ht hC]
  exact ⟨x,hx,C • c+h,hb h hh,by simp [add_assoc]⟩

/-- Outer cubical cover bound. -/
 theorem tiles_subset_outer {P : Set (ι → ℝ)} {c : ι → ℝ} {C t : ℝ}
    (hP : Convex ℝ P) (hC : 0 ≤ C) (ht : 0 ≤ t) (hb : Buffer P c C) :
    tiles {z : ι → ℤ | point z ∈ t • P} ⊆
      (fun x => x+C • c) ⁻¹' ((t+C) • P) := by
  intro x hx
  obtain ⟨z,hxz⟩ := mem_iUnion.mp hx
  have h := buffered_add hP hC ht hb z.property (norm_sub_point_le_one hxz)
  change x+C • c ∈ (t+C) • P
  have he : point z.val+C • c+(x-point z.val) = x+C • c := by abel
  rwa [he] at h

/-- Inner cubical cover bound, using the unique rounded vertex. -/
 theorem inner_subset_tiles {P : Set (ι → ℝ)} {c : ι → ℝ} {C t : ℝ}
    (hP : Convex ℝ P) (hC : 0 ≤ C) (ht : C ≤ t) (hb : Buffer P c C) :
    (fun x => x-C • c) ⁻¹' ((t-C) • P) ⊆
      tiles {z : ι → ℤ | point z ∈ t • P} := by
  intro x hx
  have h := buffered_add hP hC (sub_nonneg.mpr ht) hb hx (norm_point_round_sub_le_one x)
  have he : (x-C • c)+C • c+(point (round x)-x) = point (round x) := by abel
  rw [sub_add_cancel, he] at h
  exact mem_iUnion.mpr ⟨⟨round x,h⟩,mem_tile_round x⟩

end
end Cubes
end Moments
