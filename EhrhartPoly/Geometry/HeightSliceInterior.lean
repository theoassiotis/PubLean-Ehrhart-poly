import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-! Interior comparison for a positive-height chart. Only the exact local
positive-height membership description is used; the sets need not be convex
or be cones, and the index type need not be finite. -/

noncomputable section
namespace EhrhartPoly.Geometry
open Set Filter
open scoped Topology Pointwise
variable {I : Type*}

/-- Embed a horizontal slice into height-and-coordinate space. -/
def heightSlice (a : ℝ) (u : I → ℝ) : Option I → ℝ := fun c => c.elim a u

/-- Divide every spatial coordinate by the height. Continuity is used only
at points whose height is nonzero. -/
def heightNormalize (x : Option I → ℝ) : I → ℝ := fun i => x (some i) / x none

theorem continuous_heightSlice (a : ℝ) : Continuous (heightSlice (I := I) a) := by
  apply continuous_pi
  intro c
  cases c with
  | none => exact continuous_const
  | some i => exact continuous_apply i

theorem continuousAt_heightNormalize (x : Option I → ℝ) (hx : x none ≠ 0) :
    ContinuousAt heightNormalize x := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuous_apply (some i)).continuousAt.div (continuous_apply none).continuousAt hx

/-- Positive-height membership charts preserve precisely the interiors of
horizontal dilations. No global cone or convexity assumption is required. -/
theorem heightSlice_mem_interior_iff (C : Set (Option I → ℝ)) (V : Set (I → ℝ))
    (hchar : ∀ a : ℝ, 0<a → ∀ u : I → ℝ, heightSlice a u ∈ C ↔ u ∈ a • V)
    (a : ℝ) (ha : 0<a) (u : I → ℝ) :
    heightSlice a u ∈ interior C ↔ u ∈ a • interior V := by
  constructor
  · intro hx
    have hopen : IsOpen (heightSlice a ⁻¹' interior C) :=
      isOpen_interior.preimage (continuous_heightSlice a)
    have hsub : heightSlice a ⁻¹' interior C ⊆ a • V := by
      intro z hz
      exact (hchar a ha z).mp (interior_subset hz)
    have hu : u ∈ interior (a • V) :=
      (hopen.subset_interior_iff.mpr hsub) hx
    rwa [interior_smul₀ ha.ne' V] at hu
  · rintro ⟨v,hv,hvu⟩
    let x := heightSlice a u
    have hxheight : x none = a := rfl
    have hnorm : heightNormalize x = v := by
      ext i
      change u i / a = v i
      rw [← hvu]
      simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
    have hnormint : heightNormalize x ∈ interior V := by rwa [hnorm]
    have hn : ∀ᶠ z in 𝓝 x, heightNormalize z ∈ V :=
      (continuousAt_heightNormalize x (by rw [hxheight]; exact ha.ne'))
        (mem_interior_iff_mem_nhds.mp hnormint)
    have hh : ∀ᶠ z in 𝓝 x, 0 < z none :=
      (isOpen_lt continuous_const (continuous_apply none)).mem_nhds ha
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hn,hh] with z hz hzh
    have hspatial : (fun i=> z (some i)) ∈ (z none) • V := by
      refine ⟨heightNormalize z,hz,?_⟩
      ext i
      change z none * (z (some i) / z none) = z (some i)
      field_simp
    have hC := (hchar (z none) hzh (fun i=>z (some i))).mpr hspatial
    have he : heightSlice (z none) (fun i=>z (some i)) = z := by
      funext c
      cases c <;> rfl
    rwa [he] at hC

/-- At height one the chart identifies the ordinary interiors. -/
theorem heightSlice_one_mem_interior_iff (C : Set (Option I → ℝ)) (V : Set (I → ℝ))
    (hchar : ∀ a : ℝ, 0<a → ∀ u : I → ℝ, heightSlice a u ∈ C ↔ u ∈ a • V)
    (u : I → ℝ) : heightSlice 1 u ∈ interior C ↔ u ∈ interior V := by
  simpa only [one_smul] using heightSlice_mem_interior_iff C V hchar 1 zero_lt_one u

/-- Any actual interior point of the height-one region supplies a cone-chart
interior point. -/
theorem heightSlice_interior_nonempty (C : Set (Option I → ℝ)) (V : Set (I → ℝ))
    (hchar : ∀ a : ℝ, 0<a → ∀ u : I → ℝ, heightSlice a u ∈ C ↔ u ∈ a • V)
    (hne : (interior V).Nonempty) : (interior C).Nonempty := by
  obtain ⟨u,hu⟩ := hne
  exact ⟨heightSlice 1 u,(heightSlice_one_mem_interior_iff C V hchar u).mpr hu⟩

end EhrhartPoly.Geometry
