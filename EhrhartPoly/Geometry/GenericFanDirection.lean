import EhrhartPoly.Geometry.FanInterior

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Geometry
open BaileyKeating.Ehrhart Finset Set

variable {κ : Type*} [Fintype κ] {n : ℕ}

abbrev FanSupport (v : Fin n → κ → ℝ) :=
  {S : Finset (Fin n) // S ∈ lexicographicFanSupports v}
abbrev FullFanSupport (v : Fin n → κ → ℝ) :=
  {S : FanSupport v // supportRaySpan v S.val = ⊤}
abbrev FanCoordinate (v : Fin n → κ → ℝ) := Σ S : FullFanSupport v, S.val.val

private instance (v : Fin n → κ → ℝ) : Fintype (FanSupport v) := Fintype.ofFinite _
private instance (v : Fin n → κ → ℝ) : Fintype (FullFanSupport v) := Fintype.ofFinite _
private instance (v : Fin n → κ → ℝ) : Fintype (FanCoordinate v) := by
  classical
  unfold FanCoordinate
  infer_instance

/-- A full fan cone's coordinate functional, transported to the ambient space. -/
def fanCoordinateLinear (v : Fin n → κ → ℝ) (c : FanCoordinate v) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj c.2).comp
    (supportRayEquiv v c.1.val.val c.1.val.property c.1.property).symm.toLinearMap

theorem fanCoordinate_ker_ne_top (v : Fin n → κ → ℝ) (c : FanCoordinate v) :
    LinearMap.ker (fanCoordinateLinear v c) ≠ ⊤ := by
  classical
  intro heq
  let e := supportRayEquiv v c.1.val.val c.1.val.property c.1.property
  let z : κ → ℝ := e (Pi.single c.2 1)
  have hz : z ∈ LinearMap.ker (fanCoordinateLinear v c) := by rw [heq]; trivial
  change e.symm z c.2 = 0 at hz
  dsimp only [z] at hz
  rw [e.symm_apply_apply] at hz
  simpa using hz

/-- Every nonempty open set contains a direction that avoids all proper fan
spans and all coordinate hyperplanes of its full-dimensional cones. -/
theorem exists_generic_fan_direction (v : Fin n → κ → ℝ)
    (U : Set (κ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U,
      (∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → y ∉ supportRaySpan v S) ∧
      (∀ S, ∀ hS : S ∈ lexicographicFanSupports v, ∀ hspan : supportRaySpan v S = ⊤,
        ∀ i : S, (supportRayEquiv v S hS hspan).symm y i ≠ 0) := by
  classical
  let W : FanSupport v ⊕ FanCoordinate v → Submodule ℝ (κ → ℝ)
    | Sum.inl S => supportRaySpan v S.val
    | Sum.inr c => LinearMap.ker (fanCoordinateLinear v c)
  obtain ⟨y,hy,havoid⟩ := exists_avoiding_submodules Finset.univ W hU hne
  refine ⟨y,hy,?_,?_⟩
  · intro S hS hspan
    exact havoid (Sum.inl ⟨S,hS⟩) (mem_univ _) hspan
  · intro S hS hspan i
    let c : FanCoordinate v := ⟨⟨⟨S,hS⟩,hspan⟩,i⟩
    have hn := havoid (Sum.inr c) (mem_univ _) (fanCoordinate_ker_ne_top v c)
    intro hz
    apply hn
    change (supportRayEquiv v S hS hspan).symm y i = 0
    exact hz

end EhrhartPoly.Geometry
