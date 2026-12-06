import EhrhartPoly.EhrhartPort.LexicographicRaySupports

/-! # A finite simplicial fan from common-positive-height rays

The supports of lexicographically minimal nonnegative representations form
a finite downward-closed family. Their cones cover the original ray cone,
and two cones intersect in the cone of their common rays.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} {n : ℕ}

def lexicographicFanSupports (v : Fin n → κ → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (admissibleRaySupport v)

@[simp] theorem mem_lexicographicFanSupports (v : Fin n → κ → ℝ) (S : Finset (Fin n)) :
    S ∈ lexicographicFanSupports v ↔ admissibleRaySupport v S := by
  classical
  simp only [lexicographicFanSupports,Finset.mem_filter,Finset.mem_univ,true_and]

theorem lexicographicFanSupports_independent (v : Fin n → κ → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v) :
    LinearIndependent ℝ (fun i : S => v i.val) :=
  admissibleRaySupport_independent v S ((mem_lexicographicFanSupports v S).mp hS)

theorem lexicographicFanSupports_subset (v : Fin n → κ → ℝ)
    {S T : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v) (hTS : T ⊆ S) :
    T ∈ lexicographicFanSupports v :=
  (mem_lexicographicFanSupports v T).mpr
    (admissibleRaySupport_subset v ((mem_lexicographicFanSupports v S).mp hS) hTS)

theorem lexicographicFanSupports_inter (v : Fin n → κ → ℝ)
    {S T : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v)
    (hT : T ∈ lexicographicFanSupports v) :
    supportRayCone v S ⊓ supportRayCone v T = supportRayCone v (S ∩ T) := by
  exact admissibleRaySupport_cone_inter v S T
    ((mem_lexicographicFanSupports v S).mp hS)
    ((mem_lexicographicFanSupports v T).mp hT)

theorem supportRayCone_le (v : Fin n → κ → ℝ) (S : Finset (Fin n)) :
    supportRayCone v S ≤ finiteRayCone v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.val,rfl⟩

/-- The fan covers every point of the original cone, including its origin. -/
theorem lexicographicFanSupports_cover (v : Fin n → κ → ℝ) (height : κ)
    (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h) (x : κ → ℝ) :
    x ∈ finiteRayCone v ↔
      ∃ S ∈ lexicographicFanSupports v, x ∈ supportRayCone v S := by
  classical
  constructor
  · intro hx
    obtain ⟨c,⟨hc,hmin⟩,_⟩ := rayCoefficientFiber_exists_unique_minimum v height h hh hv x hx
    let S := Finset.univ.filter (fun i => 0 < c i)
    have hS : S ∈ lexicographicFanSupports v := by
      apply (mem_lexicographicFanSupports v S).mpr
      refine ⟨c,hc.1,fun i => ?_,?_⟩
      · simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      · rw [hc.2]
        exact hmin
    refine ⟨S,hS,(mem_supportRayCone_iff v S x).mpr ⟨c,hc,?_⟩⟩
    intro i hi
    have hnot : ¬ 0 < c i := fun hpos => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hpos⟩)
    exact le_antisymm (le_of_not_gt hnot) (hc.1 i)
  · rintro ⟨S,_,hx⟩
    exact supportRayCone_le v S hx

theorem lexicographicFanSupports_empty (v : Fin n → κ → ℝ) (height : κ)
    (h : ℝ) (hh : 0 < h) (hv : ∀ i, v i height=h) :
    ∅ ∈ lexicographicFanSupports v := by
  obtain ⟨S,hS,_⟩ := (lexicographicFanSupports_cover v height h hh hv 0).mp
    (Submodule.zero_mem _)
  exact lexicographicFanSupports_subset v hS (Finset.empty_subset S)

end BaileyKeating.Ehrhart
