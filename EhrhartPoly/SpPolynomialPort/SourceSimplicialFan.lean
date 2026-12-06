import EhrhartPoly.SpPolynomialPort.SourceUniformRays
import EhrhartPoly.EhrhartPort.IntegralSimplicialFan

/-! # A finite rational simplicial fan for the actual Bailey--Keating cone

All generators and supports are constructed from the source inequalities.
There is no finite-generation, triangulation, or Ehrhart premise about the
source region. Boundary assignment for disjoint lattice counting is a
separate step.
-/
noncomputable section
namespace BaileyKeating
open Ehrhart
variable {k β : ℕ}

/-- The source cone admits common-height integral simplicial generators,
a finite downward-closed fan cover, and actual common-face intersections. -/
theorem sourceHomogeneousCone_simplicial_fan (hk : 0 < k) (hβ : 0 < β) :
    ∃ (n h : ℕ) (v : Fin n → Option (SourceFreeCell k β) → ℤ),
      0 < h ∧ (∀ i, v i none=(h : ℤ)) ∧
      integralRayCone v=sourceHomogeneousCone hk hβ ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        Function.Injective (realRayMap (integralSupportRayMatrix v S))) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        ∀ T ⊆ S, T ∈ lexicographicFanSupports (fun i => castLatticeVector (v i))) ∧
      (∀ x, x ∈ sourceHomogeneousCone hk hβ ↔
        ∃ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
          x ∈ supportRayCone (fun i => castLatticeVector (v i)) S) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        ∀ T ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
          supportRayCone (fun i => castLatticeVector (v i)) S ⊓
              supportRayCone (fun i => castLatticeVector (v i)) T =
            supportRayCone (fun i => castLatticeVector (v i)) (S ∩ T)) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        ∀ T ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
          IsExtreme ℝ (supportRayCone (fun i => castLatticeVector (v i)) S :
              Set (Option (SourceFreeCell k β) → ℝ))
              ((supportRayCone (fun i => castLatticeVector (v i)) S ⊓
                supportRayCone (fun i => castLatticeVector (v i)) T :
                  PointedCone ℝ (Option (SourceFreeCell k β) → ℝ)) :
                    Set (Option (SourceFreeCell k β) → ℝ)) ∧
            IsExtreme ℝ (supportRayCone (fun i => castLatticeVector (v i)) T :
                Set (Option (SourceFreeCell k β) → ℝ))
              ((supportRayCone (fun i => castLatticeVector (v i)) S ⊓
                supportRayCone (fun i => castLatticeVector (v i)) T :
                  PointedCone ℝ (Option (SourceFreeCell k β) → ℝ)) :
                    Set (Option (SourceFreeCell k β) → ℝ))) := by
  obtain ⟨n,h,v,hh,hheight,hcone⟩ := sourceHomogeneousCone_uniform_integer_generators hk hβ
  have hv : ∀ i, castLatticeVector (v i) none=(h : ℝ) := by
    intro i
    change (v i none : ℝ)=(h : ℝ)
    exact_mod_cast hheight i
  refine ⟨n,h,v,hh,hheight,hcone,
    (fun _ hS => lexicographicFanSupports_realRayMap_injective v hS),
    (fun _ hS _ hTS => lexicographicFanSupports_subset _ hS hTS),?_,
    (fun _ hS _ hT => lexicographicFanSupports_inter _ hS hT),
    (fun _ hS _ hT => lexicographicFanSupports_common_face _ hS hT)⟩
  intro x
  rw [← hcone]
  exact lexicographicFanSupports_cover (fun i => castLatticeVector (v i)) none h
    (by exact_mod_cast hh) hv x

/-- The cover applies to the original region at every nonnegative real
rank; the zero slice is included. -/
theorem sourceRealRegion_simplicial_cover (hk : 0 < k) (hβ : 0 < β) :
    ∃ (n h : ℕ) (v : Fin n → Option (SourceFreeCell k β) → ℤ),
      0 < h ∧ (∀ i, v i none=(h : ℤ)) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        Function.Injective (realRayMap (integralSupportRayMatrix v S))) ∧
      ∀ (L : ℝ), 0 ≤ L → ∀ u : SourceFreeCell k β → ℝ,
        u ∈ sourceRealRegion hk hβ L ↔
          ∃ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
            (fun d => d.elim L u) ∈ supportRayCone (fun i => castLatticeVector (v i)) S := by
  obtain ⟨n,h,v,hh,hheight,_,hli,_,hcover,_,_⟩ := sourceHomogeneousCone_simplicial_fan hk hβ
  refine ⟨n,h,v,hh,hheight,hli,fun L hL u => ?_⟩
  have he := (mem_sourceHomogeneousCone_iff hk hβ (fun d => d.elim L u)).trans
    (and_iff_right hL)
  exact he.symm.trans (hcover (fun d => d.elim L u))

end BaileyKeating
