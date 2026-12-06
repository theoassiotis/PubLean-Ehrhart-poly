import EhrhartPoly.Reuse.UnitaryPositiveEhrhart
import EhrhartPoly.Symplectic.Polytope
import EhrhartPoly.SpPolynomialPort.SourceUniformRays
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme

/-! The rational-vertex criterion in Definition 2.6 of arXiv:2111.07879v2.
The source regions are the height-one slices of the existing integral ray cones. -/

set_option autoImplicit false
noncomputable section

namespace EhrhartPoly.Geometry
open BaileyKeating.Ehrhart
open scoped BigOperators

/-- Dividing each integral ray by its common positive height gives a finite
rational generating set for the height-one slice. -/
theorem convexHull_rational_of_uniform_slice {I : Type} {n h : ℕ}
    (v : Fin n → Option I → ℤ) (hh : 0 < h) (hv : ∀ j, v j none = (h : ℤ))
    (V : Set (I → ℝ)) (hV : Convex ℝ V)
    (hslice : ∀ u : I → ℝ,
      (fun c : Option I => c.elim 1 u) ∈ integralRayCone v ↔ u ∈ V) :
    ∃ p : Fin n → I → ℚ, V = convexHull ℝ (Set.range fun j i => (p j i : ℝ)) := by
  let p : Fin n → I → ℚ := fun j i => (v j (some i) : ℚ) / (h : ℚ)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hp (j : Fin n) (i : I) : (p j i : ℝ) = (v j (some i) : ℝ) / (h : ℝ) := by
    simp [p]
  have hvR (j : Fin n) : (v j none : ℝ) = h := by exact_mod_cast hv j
  refine ⟨p, Set.Subset.antisymm ?_ (convexHull_min ?_ hV)⟩
  · intro u hu
    obtain ⟨c, hc, heq⟩ := (mem_finiteRayCone_iff (fun j => castLatticeVector (v j)) _).mp
      ((hslice u).mpr hu)
    have htotal : ∑ j, c j * (h : ℝ) = 1 := by
      have e := congrFun heq none
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castLatticeVector, hvR,
        Option.elim_none] using e
    refine mem_convexHull_of_exists_fintype (fun j => c j * (h : ℝ))
      (fun j i => (p j i : ℝ)) (fun j => mul_nonneg (hc j) hhR.le) htotal
      (fun j => ⟨j, rfl⟩) ?_
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp]
    have e := congrFun heq (some i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castLatticeVector, Option.elim_some] at e
    calc
      _ = ∑ j, c j * (v j (some i) : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        field_simp [hhR.ne']
      _ = u i := e
  · rintro _ ⟨j, rfl⟩
    apply (hslice _).mp
    have hj : castLatticeVector (v j) ∈ integralRayCone v :=
      Submodule.subset_span ⟨j, rfl⟩
    have heq : (fun c : Option I => c.elim 1 (fun i => (p j i : ℝ))) =
        (h : ℝ)⁻¹ • castLatticeVector (v j) := by
      funext c
      cases c with
      | none => simp [castLatticeVector, hvR, hhR.ne']
      | some i => simp [hp, castLatticeVector, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact PointedCone.smul_mem _ (inv_nonneg.mpr hhR.le) hj

/-- Every extreme point of a finite rational convex hull has rational coordinates.
In particular this applies to every singleton supporting face. -/
theorem rational_extremePoints_of_convexHull {I : Type*} {n : ℕ}
    {V : Set (I → ℝ)} {p : Fin n → I → ℚ}
    (hV : V = convexHull ℝ (Set.range fun j i => (p j i : ℝ)))
    {x : I → ℝ} (hx : x ∈ V.extremePoints ℝ) :
    ∃ z : I → ℚ, ∀ i, x i = (z i : ℝ) := by
  rw [hV] at hx
  obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
  exact ⟨p j, fun _ => rfl⟩

end EhrhartPoly.Geometry

namespace EhrhartPoly.Unitary.Polytope
open BaileyKeating.Ehrhart Elimination

/-- Lemma 2.19 in the rational-vertices convention of Definition 2.6. -/
theorem region_rational_vertices (k q : ℕ) (hq : 0 < q)
    {x : FreeIndex k q hq → ℝ} (hx : x ∈ (region k q hq).extremePoints ℝ) :
    ∃ z : FreeIndex k q hq → ℚ, ∀ i, x i = (z i : ℝ) := by
  obtain ⟨n, h, v, hh, hv, hc⟩ := integral_halfspaces_uniform_rays
    (Finset.univ : Finset (Option (InequalityIndex (k*q)))) (homogeneousRows k q hq) none
    (ehrhartCone_height_nonneg k q hq) (ehrhartCone_height_zero k q hq)
  obtain ⟨p, hp⟩ := Geometry.convexHull_rational_of_uniform_slice v hh hv
    (region k q hq) (region_convex k q hq) (fun u => by
      rw [show integralRayCone v = ehrhartCone k q hq from hc, mem_ehrhartCone_iff]
      simpa only [Option.elim_none, Option.elim_some] using homogeneous_one_iff k q hq u)
  exact Geometry.rational_extremePoints_of_convexHull hp hx

end EhrhartPoly.Unitary.Polytope

namespace EhrhartPoly.Symplectic.Polytope
open BaileyKeating BaileyKeating.Ehrhart

/-- Lemma 2.31 in the rational-vertices convention of Definition 2.6. -/
theorem region_rational_vertices (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    {x : SourceFreeCell k q → ℝ} (hx : x ∈ (region k q hk hq).extremePoints ℝ) :
    ∃ z : SourceFreeCell k q → ℚ, ∀ i, x i = (z i : ℝ) := by
  obtain ⟨n, h, v, hh, hv, hc⟩ := sourceHomogeneousCone_uniform_integer_generators hk hq
  obtain ⟨p, hp⟩ := Geometry.convexHull_rational_of_uniform_slice v hh hv
    (region k q hk hq) (region_convex k q hk hq) (fun u => by
      rw [hc, mem_sourceHomogeneousCone_iff]
      simp only [Option.elim_none, Option.elim_some, zero_le_one, true_and, region])
  exact Geometry.rational_extremePoints_of_convexHull hp hx

end EhrhartPoly.Symplectic.Polytope
