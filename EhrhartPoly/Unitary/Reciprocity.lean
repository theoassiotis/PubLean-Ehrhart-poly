import EhrhartPoly.Unitary.ConeInterior
import EhrhartPoly.Geometry.ConeReciprocity
import EhrhartPoly.Unitary.PositiveContinuation

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Polytope
open Elimination Finset BaileyKeating.Ehrhart

/-- Literal ordinary-interior integer points in the source homogeneous slice. -/
def SourceConeInteriorPoints (N k q : ℕ) (hq : 0 < q) :=
  {w : Option (FreeIndex k q hq) → ℤ // w none = (N : ℤ) ∧
    castLatticeVector w ∈ interior (ehrhartCone k q hq : Set (Option (FreeIndex k q hq) → ℝ))}

/-- At positive height the cone and source-region interior lattices agree exactly. -/
def interiorConeLatticeEquiv (N k q : ℕ) (hN : 0 < N) (hk : 0 < k) (hq : 0 < q) :
    InteriorLatticePoints N k q hq ≃ SourceConeInteriorPoints N k q hq where
  toFun u := ⟨fun c => c.elim (N : ℤ) u.val, rfl, by
    have he : castLatticeVector (fun c : Option (FreeIndex k q hq) => c.elim (N : ℤ) u.val) =
        (fun c : Option (FreeIndex k q hq) => c.elim (N : ℝ) (fun i => (u.val i : ℝ))) := by
      funext c
      cases c <;> simp [castLatticeVector]
    rw [he]
    exact (mem_cone_interior_height_iff k q hk hq N (by exact_mod_cast hN) _).mpr u.property⟩
  invFun w := ⟨fun i => w.val (some i), by
    have he : castLatticeVector w.val =
        (fun c : Option (FreeIndex k q hq) => c.elim (N : ℝ) (fun i => (w.val (some i) : ℝ))) := by
      funext c
      cases c <;> simp [castLatticeVector,w.property.1]
    have hm := w.property.2
    rw [he] at hm
    exact (mem_cone_interior_height_iff k q hk hq N (by exact_mod_cast hN) _).mp hm⟩
  left_inv _ := Subtype.ext rfl
  right_inv w := by
    apply Subtype.ext
    funext c
    cases c with
    | none => exact w.property.1.symm
    | some i => rfl

set_option maxHeartbeats 1500000 in
/-- Ehrhart–Macdonald reciprocity for the actual source unitary region.
The genuine positive closed-count quasipolynomial is constructed, not assumed. -/
theorem source_quasipolynomial_reciprocity (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0 < N → Q.eval (N : ℤ) = (Nat.card (LatticePoints N k q hq) : ℂ)) ∧
      (∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) = (-1 : ℂ)^degreeU k q *
        (Nat.card (InteriorLatticePoints N k q hq) : ℂ)) := by
  obtain ⟨n,h,v,hh,hv,hcone⟩ := integral_halfspaces_uniform_rays
    (Finset.univ : Finset (Option (InequalityIndex (k*q)))) (homogeneousRows k q hq) none
    (ehrhartCone_height_nonneg k q hq) (ehrhartCone_height_zero k q hq)
  have hc : finiteRayCone (fun i => castLatticeVector (v i)) = ehrhartCone k q hq := hcone
  have hne : (interior (finiteRayCone (fun i => castLatticeVector (v i)) :
      Set (Option (FreeIndex k q hq) → ℝ))).Nonempty := by
    rw [hc,ehrhartCone_interior k q hk hq]
    exact ⟨fun c => c.elim 1 (strictPoint k q hq),strict_cone_point k q hk hq⟩
  obtain ⟨Q,hQ,hR⟩ := Geometry.finiteRayCone_reciprocal_quasipolynomial_of_interior_nonempty
    v none h hh hv hne
  have hclosed (N : ℕ) : LatticePoints N k q hq ≃ Geometry.ConeLatticeSlice v none N :=
    (ehrhartConeLatticeEquiv N k q hq).trans (Equiv.subtypeEquivRight (fun z => by
      rw [hc]))
  have hinterior (N : ℕ) (hN : 0 < N) :
      InteriorLatticePoints N k q hq ≃ Geometry.ConeInteriorLatticeSlice v none N :=
    (interiorConeLatticeEquiv N k q hN hk hq).trans (Equiv.subtypeEquivRight (fun z => by
      rw [hc]))
  have hd : Fintype.card (Option (FreeIndex k q hq)) - 1 = degreeU k q := by
    simp only [Fintype.card_option,Nat.add_sub_cancel,card_freeIndex,degreeU,mul_pow]
  refine ⟨Q,?_,?_⟩
  · intro N hN
    rw [hQ N hN, ← Nat.card_congr (hclosed N)]
  · intro N hN
    rw [hR N hN,hd,← Nat.card_congr (hinterior N hN)]

end EhrhartPoly.Unitary.Polytope
namespace EhrhartPoly

theorem unitary_theorem12 : Draft.Theorem12 :=
  theorem12_of_positive_source_quasipolynomial_reciprocity
    Unitary.Polytope.source_quasipolynomial_reciprocity

end EhrhartPoly
