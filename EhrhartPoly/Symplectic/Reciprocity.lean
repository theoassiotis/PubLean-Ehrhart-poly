import EhrhartPoly.SpPolynomialPort.SourceUniformRays
import EhrhartPoly.Geometry.ConeReciprocity
import EhrhartPoly.Geometry.HeightSliceInterior
import EhrhartPoly.Symplectic.ReciprocityConsequences

set_option autoImplicit false
noncomputable section

/-! Ehrhart–Macdonald reciprocity for the actual symplectic source chart.
The homogeneous cone and its common-height integral generators are constructed
from the source inequalities. Both lattice identifications preserve the actual
free coordinates. No Ehrhart, genericity, or reciprocity premise is assumed. -/

namespace EhrhartPoly.Symplectic.Polytope
open BaileyKeating BaileyKeating.Ehrhart
open scoped Pointwise

/-- Exact membership in the positive-height homogeneous source chart. -/
theorem sourceCone_height_chart (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (a : ℝ) (ha : 0<a) (u : SourceFreeCell k q → ℝ) :
    Geometry.heightSlice a u ∈ sourceHomogeneousCone hk hq ↔ u ∈ a • region k q hk hq := by
  rw [mem_sourceHomogeneousCone_iff]
  change (0≤a ∧ u ∈ sourceRealRegion hk hq a) ↔ u ∈ a • region k q hk hq
  rw [sourceRealRegion_dilate hk hq a ha.le]
  simp only [ha.le,true_and]
  rfl

/-- The local positive-height chart identifies the ordinary interiors. -/
theorem mem_sourceCone_interior_height_iff (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (a : ℝ) (ha : 0<a) (u : SourceFreeCell k q → ℝ) :
    Geometry.heightSlice a u ∈ interior (sourceHomogeneousCone hk hq : Set _) ↔
      u ∈ a • interior (region k q hk hq) :=
  Geometry.heightSlice_mem_interior_iff _ _ (sourceCone_height_chart k q hk hq) a ha u

theorem sourceCone_interior_nonempty (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (interior (sourceHomogeneousCone hk hq : Set (Option (SourceFreeCell k q) → ℝ))).Nonempty :=
  Geometry.heightSlice_interior_nonempty _ _ (sourceCone_height_chart k q hk hq)
    (sourceRealRegion_interior_nonempty k q hk hq)

/-- The native source lattice is exactly the literal homogeneous cone slice. -/
def sourceConeLatticeEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    LatticePoints N k q hk hq ≃ SourceHomogeneousLatticePoints hk hq N :=
  (Equiv.subtypeEquivRight (fun z : SourceFreeCell k q → ℤ => by
    change (fun c=>(z c:ℝ)) ∈ (N:ℝ) • region k q hk hq ↔
      (fun c=>(z c:ℝ)) ∈ sourceRealRegion hk hq (N:ℝ)
    rw [nat_smul_region])).trans
      ((sourceHalfspaceLatticeEquiv hk hq N).trans (sourceHalfspaceHomogeneousEquiv hk hq N))

/-- Literal ordinary-interior integer points in the source homogeneous slice. -/
def SourceConeInteriorPoints (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :=
  {w : Option (SourceFreeCell k q) → ℤ // w none = (N:ℤ) ∧
    castLatticeVector w ∈ interior (sourceHomogeneousCone hk hq : Set (Option (SourceFreeCell k q) → ℝ))}

/-- At positive height, source and homogeneous-cone interior lattices agree exactly. -/
def interiorConeLatticeEquiv (N k q : ℕ) (hN : 0<N) (hk : 0 < k) (hq : 0 < q) :
    InteriorLatticePoints N k q hk hq ≃ SourceConeInteriorPoints N k q hk hq where
  toFun u := ⟨fun c=>c.elim (N:ℤ) u.val,rfl,by
    have he : castLatticeVector (fun c : Option (SourceFreeCell k q)=>c.elim (N:ℤ) u.val) =
        Geometry.heightSlice (N:ℝ) (fun i=>(u.val i:ℝ)) := by
      funext c
      cases c <;> simp [castLatticeVector,Geometry.heightSlice]
    rw [he]
    exact (mem_sourceCone_interior_height_iff k q hk hq N (by exact_mod_cast hN) _).mpr u.property⟩
  invFun w := ⟨fun i=>w.val (some i),by
    have he : castLatticeVector w.val =
        Geometry.heightSlice (N:ℝ) (fun i=>(w.val (some i):ℝ)) := by
      funext c
      cases c <;> simp [castLatticeVector,Geometry.heightSlice,w.property.1]
    have hm := w.property.2
    rw [he] at hm
    exact (mem_sourceCone_interior_height_iff k q hk hq N (by exact_mod_cast hN) _).mp hm⟩
  left_inv _ := Subtype.ext rfl
  right_inv w := by
    apply Subtype.ext
    funext c
    cases c with
    | none => exact w.property.1.symm
    | some i => rfl

set_option maxHeartbeats 1500000 in
/-- Reciprocity for literal source closed counts and ordinary-interior counts.
The genuine positive closed-count quasipolynomial is constructed, not assumed. -/
theorem source_quasipolynomial_reciprocity (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0<N → Q.eval (N:ℤ) = (Nat.card (LatticePoints N k q hk hq):ℂ)) ∧
      (∀ N : ℕ, 0<N → Q.eval (-(N:ℤ)) = (-1:ℂ)^degreeSp k q *
        (Nat.card (InteriorLatticePoints N k q hk hq):ℂ)) := by
  obtain ⟨n,h,v,hh,hv,hcone⟩ := sourceHomogeneousCone_uniform_integer_generators hk hq
  have hc : finiteRayCone (fun i=>castLatticeVector (v i)) = sourceHomogeneousCone hk hq := hcone
  have hne : (interior (finiteRayCone (fun i=>castLatticeVector (v i)) :
      Set (Option (SourceFreeCell k q) → ℝ))).Nonempty := by
    rw [hc]
    exact sourceCone_interior_nonempty k q hk hq
  obtain ⟨Q,hQ,hR⟩ := Geometry.finiteRayCone_reciprocal_quasipolynomial_of_interior_nonempty
    v none h hh hv hne
  have hclosed (N : ℕ) : LatticePoints N k q hk hq ≃ Geometry.ConeLatticeSlice v none N :=
    (sourceConeLatticeEquiv N k q hk hq).trans (Equiv.subtypeEquivRight (fun z=>by
      rw [hc]))
  have hinterior (N : ℕ) (hN : 0<N) :
      InteriorLatticePoints N k q hk hq ≃ Geometry.ConeInteriorLatticeSlice v none N :=
    (interiorConeLatticeEquiv N k q hN hk hq).trans (Equiv.subtypeEquivRight (fun z=>by
      rw [hc]))
  have hd : Fintype.card (Option (SourceFreeCell k q))-1 = degreeSp k q := by
    rw [Fintype.card_option,Nat.add_sub_cancel,free_card_eq_degreeSp k q hk hq]
  refine ⟨Q,?_,?_⟩
  · intro N hN
    rw [hQ N hN,← Nat.card_congr (hclosed N)]
  · intro N hN
    rw [hR N hN,hd,← Nat.card_congr (hinterior N hN)]

end EhrhartPoly.Symplectic.Polytope
namespace EhrhartPoly

theorem symplectic_theorem13 : Draft.Theorem13 :=
  theorem13_of_positive_source_quasipolynomial_reciprocity
    Symplectic.Polytope.source_quasipolynomial_reciprocity

end EhrhartPoly
