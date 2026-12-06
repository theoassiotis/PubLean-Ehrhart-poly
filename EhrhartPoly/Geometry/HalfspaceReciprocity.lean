import EhrhartPoly.Geometry.ConeReciprocity
import EhrhartPoly.Geometry.HeightSliceInterior
import EhrhartPoly.EhrhartPort.IntegralHalfspaceEhrhart
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false

/-! Reciprocity for bounded regions given by finite integral halfspace systems.
The homogeneous cone, finite generators, and genuine quasipolynomial are
constructed from the inequalities. No vertex-integrality or reciprocity
assumption is used. Literal interior dilations are compared only at positive
heights. -/

noncomputable section
namespace EhrhartPoly.Geometry
namespace IntegralHalfspaces
open BaileyKeating.Ehrhart Finset Set
open scoped Topology Pointwise
variable {I J : Type} [Fintype I] [Fintype J]

/-- The exact real region of a finite integral inequality system. -/
def region (A : J → I → ℤ) (b : J → ℤ) : Set (I → ℝ) :=
  {u | ∀ r, (∑ i, (A r i:ℝ)*u i) ≤ (b r:ℝ)}

def homogeneousRow (A : J → I → ℤ) (b : J → ℤ) : Option J → Option I → ℤ
  | none,none => 1
  | none,some _ => 0
  | some r,none => b r
  | some r,some i => -A r i

def homogeneousCone (A : J → I → ℤ) (b : J → ℤ) : PointedCone ℝ (Option I → ℝ) :=
  Finset.univ.inf (fun r=>linearHalfspaceCone (integerLinearForm (homogeneousRow A b r)))

theorem homogeneousRow_none_apply (A : J → I → ℤ) (b : J → ℤ) (x : Option I → ℝ) :
    integerLinearForm (homogeneousRow A b none) x = x none := by
  simp only [integerLinearForm_apply,Fintype.sum_option,homogeneousRow,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul,sum_const_zero,add_zero]

theorem homogeneousRow_some_apply (A : J → I → ℤ) (b : J → ℤ) (r : J) (x : Option I → ℝ) :
    integerLinearForm (homogeneousRow A b (some r)) x =
      (b r:ℝ)*x none - ∑ i, (A r i:ℝ)*x (some i) := by
  simp only [integerLinearForm_apply,Fintype.sum_option,homogeneousRow,
    Int.cast_neg,neg_mul,sum_neg_distrib,sub_eq_add_neg]

theorem mem_homogeneousCone_iff (A : J → I → ℤ) (b : J → ℤ) (x : Option I → ℝ) :
    x ∈ homogeneousCone A b ↔
      0 ≤ x none ∧ ∀ r, (∑ i, (A r i:ℝ)*x (some i)) ≤ (b r:ℝ)*x none := by
  simp only [homogeneousCone,Submodule.mem_finsetInf,Finset.mem_univ,forall_true_left]
  change (∀ r, 0 ≤ integerLinearForm (homogeneousRow A b r) x) ↔ _
  constructor
  · intro hx
    refine ⟨?_,fun r=> ?_⟩
    · simpa only [homogeneousRow_none_apply] using hx none
    · have hr := hx (some r)
      rw [homogeneousRow_some_apply] at hr
      linarith only [hr]
  · rintro ⟨hn,hx⟩ r
    cases r with
    | none => rw [homogeneousRow_none_apply]; exact hn
    | some r => rw [homogeneousRow_some_apply]; linarith only [hx r]

/-- Positive heights give exactly the ordinary dilation of the original region. -/
theorem positive_height_chart (A : J → I → ℤ) (b : J → ℤ) (a : ℝ) (ha : 0<a)
    (u : I → ℝ) : heightSlice a u ∈ homogeneousCone A b ↔ u ∈ a • region A b := by
  rw [mem_homogeneousCone_iff]
  change (0≤a ∧ ∀ r, (∑ i, (A r i:ℝ)*u i) ≤ (b r:ℝ)*a) ↔ _
  simp only [ha.le,true_and]
  constructor
  · intro hu
    refine ⟨a⁻¹ • u,fun r=> ?_,smul_inv_smul₀ ha.ne' u⟩
    change (∑ i, (A r i:ℝ)*(a⁻¹*u i)) ≤ (b r:ℝ)
    have he : (∑ i, (A r i:ℝ)*(a⁻¹*u i)) = a⁻¹ * ∑ i, (A r i:ℝ)*u i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he]
    have hs := mul_le_mul_of_nonneg_left (hu r) (inv_nonneg.mpr ha.le)
    simpa only [mul_left_comm a⁻¹ (b r:ℝ),inv_mul_cancel₀ ha.ne',mul_one] using hs
  · rintro ⟨v,hv,rfl⟩ r
    change (∑ i, (A r i:ℝ)*(a*v i)) ≤ (b r:ℝ)*a
    have he : (∑ i, (A r i:ℝ)*(a*v i)) = a * ∑ i, (A r i:ℝ)*v i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he,mul_comm (b r:ℝ)]
    exact mul_le_mul_of_nonneg_left (hv r) ha.le

/-- A nonpositive homogeneous direction is a genuine recession direction. -/
theorem recession_mem (A : J → I → ℤ) (b : J → ℤ) (v u : I → ℝ)
    (hv : v ∈ region A b) (hu : ∀ r, (∑ i, (A r i:ℝ)*u i) ≤ 0)
    (t : ℝ) (ht : 0≤t) : v+t • u ∈ region A b := by
  intro r
  have he : (∑ i, (A r i:ℝ)*(v i+t*u i)) =
      (∑ i, (A r i:ℝ)*v i) + t*∑ i, (A r i:ℝ)*u i := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change (∑ i, (A r i:ℝ)*(v i+t*u i)) ≤ (b r:ℝ)
  rw [he]
  have hm := mul_nonpos_of_nonneg_of_nonpos ht (hu r)
  linarith only [hv r,hm]

/-- A bounded nonempty region has no nonzero direction at height zero. -/
theorem homogeneousCone_height_zero_of_cube (A : J → I → ℤ) (b : J → ℤ)
    (B : ℝ) (hB : 0<B) (hbound : ∀ v ∈ region A b, ∀ i, |v i| ≤ B)
    (hne : (region A b).Nonempty) (x : Option I → ℝ)
    (hx : x ∈ homogeneousCone A b) (hz : x none=0) : x=0 := by
  obtain ⟨v,hv⟩ := hne
  have hu : ∀ r, (∑ i, (A r i:ℝ)*x (some i)) ≤ 0 := by
    intro r
    simpa only [hz,mul_zero] using ((mem_homogeneousCone_iff A b x).mp hx).2 r
  funext c
  cases c with
  | none => exact hz
  | some i =>
    change x (some i)=0
    by_contra hi
    let t := (B+|v i|+1)/|x (some i)|
    have ht : 0≤t := div_nonneg (by positivity) (abs_nonneg _)
    have hm := recession_mem A b v (fun i=>x (some i)) hv hu t ht
    have hb := hbound _ hm i
    change |v i+t*x (some i)| ≤ B at hb
    have hdiff := abs_add_le (v i+t*x (some i)) (-v i)
    have he : v i+t*x (some i)+ -v i=t*x (some i) := by ring
    rw [he,abs_neg,abs_mul,abs_of_nonneg ht] at hdiff
    have htw : t*|x (some i)|=B+|v i|+1 :=
      div_mul_cancel₀ _ (abs_ne_zero.mpr hi)
    linarith only [hdiff,hb,htw]

theorem compact_region_cube_bound (A : J → I → ℤ) (b : J → ℤ)
    (hcompact : IsCompact (region A b)) :
    ∃ B : ℝ, 0<B ∧ ∀ v ∈ region A b, ∀ i, |v i| ≤ B := by
  obtain ⟨B,hB,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  refine ⟨B,hB,fun v hv i=> ?_⟩
  exact (norm_le_pi_norm v i).trans (hbound v hv)

/-- Compactness discharges the pointedness condition required by the generic
integral-generator construction. -/
theorem homogeneousCone_height_zero (A : J → I → ℤ) (b : J → ℤ)
    (hcompact : IsCompact (region A b)) (hne : (region A b).Nonempty)
    (x : Option I → ℝ) (hx : x ∈ homogeneousCone A b) (hz : x none=0) : x=0 := by
  obtain ⟨B,hB,hbound⟩ := compact_region_cube_bound A b hcompact
  exact homogeneousCone_height_zero_of_cube A b B hB hbound hne x hx hz

/-- Literal closed-region lattice points in a scalar dilation. -/
def LatticePoints (A : J → I → ℤ) (b : J → ℤ) (N : ℕ) :=
  {u : I → ℤ // (fun i=>(u i:ℝ)) ∈ (N:ℝ) • region A b}

/-- Literal lattice points in a dilation of the ordinary interior. -/
def InteriorLatticePoints (A : J → I → ℤ) (b : J → ℤ) (N : ℕ) :=
  {u : I → ℤ // (fun i=>(u i:ℝ)) ∈ (N:ℝ) • interior (region A b)}

/-- Adding or removing the fixed integer height preserves every lattice coordinate. -/
def heightLatticeEquiv (D : Set (Option I → ℝ)) (W : Set (I → ℝ)) (N : ℕ)
    (hchar : ∀ u : I → ℤ, heightSlice (N:ℝ) (fun i=>(u i:ℝ)) ∈ D ↔
      (fun i=>(u i:ℝ)) ∈ W) :
    {u : I → ℤ // (fun i=>(u i:ℝ)) ∈ W} ≃
      {w : Option I → ℤ // w none=(N:ℤ) ∧ castLatticeVector w ∈ D} where
  toFun u := ⟨fun c=>c.elim (N:ℤ) u.val,rfl,by
    have he : castLatticeVector (fun c : Option I=>c.elim (N:ℤ) u.val) =
        heightSlice (N:ℝ) (fun i=>(u.val i:ℝ)) := by
      funext c
      cases c <;> simp [castLatticeVector,heightSlice]
    rw [he]
    exact (hchar u.val).mpr u.property⟩
  invFun w := ⟨fun i=>w.val (some i),by
    have he : castLatticeVector w.val =
        heightSlice (N:ℝ) (fun i=>(w.val (some i):ℝ)) := by
      funext c
      cases c <;> simp [castLatticeVector,heightSlice,w.property.1]
    have hm := w.property.2
    rw [he] at hm
    exact (hchar _).mp hm⟩
  left_inv _ := Subtype.ext rfl
  right_inv w := by
    apply Subtype.ext
    funext c
    cases c with
    | none => exact w.property.1.symm
    | some i => rfl

def closedConeLatticeEquiv (A : J → I → ℤ) (b : J → ℤ) (N : ℕ) (hN : 0<N) :
    LatticePoints A b N ≃
      {w : Option I → ℤ // w none=(N:ℤ) ∧ castLatticeVector w ∈ homogeneousCone A b} :=
  heightLatticeEquiv _ _ N (fun u=>positive_height_chart A b N (by exact_mod_cast hN) _)

def interiorConeLatticeEquiv (A : J → I → ℤ) (b : J → ℤ) (N : ℕ) (hN : 0<N) :
    InteriorLatticePoints A b N ≃
      {w : Option I → ℤ // w none=(N:ℤ) ∧
        castLatticeVector w ∈ interior (homogeneousCone A b : Set (Option I → ℝ))} :=
  heightLatticeEquiv _ _ N (fun u=>heightSlice_mem_interior_iff _ _
    (positive_height_chart A b) N (by exact_mod_cast hN) _)

/-- A literal coordinate bound is sufficient for the entire reciprocity construction. -/
theorem reciprocal_quasipolynomial_of_cube (A : J → I → ℤ) (b : J → ℤ)
    (B : ℝ) (hB : 0<B) (hbound : ∀ v ∈ region A b, ∀ i, |v i| ≤ B)
    (hne : (interior (region A b)).Nonempty) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0<N → Q.eval (N:ℤ) = (Nat.card (LatticePoints A b N):ℂ)) ∧
      (∀ N : ℕ, 0<N → Q.eval (-(N:ℤ)) =
        (-1:ℂ)^(Fintype.card I) * (Nat.card (InteriorLatticePoints A b N):ℂ)) := by
  have hregion : (region A b).Nonempty := hne.mono interior_subset
  obtain ⟨n,h,v,hh,hv,hcone⟩ := integral_halfspaces_uniform_rays
    (Finset.univ : Finset (Option J)) (homogeneousRow A b) none
    (fun x hx=>(mem_homogeneousCone_iff A b x).mp hx |>.1)
    (homogeneousCone_height_zero_of_cube A b B hB hbound hregion)
  have hc : finiteRayCone (fun i=>castLatticeVector (v i)) = homogeneousCone A b := hcone
  have hconeInterior : (interior (homogeneousCone A b : Set (Option I → ℝ))).Nonempty :=
    heightSlice_interior_nonempty _ _ (positive_height_chart A b) hne
  have hne' : (interior (finiteRayCone (fun i=>castLatticeVector (v i)) :
      Set (Option I → ℝ))).Nonempty := by rwa [hc]
  obtain ⟨Q,hQ,hR⟩ := finiteRayCone_reciprocal_quasipolynomial_of_interior_nonempty
    v none h hh hv hne'
  have hclosed (N : ℕ) (hN : 0<N) : LatticePoints A b N ≃ ConeLatticeSlice v none N :=
    (closedConeLatticeEquiv A b N hN).trans (Equiv.subtypeEquivRight (fun z=>by rw [hc]))
  have hinterior (N : ℕ) (hN : 0<N) : InteriorLatticePoints A b N ≃ ConeInteriorLatticeSlice v none N :=
    (interiorConeLatticeEquiv A b N hN).trans (Equiv.subtypeEquivRight (fun z=>by rw [hc]))
  have hd : Fintype.card (Option I)-1 = Fintype.card I := by
    rw [Fintype.card_option,Nat.add_sub_cancel]
  refine ⟨Q,?_,?_⟩
  · intro N hN
    rw [hQ N hN,← Nat.card_congr (hclosed N hN)]
  · intro N hN
    rw [hR N hN,hd,← Nat.card_congr (hinterior N hN)]

/-- Ehrhart–Macdonald reciprocity for any compact finite integral halfspace
region with nonempty ordinary interior, in its original integer lattice. -/
theorem reciprocal_quasipolynomial (A : J → I → ℤ) (b : J → ℤ)
    (hcompact : IsCompact (region A b)) (hne : (interior (region A b)).Nonempty) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0<N → Q.eval (N:ℤ) = (Nat.card (LatticePoints A b N):ℂ)) ∧
      (∀ N : ℕ, 0<N → Q.eval (-(N:ℤ)) =
        (-1:ℂ)^(Fintype.card I) * (Nat.card (InteriorLatticePoints A b N):ℂ)) := by
  obtain ⟨B,hB,hbound⟩ := compact_region_cube_bound A b hcompact
  exact reciprocal_quasipolynomial_of_cube A b B hB hbound hne

/-- The positive closed counts above are cardinalities of genuinely finite
integer slices, independently of the quasipolynomial identity. -/
theorem latticePoints_finite (A : J → I → ℤ) (b : J → ℤ)
    (hcompact : IsCompact (region A b)) (hne : (region A b).Nonempty)
    (N : ℕ) (hN : 0<N) : Finite (LatticePoints A b N) := by
  haveI : Finite {w : Option I → ℤ // w none=(N:ℤ) ∧
      castLatticeVector w ∈ homogeneousCone A b} :=
    integral_halfspaces_slice_finite (Finset.univ : Finset (Option J))
    (homogeneousRow A b) none
    (fun x hx=>(mem_homogeneousCone_iff A b x).mp hx |>.1)
    (homogeneousCone_height_zero A b hcompact hne) N
  exact Finite.of_equiv _ (closedConeLatticeEquiv A b N hN).symm

theorem interiorLatticePoints_finite (A : J → I → ℤ) (b : J → ℤ)
    (hcompact : IsCompact (region A b)) (hne : (region A b).Nonempty)
    (N : ℕ) (hN : 0<N) : Finite (InteriorLatticePoints A b N) := by
  have := latticePoints_finite A b hcompact hne N hN
  let f : InteriorLatticePoints A b N → LatticePoints A b N := fun u=>
    ⟨u.val,by
      obtain ⟨v,hv,he⟩ := u.property
      exact ⟨v,interior_subset hv,he⟩⟩
  apply Finite.of_injective f
  intro u v he
  apply Subtype.ext
  exact congrArg (fun z : LatticePoints A b N=>z.val) he

end IntegralHalfspaces
end EhrhartPoly.Geometry
