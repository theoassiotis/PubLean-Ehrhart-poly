import EhrhartPoly.EhrhartPort.ClosedFanEhrhart
import EhrhartPoly.EhrhartPort.UniformHeightRays

/-! # Positive-rank Ehrhart theory for bounded rational cone slices

The fan and every residue polynomial are constructed from integral rays.
Inclusion-exclusion handles common faces in arbitrary ambient codimension.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ : Type} [Fintype κ] {n : ℕ}

def closedFanSliceFinset (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ))
    (S : {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))}) (N : ℕ) :
    Finset (κ → ℤ) :=
  (show ({z : κ → ℤ | z height=(N : ℤ) ∧
    castLatticeVector z∈supportRayCone (fun i => castLatticeVector (v i)) S.val} : Set _).Finite from
    Set.finite_coe_iff.mp (supportLatticeSlice_finite v height h hh hv S.val S.property N)).toFinset

theorem mem_closedFanSliceFinset (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ))
    (S : {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))}) (N : ℕ) (z : κ → ℤ) :
    z∈closedFanSliceFinset v height h hh hv S N ↔
      z height=(N : ℤ) ∧ castLatticeVector z∈supportRayCone (fun i => castLatticeVector (v i)) S.val := by
  rw [closedFanSliceFinset,Set.Finite.mem_toFinset]
  rfl

theorem card_closedFanSliceFinset (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ))
    (S : {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))}) (N : ℕ) :
    (closedFanSliceFinset v height h hh hv S N).card=Nat.card (SupportLatticeSlice v S.val height N) := by
  change _=Nat.card ({z : κ → ℤ | z height=(N : ℤ) ∧
    castLatticeVector z∈supportRayCone (fun i => castLatticeVector (v i)) S.val} : Set _)
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_eq_toFinset_card
    ({z : κ → ℤ | z height=(N : ℤ) ∧ castLatticeVector z∈supportRayCone (fun i => castLatticeVector (v i)) S.val} : Set _)
    (Set.finite_coe_iff.mp (supportLatticeSlice_finite v height h hh hv S.val S.property N))).symm

theorem closedFanSliceFinset_inf' (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ))
    (t : Finset {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))})
    (ht : t.Nonempty) (N : ℕ) :
    t.inf' ht (fun S => closedFanSliceFinset v height h hh hv S N)=
      closedFanSliceFinset v height h hh hv
        ⟨t.inf' ht (fun S => S.val),fan_support_inf'_mem _ t ht⟩ N := by
  classical
  ext z
  rw [Finset.mem_inf' ht,mem_closedFanSliceFinset,← fan_cone_inf' _ t ht,
    Finset.inf'_eq_inf,Submodule.mem_finsetInf]
  simp only [mem_closedFanSliceFinset]
  constructor
  · intro hz
    obtain ⟨S,hS⟩ := ht
    exact ⟨(hz S hS).1,fun T hT => (hz T hT).2⟩
  · rintro ⟨hz,hmem⟩ S hS
    exact ⟨hz,hmem S hS⟩

theorem integralRayCone_quasipolynomial_pos (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ)) :
    ∃ E : Fin h → ℚ[X],∀ N : ℕ,0<N →
      (Nat.card {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v} : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  let F := {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))}
  have hpieces : ∀ S : F,∃ E : Fin h → ℚ[X],∀ N : ℕ,0<N →
      ((closedFanSliceFinset v height h hh hv S N).card : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
    intro S
    obtain ⟨E,hE⟩ := supportLatticeSlice_quasipolynomial_pos v height h hh hv S.val S.property
    exact ⟨E,fun N hN => by rw [card_closedFanSliceFinset]; exact hE N hN⟩
  choose E hE using hpieces
  let T := (Finset.univ : Finset F).powerset.filter (·.Nonempty)
  let meetSupport (t : T) : F :=
    ⟨t.val.inf' (Finset.mem_filter.mp t.property).2 (fun S => S.val),
      fan_support_inf'_mem _ t.val (Finset.mem_filter.mp t.property).2⟩
  refine ⟨fun a => ∑ t : T,Polynomial.C ((-1 : ℚ)^(t.val.card+1))*E (meetSupport t) a,?_⟩
  intro N hN
  let f : F → Finset (κ → ℤ) := fun S => closedFanSliceFinset v height h hh hv S N
  have hset : ({z : κ → ℤ | z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v} : Set _)=
      (↑(Finset.univ.biUnion f) : Set _) := by
    ext z
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_biUnion,Finset.mem_univ,true_and]
    unfold integralRayCone
    rw [lexicographicFanSupports_cover (fun i => castLatticeVector (v i)) height (h : ℝ)
      (by exact_mod_cast hh) (fun i => by change (v i height : ℝ)=(h : ℝ); exact_mod_cast hv i)]
    constructor
    · rintro ⟨hz,S,hS,hmem⟩
      exact ⟨⟨S,hS⟩,(mem_closedFanSliceFinset _ _ _ _ _ _ _ _).mpr ⟨hz,hmem⟩⟩
    · rintro ⟨S,hz⟩
      have hh' := (mem_closedFanSliceFinset _ _ _ _ _ _ _ _).mp hz
      exact ⟨hh'.1,S.val,S.property,hh'.2⟩
  have hcard : Nat.card {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v}=
      (Finset.univ.biUnion f).card := by
    change Nat.card ({z : κ → ℤ | z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v} : Set _)=_
    rw [hset,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  rw [hcard,eval_finsetSum]
  have hincl := Finset.inclusion_exclusion_sum_biUnion (Finset.univ : Finset F) f (fun _ => (1 : ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hincl
  rw [hincl]
  apply Finset.sum_congr rfl
  intro t _
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,eval_mul,eval_C]
  congr 1
  rw [closedFanSliceFinset_inf']
  exact hE (meetSupport t) N hN

theorem integralRayCone_slice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ)) (N : ℕ) :
    Finite {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v} := by
  classical
  let F := {S // S∈lexicographicFanSupports (fun i => castLatticeVector (v i))}
  haveI (S : F) : Finite (SupportLatticeSlice v S.val height N) :=
    supportLatticeSlice_finite v height h hh hv S.val S.property N
  let f : (Σ S : F,SupportLatticeSlice v S.val height N) →
      {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈integralRayCone v} :=
    fun p => ⟨p.2.val,p.2.property.1,supportRayCone_le _ p.1.val p.2.property.2⟩
  apply Finite.of_surjective f
  intro z
  obtain ⟨S,hS,hz⟩ := (lexicographicFanSupports_cover (fun i => castLatticeVector (v i))
    height (h : ℝ) (by exact_mod_cast hh)
    (fun i => by change (v i height : ℝ)=(h : ℝ); exact_mod_cast hv i) _).mp z.property.2
  exact ⟨⟨⟨S,hS⟩,⟨z.val,z.property.1,hz⟩⟩,rfl⟩

end BaileyKeating.Ehrhart
