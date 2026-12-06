import EhrhartPoly.EhrhartPort.IntegralSimplicialFan
import EhrhartPoly.EhrhartPort.HalfOpenConeReindex
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! # Positive-height Ehrhart constituents for closed fans of every dimension

Closed simplicial pieces are combined by inclusion-exclusion. No ambient
interior or full-span hypothesis is needed. The zero-ray piece is counted
as zero at positive height, keeping the rank-zero convention separate.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ : Type} [Fintype κ] {n : ℕ}

def SupportLatticeSlice (v : Fin n → κ → ℤ) (S : Finset (Fin n)) (height : κ) (N : ℕ) :=
  {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈supportRayCone (fun i => castLatticeVector (v i)) S}

def closedSupportSliceEquiv (v : Fin n → κ → ℤ) (S : Finset (Fin n)) (height : κ) (N : ℕ) :
    HalfOpenRaySlice (integralSupportRayMatrix v S) (fun _ => false) height N ≃
      SupportLatticeSlice v S height N where
  toFun z := ⟨z.val.val,z.property,(mem_integerRayCone_integralSupport v S _).mp (by
    simpa only [halfOpenCoefficient, halfOpenIntegerRayCone,integerRayCone,Bool.false_eq_true,if_false] using z.val.property)⟩
  invFun z := ⟨⟨z.val,by
    simpa only [halfOpenCoefficient, halfOpenIntegerRayCone,integerRayCone,Bool.false_eq_true,if_false] using
      (mem_integerRayCone_integralSupport v S _).mpr z.property.2⟩,z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype κ] in
theorem supportLatticeSlice_empty_zero (v : Fin n → κ → ℤ) (height : κ) (N : ℕ)
    (z : SupportLatticeSlice v ∅ height N) : z.val=0 := by
  have hx := z.property.2
  obtain ⟨c,hc,hout⟩ := (mem_supportRayCone_iff _ ∅ _).mp hx
  have hc0 : c=0 := funext (fun i => hout i (Finset.notMem_empty i))
  have he := hc.2
  rw [hc0,map_zero] at he
  funext i
  have hi := congrFun he i
  change 0=(z.val i : ℝ) at hi
  exact_mod_cast hi.symm

theorem supportLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ)) (S : Finset (Fin n))
    (hS : S∈lexicographicFanSupports (fun i => castLatticeVector (v i))) (N : ℕ) :
    Finite (SupportLatticeSlice v S height N) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨i,hi⟩ := hne
    haveI := halfOpenRaySlice_finite (integralSupportRayMatrix v S) (fun _ => false)
      (lexicographicFanSupports_realRayMap_injective v hS) height h hh (fun i => hv i.val)
      ⟨⟨i,hi⟩,rfl⟩ N
    exact Finite.of_equiv _ (closedSupportSliceEquiv v S height N)
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    haveI : Subsingleton (SupportLatticeSlice v ∅ height N) :=
      ⟨fun z w => Subtype.ext ((supportLatticeSlice_empty_zero v height N z).trans
        (supportLatticeSlice_empty_zero v height N w).symm)⟩
    infer_instance

theorem supportLatticeSlice_quasipolynomial_pos (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i,v i height=(h : ℤ)) (S : Finset (Fin n))
    (hS : S∈lexicographicFanSupports (fun i => castLatticeVector (v i))) :
    ∃ E : Fin h → ℚ[X],∀ N : ℕ,0<N → (Nat.card (SupportLatticeSlice v S height N) : ℚ)=
      (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨i,hi⟩ := hne
    obtain ⟨E,hE⟩ := halfOpenRaySlice_quasipolynomial (integralSupportRayMatrix v S) (fun _ => false)
      (lexicographicFanSupports_realRayMap_injective v hS) height h hh (fun i => hv i.val)
      ⟨⟨i,hi⟩,rfl⟩
    refine ⟨E,fun N _ => ?_⟩
    rw [← Nat.card_congr (closedSupportSliceEquiv v S height N)]
    exact hE N
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    refine ⟨fun _ => 0,?_⟩
    intro N hN
    haveI : IsEmpty (SupportLatticeSlice v ∅ height N) := ⟨fun z => by
      have hz := congrFun (supportLatticeSlice_empty_zero v height N z) height
      rw [z.property.1] at hz
      change (N : ℤ)=0 at hz
      omega⟩
    simp only [Nat.card_of_isEmpty,Nat.cast_zero,eval_zero]

omit [Fintype κ] in
theorem fan_support_inf'_mem (v : Fin n → κ → ℝ)
    (t : Finset {S // S∈lexicographicFanSupports v}) (ht : t.Nonempty) :
    t.inf' ht (fun S => S.val)∈lexicographicFanSupports v := by
  obtain ⟨S,hS⟩ := ht
  exact lexicographicFanSupports_subset v S.property (Finset.inf'_le (fun S => S.val) hS)

omit [Fintype κ] in
theorem fan_cone_inf' (v : Fin n → κ → ℝ)
    (t : Finset {S // S∈lexicographicFanSupports v}) (ht : t.Nonempty) :
    t.inf' ht (fun S => supportRayCone v S.val)=supportRayCone v (t.inf' ht (fun S => S.val)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | @insert S t hnot ih =>
    by_cases hne : t.Nonempty
    · rw [Finset.inf'_insert hne,Finset.inf'_insert hne,ih hne]
      exact lexicographicFanSupports_inter v S.property (fan_support_inf'_mem v t hne)
    · have he : t=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst t
      simp only [insert_empty_eq, inf'_singleton]

end BaileyKeating.Ehrhart
