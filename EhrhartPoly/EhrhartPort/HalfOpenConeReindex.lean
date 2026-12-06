import EhrhartPoly.EhrhartPort.HalfOpenConeEhrhart

/-! # Half-open lattice counts with an arbitrary finite ray index -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {ι κ J : Type*} [Fintype ι] [Fintype J]

def reindexedRayMatrix (A : Matrix κ ι ℤ) (e : J ≃ ι) : Matrix κ J ℤ := fun j i => A j (e i)

theorem realRayMap_reindex (A : Matrix κ ι ℤ) (e : J ≃ ι) (c : J → ℝ) :
    realRayMap (reindexedRayMatrix A e) c=realRayMap A (fun i => c (e.symm i)) := by
  ext j
  change (∑ i : J, (A j (e i) : ℝ)*c i)=(∑ i : ι, (A j i : ℝ)*c (e.symm i))
  simpa only [Equiv.symm_apply_apply] using
    e.sum_comp (fun i => (A j i : ℝ)*c (e.symm i))

theorem realRayMap_reindex_injective (A : Matrix κ ι ℤ) (e : J ≃ ι)
    (hA : Function.Injective (realRayMap A)) :
    Function.Injective (realRayMap (reindexedRayMatrix A e)) := by
  intro c d he
  rw [realRayMap_reindex,realRayMap_reindex] at he
  have hc := hA he
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun hc (e i)

theorem mem_halfOpenIntegerRayCone_reindex (A : Matrix κ ι ℤ) (o : ι → Bool)
    (e : J ≃ ι) (z : κ → ℤ) :
    z ∈ halfOpenIntegerRayCone (reindexedRayMatrix A e) (fun i => o (e i)) ↔
      z ∈ halfOpenIntegerRayCone A o := by
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨(fun i => c (e.symm i)),fun i => ?_,?_⟩
    · simpa only [Equiv.apply_symm_apply] using hc (e.symm i)
    · rw [← realRayMap_reindex]
      exact he
  · rintro ⟨c,hc,he⟩
    refine ⟨(fun i => c (e i)),fun i => hc (e i),?_⟩
    rw [realRayMap_reindex]
    simpa only [Equiv.apply_symm_apply] using he

def HalfOpenRaySlice (A : Matrix κ ι ℤ) (o : ι → Bool) (height : κ) (N : ℕ) :=
  {z : halfOpenIntegerRayCone A o // z.val height=(N : ℤ)}

def halfOpenRaySliceReindexEquiv (A : Matrix κ ι ℤ) (o : ι → Bool)
    (e : J ≃ ι) (height : κ) (N : ℕ) :
    HalfOpenRaySlice (reindexedRayMatrix A e) (fun i => o (e i)) height N ≃
      HalfOpenRaySlice A o height N where
  toFun z := ⟨⟨z.val.val,(mem_halfOpenIntegerRayCone_reindex A o e _).mp z.val.property⟩,z.property⟩
  invFun z := ⟨⟨z.val.val,(mem_halfOpenIntegerRayCone_reindex A o e _).mpr z.val.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype J] in
theorem halfOpenRaySlice_finite [Fintype κ] (A : Matrix κ ι ℤ) (o : ι → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) (N : ℕ) :
    Finite (HalfOpenRaySlice A o height N) := by
  classical
  obtain ⟨i,hi⟩ := hclosed
  haveI : Nonempty ι := ⟨i⟩
  let d := Fintype.card ι-1
  have hd : d+1=Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (d+1) ≃ ι := (finCongr hd).trans (Fintype.equivFin ι).symm
  haveI : Finite (HalfOpenRaySlice (reindexedRayMatrix A e) (fun i => o (e i)) height N) :=
    halfOpenConeHeightFiber_finite (reindexedRayMatrix A e) (fun i => o (e i))
      (realRayMap_reindex_injective A e hA) height h hh (fun i => hheight (e i))
      ⟨e.symm i,by simpa only [Equiv.apply_symm_apply] using hi⟩ N
  exact Finite.of_equiv _ (halfOpenRaySliceReindexEquiv A o e height N)

omit [Fintype J] in
theorem halfOpenRaySlice_quasipolynomial [Fintype κ] (A : Matrix κ ι ℤ) (o : ι → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) :
    ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
      (Nat.card (HalfOpenRaySlice A o height N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  obtain ⟨i,hi⟩ := hclosed
  haveI : Nonempty ι := ⟨i⟩
  let d := Fintype.card ι-1
  have hd : d+1=Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (d+1) ≃ ι := (finCongr hd).trans (Fintype.equivFin ι).symm
  obtain ⟨E,hE⟩ := halfOpenConeHeightFiber_quasipolynomial (reindexedRayMatrix A e)
    (fun i => o (e i)) (realRayMap_reindex_injective A e hA) height h hh
    (fun i => hheight (e i)) ⟨e.symm i,by simpa only [Equiv.apply_symm_apply] using hi⟩
  refine ⟨E,fun N => ?_⟩
  rw [← Nat.card_congr (halfOpenRaySliceReindexEquiv A o e height N)]
  exact hE N

end BaileyKeating.Ehrhart
