import EhrhartPoly.EhrhartPort.FullSpanFanCoordinates
import EhrhartPoly.EhrhartPort.IntegralSimplicialFan
import EhrhartPoly.EhrhartPort.HalfOpenConeReindex

/-! # All-rank lattice counts for the disjoint directional fan pieces -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ : Type} [Fintype κ] {n : ℕ}

def DirectionalLatticeSlice (v : Fin n → κ → ℤ) (S : Finset (Fin n)) (y : κ → ℝ)
    (height : κ) (N : ℕ) :=
  {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z ∈
    directionalConePiece (supportRayCone (fun i => castLatticeVector (v i)) S) y}

omit [Fintype κ] in
theorem mem_halfOpenIntegerRayCone_directional (v : Fin n → κ → ℤ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)))
    (hspan : supportRaySpan (fun i => castLatticeVector (v i)) S=⊤) (y : κ → ℝ) (z : κ → ℤ) :
    z ∈ halfOpenIntegerRayCone (integralSupportRayMatrix v S)
        (supportOpenFacet (fun i => castLatticeVector (v i)) S hS hspan y) ↔
      castLatticeVector z ∈ directionalConePiece
        (supportRayCone (fun i => castLatticeVector (v i)) S) y := by
  let e := supportRayEquiv (fun i => castLatticeVector (v i)) S hS hspan
  have hmap (c : S → ℝ) : realRayMap (integralSupportRayMatrix v S) c=e c := by
    rw [realRayMap_integralSupport]
    rfl
  rw [directionalConePiece_coordinates _ S hS hspan]
  constructor
  · rintro ⟨c,hc,he⟩
    rw [hmap] at he
    have hec : c=e.symm (castLatticeVector z) := by rw [← he,e.symm_apply_apply]
    simpa only [hec] using hc
  · intro hz
    refine ⟨e.symm (castLatticeVector z),hz,?_⟩
    rw [hmap,e.apply_symm_apply]

def directionalLatticeSliceEquiv (v : Fin n → κ → ℤ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)))
    (hspan : supportRaySpan (fun i => castLatticeVector (v i)) S=⊤)
    (y : κ → ℝ) (height : κ) (N : ℕ) :
    HalfOpenRaySlice (integralSupportRayMatrix v S)
        (supportOpenFacet (fun i => castLatticeVector (v i)) S hS hspan y) height N ≃
      DirectionalLatticeSlice v S y height N where
  toFun z := ⟨z.val.val,z.property,
    (mem_halfOpenIntegerRayCone_directional v S hS hspan y _).mp z.val.property⟩
  invFun z := ⟨⟨z.val,(mem_halfOpenIntegerRayCone_directional v S hS hspan y _).mpr z.property.2⟩,
    z.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype κ] in
theorem directionalLatticeSlice_isEmpty_of_span_ne_top (v : Fin n → κ → ℤ)
    (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
      supportRaySpan (fun i => castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i => castLatticeVector (v i)) S)
    (S : Finset (Fin n)) (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)))
    (hspan : supportRaySpan (fun i => castLatticeVector (v i)) S ≠ ⊤) (height : κ) (N : ℕ) :
    IsEmpty (DirectionalLatticeSlice v S y height N) := by
  refine ⟨fun z => ?_⟩
  apply hgeneric S hS hspan
  exact directionalConePiece_direction_mem _ (supportRaySpan (fun i => castLatticeVector (v i)) S)
    (fun _ hx => supportRayCone_mem_span _ S hx) z.property.2

theorem directionalLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0 < h) (hv : ∀ i, v i height=(h : ℤ)) (y : κ → ℝ) (hy : 0 < y height)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
      supportRaySpan (fun i => castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i => castLatticeVector (v i)) S)
    (S : Finset (Fin n)) (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)))
    (N : ℕ) : Finite (DirectionalLatticeSlice v S y height N) := by
  classical
  by_cases hspan : supportRaySpan (fun i => castLatticeVector (v i)) S=⊤
  · have hclosed := supportOpenFacet_exists_closed (fun i => castLatticeVector (v i)) S hS hspan
      height h (by exact_mod_cast hh) (fun i => by change (v i height : ℝ)=(h : ℝ); exact_mod_cast hv i) y hy
    haveI := halfOpenRaySlice_finite (integralSupportRayMatrix v S) _
      (lexicographicFanSupports_realRayMap_injective v hS) height h hh
      (fun i => hv i.val) hclosed N
    exact Finite.of_equiv _ (directionalLatticeSliceEquiv v S hS hspan y height N)
  · haveI := directionalLatticeSlice_isEmpty_of_span_ne_top v y hgeneric S hS hspan height N
    infer_instance

theorem directionalLatticeSlice_quasipolynomial (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0 < h) (hv : ∀ i, v i height=(h : ℤ)) (y : κ → ℝ) (hy : 0 < y height)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
      supportRaySpan (fun i => castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i => castLatticeVector (v i)) S)
    (S : Finset (Fin n)) (hS : S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i))) :
    ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
      (Nat.card (DirectionalLatticeSlice v S y height N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  by_cases hspan : supportRaySpan (fun i => castLatticeVector (v i)) S=⊤
  · have hclosed := supportOpenFacet_exists_closed (fun i => castLatticeVector (v i)) S hS hspan
      height h (by exact_mod_cast hh) (fun i => by change (v i height : ℝ)=(h : ℝ); exact_mod_cast hv i) y hy
    obtain ⟨E,hE⟩ := halfOpenRaySlice_quasipolynomial (integralSupportRayMatrix v S) _
      (lexicographicFanSupports_realRayMap_injective v hS) height h hh
      (fun i => hv i.val) hclosed
    refine ⟨E,fun N => ?_⟩
    rw [← Nat.card_congr (directionalLatticeSliceEquiv v S hS hspan y height N)]
    exact hE N
  · refine ⟨fun _ => 0,fun N => ?_⟩
    haveI := directionalLatticeSlice_isEmpty_of_span_ne_top v y hgeneric S hS hspan height N
    simp only [Nat.card_of_isEmpty,Nat.cast_zero,eval_zero]

end BaileyKeating.Ehrhart
