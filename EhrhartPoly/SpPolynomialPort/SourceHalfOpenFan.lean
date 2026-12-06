import EhrhartPoly.SpPolynomialPort.SourceGenericDirection
import EhrhartPoly.EhrhartPort.DirectionalLatticeCounts

/-! # Disjoint half-open source pieces with all-rank lattice counts

The perturbation direction is constructed inside the actual source cone.
Every point belongs to exactly one directional fan piece, and every
piece has finite, all-rank quasipolynomial lattice-height counts.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating
open Ehrhart Polynomial
variable {k β : ℕ}

/-- A disjoint source-cone partition and actual all-rank counts for each
piece. In particular, the origin is assigned to exactly one piece. -/
theorem sourceHomogeneousCone_halfOpen_partition (hk : 0 < k) (hβ : 0 < β) :
    ∃ (n h : ℕ) (v : Fin n → Option (SourceFreeCell k β) → ℤ)
      (y : Option (SourceFreeCell k β) → ℝ) (hh : 0 < h),
      (∀ i, v i none=(h : ℤ)) ∧
      integralRayCone v=sourceHomogeneousCone hk hβ ∧
      y ∈ sourceHomogeneousCone hk hβ ∧ 0 < y none ∧
      (∀ x, x ∈ sourceHomogeneousCone hk hβ ↔
        ∃! S : {S // S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i))},
          x ∈ directionalConePiece (supportRayCone (fun i => castLatticeVector (v i)) S.val) y) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)), ∀ N : ℕ,
        Finite (DirectionalLatticeSlice v S y none N)) ∧
      (∀ S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)),
        ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
          (Nat.card (DirectionalLatticeSlice v S y none N) : ℚ)=
            (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ)) := by
  classical
  obtain ⟨n,h,v,hh,hheight,hcone⟩ := sourceHomogeneousCone_uniform_integer_generators hk hβ
  obtain ⟨y,hy,hyp,hgeneric⟩ := sourceHomogeneousCone_generic_direction hk hβ
    (fun i => castLatticeVector (v i))
  have hv : ∀ i, castLatticeVector (v i) none=(h : ℝ) := by
    intro i
    change (v i none : ℝ)=(h : ℝ)
    exact_mod_cast hheight i
  have hycone : y ∈ finiteRayCone (fun i => castLatticeVector (v i)) := by
    change y ∈ integralRayCone v
    rwa [hcone]
  refine ⟨n,h,v,y,hh,hheight,hcone,hy,hyp,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have hxcone : x ∈ finiteRayCone (fun i => castLatticeVector (v i)) := by
        change x ∈ integralRayCone v
        rwa [hcone]
      obtain ⟨S,hS,hxS⟩ := lexicographicFan_directional_piece_cover _ none h
        (by exact_mod_cast hh) hv hxcone hycone
      refine ⟨⟨S,hS⟩,hxS,fun T hxT => ?_⟩
      exact Subtype.ext (lexicographicFan_directional_piece_unique _ y hgeneric T.property hS hxT hxS)
    · rintro ⟨S,hxS,_⟩
      rw [← hcone]
      exact supportRayCone_le _ S.val hxS.1
  · intro S hS N
    exact directionalLatticeSlice_finite v none h hh hheight y hyp hgeneric S hS N
  · intro S hS
    exact directionalLatticeSlice_quasipolynomial v none h hh hheight y hyp hgeneric S hS

end BaileyKeating
