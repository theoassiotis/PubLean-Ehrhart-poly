import EhrhartPoly.SpPolynomialPort.SourceHalfOpenFan

/-! # All-rank rational Ehrhart constituents for the actual source region

The disjoint half-open source partition identifies the actual lattice
slice with a finite dependent sum of piece slices. Summing their
constructed constituent polynomials gives the global Ehrhart formula.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating
open Ehrhart Finset Polynomial
variable {k β : ℕ}

/-- Rational Ehrhart quasipolynomiality of the actual homogeneous source
lattice slices at every natural rank, including zero. -/
theorem sourceHomogeneousLatticePoints_quasipolynomial (hk : 0 < k) (hβ : 0 < β) :
    ∃ (h : ℕ) (hh : 0 < h) (E : Fin h → ℚ[X]), ∀ N : ℕ,
      (Nat.card (SourceHomogeneousLatticePoints hk hβ N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  obtain ⟨n,h,v,y,hh,_,hcone,_,_,hpartition,hfinite,hpiece⟩ :=
    sourceHomogeneousCone_halfOpen_partition hk hβ
  let F := lexicographicFanSupports (fun i => castLatticeVector (v i))
  have hp : ∀ S : F, ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
      (Nat.card (DirectionalLatticeSlice v S.val y none N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := fun S => hpiece S.val S.property
  choose E hE using hp
  have hcount (N : ℕ) :
      (Nat.card (SourceHomogeneousLatticePoints hk hβ N) : ℚ)=
        ∑ S : F, (E S ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
    let toSource : (Σ S : F, DirectionalLatticeSlice v S.val y none N) →
        SourceHomogeneousLatticePoints hk hβ N := fun p => ⟨p.2.val,p.2.property.1,by
      rw [← hcone]
      exact supportRayCone_le _ p.1.val p.2.property.2.1⟩
    have hbij : Function.Bijective toSource := by
      constructor
      · rintro ⟨S,p⟩ ⟨T,q⟩ he
        have hez := congrArg (fun z : SourceHomogeneousLatticePoints hk hβ N => z.val) he
        change p.val=q.val at hez
        obtain ⟨U,_,hunique⟩ := (hpartition (castLatticeVector p.val)).mp
          (toSource ⟨S,p⟩).property.2
        have hT : castLatticeVector p.val ∈ directionalConePiece
            (supportRayCone (fun i => castLatticeVector (v i)) T.val) y := by
          rw [hez]
          exact q.property.2
        have hST : S=T := (hunique S p.property.2).trans (hunique T hT).symm
        cases hST
        exact congrArg (Sigma.mk S) (Subtype.ext hez)
      · intro z
        obtain ⟨S,hS,_⟩ := (hpartition (castLatticeVector z.val)).mp z.property.2
        exact ⟨⟨S,⟨z.val,z.property.1,hS⟩⟩,rfl⟩
    haveI (S : F) : Finite (DirectionalLatticeSlice v S.val y none N) := hfinite S.val S.property N
    rw [← Nat.card_congr (Equiv.ofBijective toSource hbij),Nat.card_sigma,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun S _ => hE S N)
  refine ⟨h,hh,(fun a => ∑ S : F, E S a),fun N => ?_⟩
  rw [eval_finsetSum]
  exact hcount N

/-- The Ehrhart constituents count the paper's original free-coordinate
region, rather than an auxiliary cone unrelated to that region. -/
theorem sourceIntegerRegionPoints_quasipolynomial (hk : 0 < k) (hβ : 0 < β) :
    ∃ (h : ℕ) (hh : 0 < h) (E : Fin h → ℚ[X]), ∀ N : ℕ,
      (Nat.card (SourceIntegerRegionPoints hk hβ N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  obtain ⟨h,hh,E,hE⟩ := sourceHomogeneousLatticePoints_quasipolynomial hk hβ
  refine ⟨h,hh,E,fun N => ?_⟩
  rw [Nat.card_congr ((sourceHalfspaceLatticeEquiv hk hβ N).trans
    (sourceHalfspaceHomogeneousEquiv hk hβ N))]
  exact hE N

/-- All-rank Ehrhart quasipolynomiality for integer points in the exact
natural dilation of the paper's unit-rank region. -/
theorem sourceIntegerDilatedRegionPoints_quasipolynomial (hk : 0 < k) (hβ : 0 < β) :
    ∃ (h : ℕ) (hh : 0 < h) (E : Fin h → ℚ[X]), ∀ N : ℕ,
      (Nat.card (SourceIntegerDilatedRegionPoints hk hβ N) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  obtain ⟨h,hh,E,hE⟩ := sourceIntegerRegionPoints_quasipolynomial hk hβ
  refine ⟨h,hh,E,fun N => ?_⟩
  rw [← Nat.card_congr (sourceIntegerRegionDilatedEquiv hk hβ N)]
  exact hE N

/-- The literal printed constrained arrays have the same all-rank
constituent formula as the actual source lattice region. -/
theorem printedCount_quasipolynomial (hk : 0 < k) (hβ : 0 < β) :
    ∃ (h : ℕ) (hh : 0 < h) (E : Fin h → ℚ[X]), ∀ N : ℕ,
      (Nat.card (PrintedISp N k β) : ℚ)=
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  obtain ⟨h,hh,E,hE⟩ := sourceIntegerRegionPoints_quasipolynomial hk hβ
  refine ⟨h,hh,E,fun N => ?_⟩
  rw [Nat.card_congr (printedSourceIntegerRegionEquiv hk hβ N)]
  exact hE N

end BaileyKeating
