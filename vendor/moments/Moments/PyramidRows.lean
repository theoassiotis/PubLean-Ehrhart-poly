import Moments.PyramidCoefficient
import Moments.ProductCoordinates

namespace Moments.Pyramid
open Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The independent positions of a single row, before any artificial renumbering. -/
abbrev FreePosition (k β : ℕ) (hβ : 0<β) (r : Level (k*β)) :=
  {i : Fin (rowLength (k*β) r.val.val) //
    ∀ s : Lattice.Diagonal k, (coefficientSystem k β hβ).pivot s≠⟨r,i⟩}

/-- Global free coordinates grouped according to their row. -/
def freeRowsEquiv (k β : ℕ) (hβ : 0<β) :
    (coefficientSystem k β hβ).Free ≃ ((r : Level (k*β)) × FreePosition k β hβ r) where
  toFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  invFun p := ⟨⟨p.1,p.2.val⟩,p.2.property⟩
  left_inv p := rfl
  right_inv p := rfl

/-- Reindexing and currying are both literal coordinate permutations. -/
def splitFreeRows (k β : ℕ) (hβ : 0<β) :
    ((coefficientSystem k β hβ).Free → ℝ) ≃ᵐ
      ((r : Level (k*β)) → FreePosition k β hβ r → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (freeRowsEquiv k β hβ)).trans
    (MeasurableEquiv.piCurry (fun (r : Level (k*β)) (_ : FreePosition k β hβ r) => ℝ))

 theorem splitFreeRows_preserving (k β : ℕ) (hβ : 0<β) :
    MeasurePreserving (splitFreeRows k β hβ) volume volume :=
  Coordinates.piCurry_preserving.comp (volume_measurePreserving_piCongrLeft
    (fun _ => ℝ) (freeRowsEquiv k β hβ))

@[simp] theorem splitFreeRows_symm_apply (k β : ℕ) (hβ : 0<β)
    (v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ)
    (p : (coefficientSystem k β hβ).Free) :
    (splitFreeRows k β hβ).symm v p=v p.val.1 ⟨p.val.2,p.property⟩ := rfl

/-- Exact criterion for whether a row coordinate is free. -/
theorem freePosition_iff (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (i : Fin (rowLength (k*β) r.val.val)) :
    (∀ s : Lattice.Diagonal k, (coefficientSystem k β hβ).pivot s≠⟨r,i⟩) ↔
      (∀ s : Lattice.Diagonal k, selectedLevel k β hβ s=r → i.val≠0) := by
  constructor
  · intro h s hs hi
    apply h s
    rw [coefficientSystem_pivot]
    subst r
    exact congrArg (fun j => (⟨selectedLevel k β hβ s,j⟩ : Cell (k*β))) (Fin.ext hi.symm)
  · intro h s he
    have hr := congrArg Sigma.fst he
    rw [coefficientSystem_pivot_level] at hr
    have hi := congrArg (fun p : Cell (k*β) => p.2.val) he
    rw [coefficientSystem_pivot_position] at hi
    exact h s hr hi.symm

/-- Regrouped independent-coordinate coefficient integral, with every pivot
restored before testing the literal bounded two-chain inequalities. -/
theorem leadingCoefficient_eq_rowIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ,
        if Shape ((coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ))
          ((splitFreeRows k β hβ).symm v)) then (1:ℝ) else 0 := by
  rw [leadingCoefficient_eq_pyramidIntegral]
  exact ((splitFreeRows_preserving k β hβ).symm (splitFreeRows k β hβ)).integral_comp'
    (fun v => if Shape ((coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ)) v)
      then (1:ℝ) else 0) |>.symm

end
end Moments.Pyramid
