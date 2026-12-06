import Moments.PyramidStrictCuts

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
noncomputable section

local instance twoDiagonalUnique : Unique (Lattice.Diagonal 2) where
  default := 0
  uniq s := Fin.ext (by have := s.isLt; omega)

 theorem two_row_count (β : ℕ) (hβ : 0<β) : (2*β-1)+1=2*β :=
  Nat.sub_add_cancel (by omega)

 theorem two_cut_length (β : ℕ) (hβ : 0<β) :
    rowLength (2*β) (chainLevelEquiv 2 β
      (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) 0)).val.val=(2*β-1)+1 := by
  change rowLength (2*β) (1*(2*β))=(2*β-1)+1
  rw [one_mul]
  unfold rowLength
  rw [if_pos (le_refl _)]
  exact (two_row_count β hβ).symm

/-- The sole k=2 cut is its actual middle row of length 2β. -/
def twoCutsEquiv (β : ℕ) (hβ : 0<β) : CutRows 2 β hβ ≃ᵐ Row ((2*β-1)+1) :=
  (MeasurableEquiv.piUnique (fun s : Lattice.Diagonal 2 =>
    ChainRow 2 β (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s))).trans
      (rowCastEquiv (two_cut_length β hβ))

 theorem twoCutsEquiv_apply (β : ℕ) (hβ : 0<β) (a : CutRows 2 β hβ) :
    twoCutsEquiv β hβ a=castRow (two_cut_length β hβ) (a 0) := by
  funext i
  rfl

 theorem rowSliceMeasure_selected_map_at (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    (r : Level (k*β)) (hr : selectedLevel k β hβ s=r)
    {n : ℕ} (hn : rowLength (k*β) r.val.val=n+1) :
    Measure.map (castRow hn) (rowSliceMeasure k β hβ r)=Slices.sumMeasure n (Lattice.weight k β s:ℝ) := by
  subst r
  exact rowSliceMeasure_selected_map k β hβ s hn

 theorem twoCutsEquiv_preserving (β : ℕ) (hβ : 0<β) :
    MeasurePreserving (twoCutsEquiv β hβ)
      (Measure.pi (fun s => chainRowMeasure 2 β hβ
        (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)))
      (Slices.sumMeasure (2*β-1) (β:ℝ)) := by
  have h1 := measurePreserving_piUnique (fun s : Lattice.Diagonal 2 => chainRowMeasure 2 β hβ
    (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s))
  have h2 : MeasurePreserving (rowCastEquiv (two_cut_length β hβ))
      (chainRowMeasure 2 β hβ (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) 0))
      (Slices.sumMeasure (2*β-1) (β:ℝ)) := by
    refine ⟨(rowCastEquiv _).measurable,?_⟩
    have he : (rowCastEquiv (two_cut_length β hβ) :
        ChainRow 2 β (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) 0) →
        Row ((2*β-1)+1))=castRow (two_cut_length β hβ) := by funext x i; rfl
    rw [he]
    have hmap := rowSliceMeasure_selected_map_at 2 β hβ 0 _
      (chainLevel_cut 2 β hβ 0).symm (two_cut_length β hβ)
    have hw : (Lattice.weight 2 β 0:ℝ)=(β:ℝ) := by norm_num [Lattice.weight]
    rw [hw] at hmap
    exact hmap
  exact h2.comp h1

 theorem unitChamber_castRow_iff {n p : ℕ} (h : n=p) (x : Row n) :
    UnitChamber (castRow h x) ↔ UnitChamber x := by
  cases h
  have he : castRow rfl x=x := by funext i; rfl
  rw [he]

 theorem twoCutsEquiv_unit (β : ℕ) (hβ : 0<β) (a : CutRows 2 β hβ) :
    (∀ s,UnitChamber (a s)) ↔ UnitChamber (twoCutsEquiv β hβ a) := by
  rw [twoCutsEquiv_apply,unitChamber_castRow_iff]
  constructor
  · intro h; exact h 0
  · intro h s
    have hs : s=0 := Fin.ext (by have := s.isLt; omega)
    subst s
    exact h

end
end Moments.Pyramid
