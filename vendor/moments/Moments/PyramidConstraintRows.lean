import Moments.PyramidRowSlices

namespace Moments.Pyramid
open Finset
noncomputable section

/-- The selected row has twice its prescribed N=1 mass. -/
theorem selected_rowLength (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    rowLength (k*β) (selectedLevel k β hβ s).val.val=
      2*(min (s.val+1) (k-(s.val+1))*β) := by
  have hs := Lattice.diagonal_range s
  rw [selectedLevel_val]
  unfold rowLength
  by_cases hc : 2*(s.val+1)≤k
  · have hm : 2*(s.val+1)*β≤k*β := Nat.mul_le_mul_right β hc
    rw [if_pos hm,Nat.min_eq_left (by omega)]
    ring
  · have hm : ¬2*(s.val+1)*β≤k*β := by
      intro h
      have h' := Nat.le_of_mul_le_mul_right h hβ
      exact hc h'
    rw [if_neg hm,Nat.min_eq_right (by omega)]
    have hadd := Nat.sub_add_cancel (show s.val+1≤k by omega)
    have hp : 2*(k-(s.val+1))*β+2*(s.val+1)*β=2*(k*β) := by nlinarith
    have he : 2*((k-(s.val+1))*β)=2*(k-(s.val+1))*β := by ring
    omega

/-- The paper's lower and upper mass families are the same distinct list of
selected rows, paired by s ↦ k-2-s. -/
theorem selected_mass (k β : ℕ) (s : Lattice.Diagonal k) :
    Lattice.weight k β s=
      if 2*(s.val+1)≤k then ((s.val+1)*β:ℕ) else ((k-(s.val+1))*β:ℕ) := by
  unfold Lattice.weight
  split_ifs with h
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

/-- For k=1 there are no row-sum constraints at all. -/
theorem one_no_selected (β : ℕ) (hβ : 0<β) (r : Level (1*β)) :
    ¬∃ s : Lattice.Diagonal 1,selectedLevel 1 β hβ s=r := by
  rintro ⟨s,_⟩
  exact Fin.elim0 s

/-- The middle constrained row for even k is represented by one index. -/
def middleIndex (l : ℕ) (hl : 0<l) : Lattice.Diagonal (2*l) := ⟨l-1,by omega⟩

 theorem selected_middle (l β : ℕ) (hl : 0<l) (hβ : 0<β) :
    (selectedLevel (2*l) β hβ (middleIndex l hl)).val.val=(2*l)*β := by
  rw [selectedLevel_val]
  change 2*(l-1+1)*β=(2*l)*β
  rw [Nat.sub_add_cancel hl]

 theorem selected_middle_unique (l β : ℕ) (hl : 0<l) (hβ : 0<β)
    (s : Lattice.Diagonal (2*l))
    (hs : (selectedLevel (2*l) β hβ s).val.val=(2*l)*β) :
    s=middleIndex l hl := by
  apply selectedLevel_injective (2*l) β hβ
  apply Subtype.ext
  apply Fin.ext
  rw [hs,selected_middle]

 theorem selected_middle_mass (l β : ℕ) (hl : 0<l) :
    Lattice.weight (2*l) β (middleIndex l hl)=(l*β:ℕ) := by
  unfold Lattice.weight middleIndex
  simp only [Nat.sub_add_cancel hl]
  have h : 2*l-l=l := by omega
  rw [h,Nat.min_self]

end
end Moments.Pyramid
