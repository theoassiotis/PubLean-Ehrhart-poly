import Moments.PyramidRightCoordinates

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
noncomputable section

 theorem rightCut_value (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (j : ℕ) (hjk : j<k)
    (hl : j*(2*β)≤k*β) (c : ℕ) :
    rowEntry (rightCut k β hβ a j hjk hl) c=
      value (joinCutRows k β hβ a v) (2*(k*β)-j*(2*β)) c := by
  by_cases hj : j=0
  · subst j
    simp only [rightCut,dif_pos rfl,Nat.zero_mul,Nat.sub_zero,rowEntry,value]
    simp
  · let s : Lattice.Diagonal k := ⟨k-j-1,by omega⟩
    have he : s.val+1=k-j := Nat.sub_add_cancel (by omega)
    have href : 2*(k*β)-j*(2*β)=(k-j)*(2*β) := by
      have h := reflected_cut_level k β j (by omega)
      omega
    have hv := value_joinCutRows_cut k β hβ a v s c
    rw [he,← href] at hv
    rw [hv]
    simp only [rightCut,dif_neg hj,rowEntry_castRow]
    rfl

 theorem rightBlockEquiv_entry (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) (v : BlockRows k β hβ b) (j : Fin (2*β-1)) (c : ℕ) :
    rowEntry (rightBlockEquiv k β hβ b hr v j) c=rowEntry (v j.rev) c :=
  rowEntry_castRow (rightBlock_rowLength k β hβ b hr j) (v j.rev) c

 theorem rightBlock_reflected_level (k β : ℕ) (hβ : 0<β) (b : Fin k) (j : Fin (2*β-1)) :
    2*(k*β)-((k-b.val-1)*(2*β)+j.val+1)=b.val*(2*β)+j.rev.val+1 := by
  have hj := j.isLt
  have hjr := Fin.val_rev j
  have hk := b.isLt
  have hsum : (k-b.val-1)*(2*β)+(b.val+1)*(2*β)=2*(k*β) := by
    have h := reflected_cut_level k β (b.val+1) (by omega)
    have he : k-b.val-1=k-(b.val+1) := by omega
    simpa only [he] using h
  have he : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  omega

/-- Reversing the absolute levels of a decreasing block restores the standard
smaller-row-first GT interlacing convention. -/
theorem right_rowAt_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) (v : BlockRows k β hβ b) (q c : ℕ)
    (hq : (k-b.val-1)*(2*β)≤q) (hqt : q≤(k-b.val-1)*(2*β)+(2*β-1)+1) :
    rowEntry (rowAt (rightBottom k β hβ a b hr) (rightTop k β hβ a b hr)
      (rightBlockEquiv k β hβ b hr v) q) c=
      value (joinCutRows k β hβ a (Pi.single b v)) (2*(k*β)-q) c := by
  classical
  by_cases hq0 : q=(k-b.val-1)*(2*β)
  · subst q
    rw [rowAt_bottom]
    exact rightCut_value k β hβ a _ (k-b.val-1) _ _ c
  by_cases hqtop : q=(k-b.val-1)*(2*β)+(2*β-1)+1
  · subst q
    rw [rowAt_top]
    unfold rightTop
    rw [rowEntry_castRow,rightCut_value]
    have he : (k-b.val)*(2*β)=(k-b.val-1)*(2*β)+(2*β-1)+1 := by
      have hk := b.isLt
      have hs := Nat.sub_add_cancel (show 1≤2*β by omega)
      have h := Nat.sub_add_cancel (show 1≤k-b.val by omega)
      have hp : (k-b.val)*(2*β)=(k-b.val-1)*(2*β)+2*β := by nlinarith
      omega
    rw [he]
  · let j : Fin (2*β-1) := ⟨q-(k-b.val-1)*(2*β)-1,by omega⟩
    have he : q=(k-b.val-1)*(2*β)+j.val+1 := by dsimp [j]; omega
    rw [he,rowAt_interior,rightBlockEquiv_entry,rightBlock_reflected_level k β hβ b j,
      value_joinCutRows_internal,Pi.single_eq_same]

end
end Moments.Pyramid
