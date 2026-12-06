import Moments.PyramidLeftTrapezoid

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

/-- Reflection of an absolute row length across the middle level. -/
theorem reflected_cut_level (k β j : ℕ) (hj : j≤k) :
    (k-j)*(2*β)+j*(2*β)=2*(k*β) := by
  have h := Nat.sub_add_cancel hj
  nlinarith

/-- Read a selected cut from the decreasing half, in increasing row-length
order; the final absolute row becomes the empty bottom row. -/
def rightCut (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (j : ℕ)
    (hjk : j<k) (hl : j*(2*β)≤k*β) : Row (j*(2*β)) := by
  by_cases hj : j=0
  · exact 0
  · let s : Lattice.Diagonal k := ⟨k-j-1,by omega⟩
    have he : s.val+1=k-j := Nat.sub_add_cancel (by omega)
    have hn : rowLength (k*β)
        (chainLevelEquiv k β (Chain.cutLevel k (2*β) (by omega) s)).val.val=j*(2*β) := by
      change rowLength (k*β) ((s.val+1)*(2*β))=j*(2*β)
      rw [he]
      have hr := reflected_cut_level k β j (by omega)
      unfold rowLength
      split_ifs <;> omega
    exact castRow hn (a s)

 theorem rightBlock_rowLength (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) (j : Fin (2*β-1)) :
    rowLength (k*β) (chainLevelEquiv k β
      (Chain.internalLevel k (2*β) (by omega) b j.rev)).val.val=
        (k-b.val-1)*(2*β)+j.val+1 := by
  change rowLength (k*β) (b.val*(2*β)+j.rev.val+1)=_
  have hj := j.isLt
  have hjr := Fin.val_rev j
  have hk := b.isLt
  have hsum : (k-b.val-1)*(2*β)+(b.val+1)*(2*β)=2*(k*β) := by
    have h := Nat.sub_add_cancel (show b.val+1≤k by omega)
    have he : k-b.val-1=k-(b.val+1) := by omega
    rw [he]
    nlinarith
  have hprod : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  unfold rowLength
  rw [if_neg (by omega)]
  omega

/-- Reverse decreasing-side row levels and align their row lengths with GT
interiors; each individual row retains its increasing coordinate order. -/
def rightBlockEquiv (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) :
    BlockRows k β hβ b ≃ᵐ Interior ((k-b.val-1)*(2*β)) (2*β-1) :=
  (MeasurableEquiv.piCongrLeft
    (fun t : Fin (2*β-1) => ChainRow k β (Chain.internalLevel k (2*β) (by omega) b t))
      Fin.revPerm).symm.trans
        (MeasurableEquiv.piCongrRight (fun j => rowCastEquiv (rightBlock_rowLength k β hβ b hr j)))

 theorem rightBlockEquiv_preserving (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) :
    MeasurePreserving (rightBlockEquiv k β hβ b hr) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft
    (fun t : Fin (2*β-1) => ChainRow k β (Chain.internalLevel k (2*β) (by omega) b t)) Fin.revPerm
  have h2 := volume_preserving_pi (fun j => rowCastEquiv_preserving (rightBlock_rowLength k β hβ b hr j))
  exact h2.comp (h1.symm _)

 theorem rightBlock_cut_lt (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) : k-b.val<k := by
  have hk := b.isLt
  have hm : 0<k*β := Nat.mul_pos (by omega) hβ
  by_contra h
  have hb : b.val=0 := by omega
  rw [hb,Nat.zero_mul] at hr
  omega

/-- Lower and upper normalized endpoint rows of a decreasing-side block. -/
def rightBottom (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) : Row ((k-b.val-1)*(2*β)) :=
  rightCut k β hβ a (k-b.val-1) (by have := b.isLt; omega) (by
    have heq := reflected_cut_level k β b.val (show b.val≤k by have := b.isLt; omega)
    have hmon : (k-b.val-1)*(2*β)≤(k-b.val)*(2*β) :=
      Nat.mul_le_mul_right (2*β) (Nat.sub_le _ _)
    nlinarith)

def rightTop (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hr : k*β≤b.val*(2*β)) : Row ((k-b.val-1)*(2*β)+(2*β-1)+1) :=
  castRow (by
    have hk := b.isLt
    have hs := Nat.sub_add_cancel (show 1≤2*β by omega)
    have he : (k-b.val)*(2*β)=(k-b.val-1)*(2*β)+2*β := by
      have h := Nat.sub_add_cancel (show 1≤k-b.val by omega)
      nlinarith
    omega)
    (rightCut k β hβ a (k-b.val) (rightBlock_cut_lt k β hβ b hr) (by
      have h := Nat.sub_add_cancel (show b.val≤k by have := b.isLt; omega)
      nlinarith))

end
end Moments.Pyramid
