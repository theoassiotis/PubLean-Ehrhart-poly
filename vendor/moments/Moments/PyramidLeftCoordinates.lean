import Moments.PyramidBlockVolumes

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

 theorem leftBlock_cut_lt (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) : b.val+1<k := by
  have hb := b.isLt
  have hm : 0<k*β := Nat.mul_pos (by omega) hβ
  by_contra h
  have he : b.val+1=k := by omega
  rw [he] at hl
  nlinarith

/-- Read a selected cut row in its increasing-side absolute row length.
The initial cut j=0 is the unique empty row. -/
def leftCut (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (j : ℕ)
    (hjk : j<k) (hl : j*(2*β)≤k*β) : Row (j*(2*β)) := by
  by_cases hj : j=0
  · exact 0
  · let s : Lattice.Diagonal k := ⟨j-1,by omega⟩
    have hn : rowLength (k*β)
        (chainLevelEquiv k β (Chain.cutLevel k (2*β) (by omega) s)).val.val=j*(2*β) := by
      change rowLength (k*β) ((j-1+1)*(2*β))=j*(2*β)
      rw [Nat.sub_add_cancel (by omega : 1≤j)]
      exact if_pos hl
    exact castRow hn (a s)

 theorem leftBlock_rowLength (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) (t : Fin (2*β-1)) :
    rowLength (k*β) (chainLevelEquiv k β
      (Chain.internalLevel k (2*β) (by omega) b t)).val.val=b.val*(2*β)+t.val+1 := by
  change rowLength (k*β) (b.val*(2*β)+t.val+1)=_
  unfold rowLength
  rw [if_pos]
  have ht := t.isLt
  have he : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  omega

/-- Align increasing-side internal rows with the direct GT interior type. -/
def leftBlockEquiv (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) :
    BlockRows k β hβ b ≃ᵐ Interior (b.val*(2*β)) (2*β-1) :=
  MeasurableEquiv.piCongrRight (fun t => rowCastEquiv (leftBlock_rowLength k β hβ b hl t))

 theorem leftBlockEquiv_preserving (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) :
    MeasurePreserving (leftBlockEquiv k β hβ b hl) volume volume :=
  volume_preserving_pi (fun t => rowCastEquiv_preserving (leftBlock_rowLength k β hβ b hl t))

/-- Endpoint row at the lower boundary of an increasing block. -/
def leftBottom (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) : Row (b.val*(2*β)) :=
  leftCut k β hβ a b.val b.isLt (by nlinarith)

/-- Endpoint row at the upper boundary, cast only by the proved equality of
its absolute row length with bottom+internal+1. -/
def leftTop (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) : Row (b.val*(2*β)+(2*β-1)+1) :=
  castRow (by
    have hg : 1≤2*β := by omega
    have hs := Nat.sub_add_cancel hg
    have he : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
    omega)
    (leftCut k β hβ a (b.val+1) (leftBlock_cut_lt k β hβ b hl) hl)

end
end Moments.Pyramid
