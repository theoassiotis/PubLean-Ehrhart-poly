import Moments.PyramidCentralCoordinates
import Moments.PyramidChamberIntegral

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
noncomputable section

 theorem central_height (k β : ℕ) (b : Fin k) (hc : k=2*b.val+1) :
    k*β=b.val*(2*β)+β := by
  calc
    k*β=(2*b.val+1)*β := congrArg (fun n => n*β) hc
    _=b.val*(2*β)+β := by ring

def centralBottomLeft (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) : Row (b.val*(2*β)) :=
  leftCut k β hβ a b.val b.isLt (by have hm := central_height k β b hc; omega)

def centralBottomRight (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) : Row (b.val*(2*β)) :=
  rightCut k β hβ a b.val b.isLt (by have hm := central_height k β b hc; omega)

 theorem centralTop_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) (c : ℕ) :
    rowEntry (centralBlockEquiv k β hβ b hc v).1 c=
      value (joinCutRows k β hβ a (Pi.single b v)) (k*β) c := by
  classical
  rw [centralBlockEquiv_top,rowEntry_castRow]
  have hv := value_joinCutRows_internal k β hβ a (Pi.single b v) b (centralMiddle β hβ) c
  have he : b.val*(2*β)+(centralMiddle β hβ).val+1=k*β := by
    have hm := central_height k β b hc
    change b.val*(2*β)+(β-1)+1=k*β
    omega
  rw [he,Pi.single_eq_same] at hv
  exact hv.symm

 theorem centralLeft_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) (j : Fin (β-1)) (c : ℕ) :
    rowEntry ((centralBlockEquiv k β hβ b hc v).2.1 j) c=
      value (joinCutRows k β hβ a (Pi.single b v)) (b.val*(2*β)+j.val+1) c := by
  classical
  rw [centralBlockEquiv_left,rowEntry_castRow]
  have hv := value_joinCutRows_internal k β hβ a (Pi.single b v) b (centralLeft β j) c
  rw [Pi.single_eq_same] at hv
  exact hv.symm

 theorem centralRight_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) (j : Fin (β-1)) (c : ℕ) :
    rowEntry ((centralBlockEquiv k β hβ b hc v).2.2 j) c=
      value (joinCutRows k β hβ a (Pi.single b v)) (2*(k*β)-(b.val*(2*β)+j.val+1)) c := by
  classical
  rw [centralBlockEquiv_right,rowEntry_castRow]
  have hv := value_joinCutRows_internal k β hβ a (Pi.single b v) b (centralRight β j) c
  have he : b.val*(2*β)+(centralRight β j).val+1=2*(k*β)-(b.val*(2*β)+j.val+1) := by
    have hm := central_height k β b hc
    have hj := j.isLt
    change b.val*(2*β)+(2*β-2-j.val)+1=_
    omega
  rw [he,Pi.single_eq_same] at hv
  exact hv.symm

 theorem centralLeft_rowAt_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) (q c : ℕ)
    (hq : b.val*(2*β)≤q) (hqt : q≤b.val*(2*β)+(β-1)+1) :
    rowEntry (rowAt (centralBottomLeft k β hβ a b hc) (centralBlockEquiv k β hβ b hc v).1
      (centralBlockEquiv k β hβ b hc v).2.1 q) c=
      value (joinCutRows k β hβ a (Pi.single b v)) q c := by
  classical
  by_cases hq0 : q=b.val*(2*β)
  · subst q
    rw [rowAt_bottom]
    exact leftCut_value k β hβ a _ _ _ _ c
  by_cases hqtop : q=b.val*(2*β)+(β-1)+1
  · subst q
    rw [rowAt_top,centralTop_entry]
    have hm := central_height k β b hc
    congr 1
    omega
  · let j : Fin (β-1) := ⟨q-b.val*(2*β)-1,by omega⟩
    have he : q=b.val*(2*β)+j.val+1 := by dsimp [j]; omega
    rw [he,rowAt_interior,centralLeft_entry]

 theorem centralRight_rowAt_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) (q c : ℕ)
    (hq : b.val*(2*β)≤q) (hqt : q≤b.val*(2*β)+(β-1)+1) :
    rowEntry (rowAt (centralBottomRight k β hβ a b hc) (centralBlockEquiv k β hβ b hc v).1
      (centralBlockEquiv k β hβ b hc v).2.2 q) c=
      value (joinCutRows k β hβ a (Pi.single b v)) (2*(k*β)-q) c := by
  classical
  by_cases hq0 : q=b.val*(2*β)
  · subst q
    rw [rowAt_bottom]
    exact rightCut_value k β hβ a _ _ _ _ c
  by_cases hqtop : q=b.val*(2*β)+(β-1)+1
  · subst q
    rw [rowAt_top,centralTop_entry]
    have hm := central_height k β b hc
    congr 1
    omega
  · let j : Fin (β-1) := ⟨q-b.val*(2*β)-1,by omega⟩
    have he : q=b.val*(2*β)+j.val+1 := by dsimp [j]; omega
    rw [he,rowAt_interior,centralRight_entry]

end
end Moments.Pyramid
