import Moments.PyramidCutValues

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
noncomputable section

@[simp] theorem rowEntry_fin {n : ℕ} (x : Row n) (i : Fin n) :
    rowEntry x i.val=x i := by simp only [rowEntry,dif_pos i.isLt]

 theorem interlaces_iff_entries {n : ℕ} (y : Row n) (x : Row (n+1)) :
    Interlaces y x ↔ ∀ c,c<n → rowEntry x c≤rowEntry y c ∧ rowEntry y c≤rowEntry x (c+1) := by
  have hlookup (i : Fin n) :
      rowEntry x i.val=x i.castSucc ∧ rowEntry x (i.val+1)=x i.succ := by
    exact ⟨rowEntry_fin x i.castSucc,rowEntry_fin x i.succ⟩
  constructor
  · intro h c hc
    let i : Fin n := ⟨c,hc⟩
    have hx := hlookup i
    have hy := rowEntry_fin y i
    change rowEntry x i.val≤rowEntry y i.val ∧ rowEntry y i.val≤rowEntry x (i.val+1)
    rw [hx.1,hx.2,hy]
    exact h i
  · intro h i
    have h' := h i.val i.isLt
    rw [(hlookup i).1,(hlookup i).2,rowEntry_fin] at h'
    exact h'

 theorem leftTop_length (β : ℕ) (hβ : 0<β) (b : ℕ) :
    b*(2*β)+(2*β-1)+1=(b+1)*(2*β) := by
  have h := Nat.sub_add_cancel (show 1≤2*β by omega)
  have he : (b+1)*(2*β)=b*(2*β)+2*β := by ring
  omega

/-- Each absolute row of an increasing block agrees with the direct GT
endpoint/interior reconstruction, including the empty initial row. -/
theorem left_rowAt_entry (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) (v : BlockRows k β hβ b) (q c : ℕ)
    (hq : b.val*(2*β)≤q) (hqt : q≤b.val*(2*β)+(2*β-1)+1) :
    rowEntry (rowAt (leftBottom k β hβ a b hl) (leftTop k β hβ a b hl)
      (leftBlockEquiv k β hβ b hl v) q) c=
      value (joinCutRows k β hβ a (Pi.single b v)) q c := by
  classical
  by_cases hq0 : q=b.val*(2*β)
  · subst q
    rw [rowAt_bottom]
    exact leftCut_value k β hβ a _ b.val b.isLt _ c
  by_cases hqtop : q=b.val*(2*β)+(2*β-1)+1
  · subst q
    rw [rowAt_top]
    unfold leftTop
    rw [rowEntry_castRow,leftCut_value,leftTop_length β hβ]
  · let t : Fin (2*β-1) := ⟨q-b.val*(2*β)-1,by omega⟩
    have he : q=b.val*(2*β)+t.val+1 := by dsimp [t]; omega
    rw [he,rowAt_interior,leftBlockEquiv_entry,value_joinCutRows_internal,Pi.single_eq_same]

end
end Moments.Pyramid
