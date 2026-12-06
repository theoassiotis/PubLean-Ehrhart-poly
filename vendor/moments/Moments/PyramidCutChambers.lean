import Moments.PyramidLeftRows

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
noncomputable section

 theorem chamber_of_entry_adjacent {n : ℕ} (x : Row n)
    (h : ∀ c,c+1<n → rowEntry x c≤rowEntry x (c+1)) : Chamber x := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi := h i.val (by have := i.isLt; omega)
    have h0 : rowEntry x i.val=x i.castSucc := rowEntry_fin x i.castSucc
    have h1 : rowEntry x (i.val+1)=x i.succ := rowEntry_fin x i.succ
    rwa [h0,h1] at hi

/-- Every selected row of the direct bounded pyramid lies in the paper's
bounded Weyl chamber; no chamber restriction is assumed implicitly. -/
theorem cutUnitChamber_of_shape (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (hx : Shape (joinCutRows k β hβ a v))
    (s : Lattice.Diagonal k) : UnitChamber (a s) := by
  have hchain := (shape_iff_chainShape k β
    (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v)).mp hx
  refine ⟨?_,?_⟩
  · apply chamber_of_entry_adjacent
    intro c hc
    let r := (s.val+1)*(2*β)
    have hr0 : 0<r := by dsimp [r]; positivity
    have hrt : r<2*(k*β) := by
      have h := (Chain.cutLevel k (2*β) (by omega) s).val.isLt
      change (s.val+1)*(2*β)<k*(2*β) at h
      dsimp [r]
      nlinarith
    have hval := value_joinCutRows_cut k β hβ a v s
    change ∀ c,value (joinCutRows k β hβ a v) r c=rowEntry (a s) c at hval
    have hc' : c+1<rowLength (k*β) r := hc
    by_cases hrm : r≤k*β
    · have hlen : rowLength (k*β) r=r := if_pos hrm
      rw [hlen] at hc'
      have hr1 : 0<r-1 := by omega
      have h := hx.2.1 (r-1) hr1 (by omega) c (by omega)
      have he : r-1+1=r := Nat.sub_add_cancel (by omega)
      rw [he,hval,hval] at h
      exact h.1.trans h.2
    · have hlen : rowLength (k*β) r=2*(k*β)-r := if_neg hrm
      rw [hlen] at hc'
      have h0 := hx.2.2 (r-1) (by omega) (by omega) c (by omega)
      have h1 := hx.2.2 (r-1) (by omega) (by omega) (c+1) (by omega)
      have he : r-1+1=r := Nat.sub_add_cancel (by omega)
      rw [he,hval] at h0 h1
      exact h0.2.trans h1.1
  · have h := hchain.1 (Chain.cutLevel k (2*β) (by omega) s)
    simpa only [chainBounds,Chain.joinRows_cut] using h

end
end Moments.Pyramid
