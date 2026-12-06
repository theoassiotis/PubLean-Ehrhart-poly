import EhrhartPoly.SpPort.RealReducedRegion

/-! # A finite inequality system for the reduced arrays

All order inequalities are indexed by pairs of actual reduced cells.
Bounds on padding coordinates follow from the nonnegative rank parameter.
-/
noncomputable section
namespace BaileyKeating

def reducedPrecedence {m : ℕ} (a b : ReducedCell m) : Prop :=
  ∃ r j, r+1<m ∧
    ((2*j≤r ∧ a.val.1.val=r ∧ a.val.2.val=j ∧ b.val.1.val=r+1 ∧ b.val.2.val=j) ∨
     (2*(j+1)≤r+1 ∧ a.val.1.val=r+1 ∧ a.val.2.val=j+1 ∧ b.val.1.val=r ∧ b.val.2.val=j) ∨
     (2*j≤r ∧ a.val.1.val=mirror m r ∧ a.val.2.val=j ∧
        b.val.1.val=mirror m (r+1) ∧ b.val.2.val=j) ∨
     (2*(j+1)≤r+1 ∧ a.val.1.val=mirror m (r+1) ∧ a.val.2.val=j+1 ∧
        b.val.1.val=mirror m r ∧ b.val.2.val=j))

theorem realReducedPattern_precedence {m : ℕ} {L : ℝ} {v : CellVector m ℝ}
    (h : RealReducedPattern m L (extendCellVector v)) (a b : ReducedCell m)
    (hab : reducedPrecedence a b) : v a ≤ v b := by
  rw [← extendCellVector_cell v a,← extendCellVector_cell v b]
  obtain ⟨r,j,hr,hij⟩ := hab
  rcases hij with ⟨hj,har,haj,hbr,hbj⟩ | ⟨hj,har,haj,hbr,hbj⟩ |
    ⟨hj,har,haj,hbr,hbj⟩ | ⟨hj,har,haj,hbr,hbj⟩
  · rw [har,haj,hbr,hbj]; exact h.lower_up r j hr hj
  · rw [har,haj,hbr,hbj]; exact h.lower_down r j hr hj
  · rw [har,haj,hbr,hbj]; exact h.upper_up r j hr hj
  · rw [har,haj,hbr,hbj]; exact h.upper_down r j hr hj

theorem realReducedPattern_finite_iff (m : ℕ) (L : ℝ) (hL : 0 ≤ L) (v : CellVector m ℝ) :
    RealReducedPattern m L (extendCellVector v) ↔
      (∀ c, 0 ≤ v c ∧ v c ≤ L) ∧
        ∀ a b, reducedPrecedence a b → v a ≤ v b := by
  constructor
  · intro h
    refine ⟨fun c => ?_,realReducedPattern_precedence h⟩
    simpa only [extendCellVector_cell] using
      And.intro (h.nonneg c.val.1.val c.val.2.val) (h.bound c.val.1.val c.val.2.val)
  · rintro ⟨hbound,hord⟩
    refine ⟨extendCellVector_padding v,?_,?_,?_,?_,?_,?_⟩
    · intro r j
      by_cases hc : FreeCell m r j
      · simpa only [extendCellVector,dif_pos hc] using (hbound (reducedCellOfFree hc)).1
      · rw [extendCellVector_padding v r j hc]
    · intro r j
      by_cases hc : FreeCell m r j
      · simpa only [extendCellVector,dif_pos hc] using (hbound (reducedCellOfFree hc)).2
      · rw [extendCellVector_padding v r j hc]; exact hL
    · intro r j hr hj
      have ha := lower_free (by omega : r<m) hj
      have hb := lower_free hr (by omega : 2*j≤r+1)
      have h := hord (reducedCellOfFree ha) (reducedCellOfFree hb)
        ⟨r,j,hr,Or.inl ⟨hj,rfl,rfl,rfl,rfl⟩⟩
      simpa only [extendCellVector,dif_pos ha,dif_pos hb] using h
    · intro r j hr hj
      have ha := lower_free hr hj
      have hb := lower_free (by omega : r<m) (by omega : 2*j≤r)
      have h := hord (reducedCellOfFree ha) (reducedCellOfFree hb)
        ⟨r,j,hr,Or.inr (Or.inl ⟨hj,rfl,rfl,rfl,rfl⟩)⟩
      simpa only [extendCellVector,dif_pos ha,dif_pos hb] using h
    · intro r j hr hj
      have ha := upper_free (by omega : r<m) hj
      have hb := upper_free hr (by omega : 2*j≤r+1)
      have h := hord (reducedCellOfFree ha) (reducedCellOfFree hb)
        ⟨r,j,hr,Or.inr (Or.inr (Or.inl ⟨hj,rfl,rfl,rfl,rfl⟩))⟩
      simpa only [extendCellVector,dif_pos ha,dif_pos hb] using h
    · intro r j hr hj
      have ha := upper_free hr hj
      have hb := upper_free (by omega : r<m) (by omega : 2*j≤r)
      have h := hord (reducedCellOfFree ha) (reducedCellOfFree hb)
        ⟨r,j,hr,Or.inr (Or.inr (Or.inr ⟨hj,rfl,rfl,rfl,rfl⟩))⟩
      simpa only [extendCellVector,dif_pos ha,dif_pos hb] using h

end BaileyKeating
