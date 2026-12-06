import Moments.PyramidLeftCoordinates

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
noncomputable section

 theorem rowEntry_castRow {n p : ℕ} (h : n=p) (x : Row n) (c : ℕ) :
    rowEntry (castRow h x) c=rowEntry x c := by cases h; rfl

/-- Reassembly reads a cut from its prescribed boundary row. -/
theorem value_joinCutRows_cut (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (s : Lattice.Diagonal k) (c : ℕ) :
    value (joinCutRows k β hβ a v) ((s.val+1)*(2*β)) c=rowEntry (a s) c := by
  have h := value_rowsToPyramid k β
    (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v)
    (Chain.cutLevel k (2*β) (by omega) s) c
  rw [Chain.joinRows_cut] at h
  dsimp only [joinCutRows,rowsToPyramid,Chain.joinRows,Chain.cutLevel] at h ⊢
  exact h

/-- Reassembly reads each internal row from exactly one block. -/
theorem value_joinCutRows_internal (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (b : Fin k) (t : Fin (2*β-1)) (c : ℕ) :
    value (joinCutRows k β hβ a v) (b.val*(2*β)+t.val+1) c=rowEntry (v b t) c := by
  have h := value_rowsToPyramid k β
    (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v)
    (Chain.internalLevel k (2*β) (by omega) b t) c
  rw [Chain.joinRows_internal] at h
  dsimp only [joinCutRows,rowsToPyramid,Chain.joinRows,Chain.internalLevel] at h ⊢
  exact h

 theorem leftCut_value (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (j : ℕ) (hjk : j<k)
    (hl : j*(2*β)≤k*β) (c : ℕ) :
    rowEntry (leftCut k β hβ a j hjk hl) c=
      value (joinCutRows k β hβ a v) (j*(2*β)) c := by
  by_cases hj : j=0
  · subst j
    simp only [leftCut,dif_pos rfl,Nat.zero_mul,rowEntry,value]
    simp
  · let s : Lattice.Diagonal k := ⟨j-1,by omega⟩
    have he : s.val+1=j := Nat.sub_add_cancel (by omega)
    have hv := value_joinCutRows_cut k β hβ a v s c
    rw [he] at hv
    rw [hv]
    simp only [leftCut,dif_neg hj,rowEntry_castRow]
    rfl

/-- The row casts aligning the interior preserve every coordinate lookup. -/
theorem leftBlockEquiv_entry (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) (v : BlockRows k β hβ b) (t : Fin (2*β-1)) (c : ℕ) :
    rowEntry (leftBlockEquiv k β hβ b hl v t) c=rowEntry (v t) c :=
  rowEntry_castRow (leftBlock_rowLength k β hβ b hl t) (v t) c

end
end Moments.Pyramid
