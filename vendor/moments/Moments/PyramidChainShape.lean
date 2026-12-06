import Moments.PyramidDisintegration
import Moments.ChainClosed
import Moments.ChainBlockIntegral

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

/-- A row lookup that is zero outside its finite coordinate range. -/
def rowEntry {n : ℕ} (x : Row n) (c : ℕ) : ℝ := if hc : c<n then x ⟨c,hc⟩ else 0

def chainBounds (k β : ℕ) (r : Chain.Level k (2*β)) (x : ChainRow k β r) : Prop :=
  ∀ i,0≤x i ∧ x i≤1

/-- Literal adjacent-diagonal inequalities, before interpreting a block as a
trapezoidal GT polytope. -/
def chainEdge (k β : ℕ) (r : Chain.EdgeIndex k (2*β))
    (x : ChainRow k β r.val) (y : ChainRow k β (Chain.nextLevel k (2*β) r)) : Prop :=
  if r.val.val.val<k*β then
    ∀ c,c<r.val.val.val → rowEntry y c≤rowEntry x c ∧ rowEntry x c≤rowEntry y (c+1)
  else
    ∀ c,c<2*(k*β)-r.val.val.val-1 → rowEntry x c≤rowEntry y c ∧ rowEntry y c≤rowEntry x (c+1)

/-- Reindex complete row families without changing any absolute level. -/
def rowsToPyramid (k β : ℕ) (x : (r : Chain.Level k (2*β)) → ChainRow k β r) : Cell (k*β) → ℝ :=
  fun p => (MeasurableEquiv.piCongrLeft
    (fun r : Level (k*β) => Row (rowLength (k*β) r.val.val)) (chainLevelEquiv k β)) x p.1 p.2

 theorem rowsToPyramid_row (k β : ℕ) (x : (r : Chain.Level k (2*β)) → ChainRow k β r)
    (r : Chain.Level k (2*β)) (i : Fin (rowLength (k*β) (chainLevelEquiv k β r).val.val)) :
    rowsToPyramid k β x ⟨chainLevelEquiv k β r,i⟩=x r i := by
  exact congrFun (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun r : Level (k*β) => Row (rowLength (k*β) r.val.val)) (chainLevelEquiv k β) x r) i

 theorem value_rowsToPyramid (k β : ℕ) (x : (r : Chain.Level k (2*β)) → ChainRow k β r)
    (r : Chain.Level k (2*β)) (c : ℕ) :
    value (rowsToPyramid k β x) r.val.val c=rowEntry (x r) c := by
  have hr0 := r.property
  have hr : r.val.val<2*(k*β) := by have := r.val.isLt; nlinarith
  by_cases hc : c<rowLength (k*β) r.val.val
  · have hpos : 0<r.val.val ∧ r.val.val<2*(k*β) ∧ c<rowLength (k*β) r.val.val := ⟨hr0,hr,hc⟩
    have hc' : c<rowLength (k*β) (chainLevelEquiv k β r).val.val := hc
    rw [value,dif_pos hpos,rowEntry,dif_pos hc']
    exact rowsToPyramid_row k β x r ⟨c,hc⟩
  · have hneg : ¬(0<r.val.val ∧ r.val.val<2*(k*β) ∧ c<rowLength (k*β) r.val.val) := by tauto
    have hc' : ¬c<rowLength (k*β) (chainLevelEquiv k β r).val.val := hc
    rw [value,dif_neg hneg,rowEntry,dif_neg hc']

/-- The full chain formulation is equivalent to the direct square/pyramid
conditions, with the row and column directions preserved. -/
theorem shape_iff_chainShape (k β : ℕ)
    (x : (r : Chain.Level k (2*β)) → ChainRow k β r) :
    Shape (rowsToPyramid k β x) ↔
      Chain.Shape k (2*β) (ChainRow k β) (chainBounds k β) (chainEdge k β) x := by
  have htotal : k*(2*β)=2*(k*β) := by ring
  constructor
  · intro hx
    refine ⟨?_,?_⟩
    · intro r i
      simpa only [rowsToPyramid_row] using hx.1 ⟨chainLevelEquiv k β r,i⟩
    · intro r
      have hr0 := r.val.property
      have hr : r.val.val.val+1<2*(k*β) := by have := r.property; nlinarith
      unfold chainEdge
      by_cases hm : r.val.val.val<k*β
      · rw [if_pos hm]
        intro c hc
        have h := hx.2.1 r.val.val.val hr0 hm c hc
        have hnext := value_rowsToPyramid k β x (Chain.nextLevel k (2*β) r)
        change ∀ c,value (rowsToPyramid k β x) (r.val.val.val+1) c=rowEntry (x (Chain.nextLevel k (2*β) r)) c at hnext
        simpa only [value_rowsToPyramid,hnext] using h
      · rw [if_neg hm]
        intro c hc
        have h := hx.2.2 r.val.val.val (by omega) (by omega) c hc
        have hnext := value_rowsToPyramid k β x (Chain.nextLevel k (2*β) r)
        change ∀ c,value (rowsToPyramid k β x) (r.val.val.val+1) c=rowEntry (x (Chain.nextLevel k (2*β) r)) c at hnext
        simpa only [value_rowsToPyramid,hnext] using h
  · rintro ⟨hb,he⟩
    refine ⟨?_,?_,?_⟩
    · intro p
      obtain ⟨r,hr⟩ := (chainLevelEquiv k β).surjective p.1
      cases p with | mk q i =>
        dsimp only at hr
        subst q
        simpa only [rowsToPyramid_row] using hb r i
    · intro q hq0 hqm c hc
      have hq : q<k*(2*β) := by omega
      let r : Chain.Level k (2*β) := ⟨⟨q,hq⟩,hq0⟩
      let e : Chain.EdgeIndex k (2*β) := ⟨r,by change q+1<k*(2*β); omega⟩
      have h := he e
      change (if q<k*β then _ else _) at h
      rw [if_pos hqm] at h
      have hnext := value_rowsToPyramid k β x (Chain.nextLevel k (2*β) e)
      change ∀ c,value (rowsToPyramid k β x) (q+1) c=rowEntry (x (Chain.nextLevel k (2*β) e)) c at hnext
      have hrow := value_rowsToPyramid k β x r
      change ∀ c,value (rowsToPyramid k β x) q c=rowEntry (x r) c at hrow
      simpa only [hrow,hnext] using h c hc
    · intro q hmq hqt c hc
      have hq0 : 0<q := by omega
      have hq : q<k*(2*β) := by omega
      let r : Chain.Level k (2*β) := ⟨⟨q,hq⟩,hq0⟩
      let e : Chain.EdgeIndex k (2*β) := ⟨r,by change q+1<k*(2*β); omega⟩
      have h := he e
      change (if q<k*β then _ else _) at h
      rw [if_neg (by omega : ¬q<k*β)] at h
      have hnext := value_rowsToPyramid k β x (Chain.nextLevel k (2*β) e)
      change ∀ c,value (rowsToPyramid k β x) (q+1) c=rowEntry (x (Chain.nextLevel k (2*β) e)) c at hnext
      have hrow := value_rowsToPyramid k β x r
      change ∀ c,value (rowsToPyramid k β x) q c=rowEntry (x r) c at hrow
      simpa only [hrow,hnext] using h c hc

end
end Moments.Pyramid
