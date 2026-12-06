import Moments.PyramidChainShape

namespace Moments.Pyramid
open ContinuousGT
noncomputable section

/-- The displayed inequalities at one absolute row level. -/
def edgeValues {m : ℕ} (v : Cell m → ℝ) (q : ℕ) : Prop :=
  if q<m then ∀ c,c<q → value v (q+1) c≤value v q c ∧ value v q c≤value v (q+1) (c+1)
  else ∀ c,c<2*m-q-1 → value v q c≤value v (q+1) c ∧ value v (q+1) c≤value v q (c+1)

 theorem chainEdge_iff_values (k β : ℕ)
    (x : (r : Chain.Level k (2*β)) → ChainRow k β r) (r : Chain.EdgeIndex k (2*β)) :
    chainEdge k β r (x r.val) (x (Chain.nextLevel k (2*β) r)) ↔
      edgeValues (rowsToPyramid k β x) r.val.val.val := by
  have hnext := value_rowsToPyramid k β x (Chain.nextLevel k (2*β) r)
  change ∀ c,value (rowsToPyramid k β x) (r.val.val.val+1) c=
    rowEntry (x (Chain.nextLevel k (2*β) r)) c at hnext
  unfold chainEdge edgeValues
  split_ifs <;> constructor <;> intro h c hc <;>
    simpa only [value_rowsToPyramid,hnext] using h c hc

end
end Moments.Pyramid

namespace Moments.Chain
open Finset
noncomputable section

 theorem edgeBlock_bounds (k h : ℕ) (hh : 0<h) (r : EdgeIndex k h) (b : Fin k)
    (hb : edgeBlock k h hh r=b) :
    b.val*h≤r.val.val.val ∧ r.val.val.val<(b.val+1)*h := by
  have he := congrArg Fin.val hb
  change r.val.val.val/h=b.val at he
  have hq := Nat.mod_add_div r.val.val.val h
  rw [he] at hq
  have hm := Nat.mod_lt r.val.val.val hh
  rw [Nat.mul_comm h b.val] at hq
  have hu : (b.val+1)*h=b.val*h+h := by ring
  constructor <;> omega

 theorem edgeBlock_of_bounds (k h : ℕ) (hh : 0<h) (r : EdgeIndex k h) (b : Fin k)
    (hl : b.val*h≤r.val.val.val) (hu : r.val.val.val<(b.val+1)*h) :
    edgeBlock k h hh r=b := by
  have hq := (Nat.le_div_iff_mul_le hh).mpr hl
  have hq' := (Nat.div_lt_iff_lt_mul hh).mpr hu
  apply Fin.ext
  change r.val.val.val/h=b.val
  omega

end
end Moments.Chain
