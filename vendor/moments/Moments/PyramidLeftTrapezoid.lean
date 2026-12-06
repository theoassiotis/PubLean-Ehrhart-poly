import Moments.PyramidLeftRows
import Moments.PyramidEdgeValues

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

 theorem chainEdge_joinCutRows (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (v : (b : Fin k) → BlockRows k β hβ b) (r : Chain.EdgeIndex k (2*β)) :
    chainEdge k β r
      (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v r.val)
      (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v (Chain.nextLevel k (2*β) r)) ↔
        edgeValues (joinCutRows k β hβ a v) r.val.val.val := by
  have h := chainEdge_iff_values k β (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v) r
  dsimp only [joinCutRows,rowsToPyramid,Chain.joinRows] at h ⊢
  exact h

/-- Increasing blocks are precisely continuous GT trapezoids. Top-row bounds
propagate to every internal entry, so no boundedness condition is dropped. -/
theorem mem_blockRegion_left (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β)
    (hz : ∀ i,0≤leftTop k β hβ a b hl i ∧ leftTop k β hβ a b hl i≤1)
    (v : BlockRows k β hβ b) :
    v∈blockRegion k β hβ a b ↔
      leftBlockEquiv k β hβ b hl v∈Trapezoid (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl) := by
  classical
  have hg : 0<2*β := by omega
  have htotal : k*(2*β)=2*(k*β) := by ring
  have hm : 0<k*β := Nat.mul_pos (by have := b.isLt; omega) hβ
  have hlen := leftTop_length β hβ b.val
  have hrow := left_rowAt_entry k β hβ a b hl v
  constructor
  · intro hv q hq hqt
    rw [interlaces_iff_entries]
    intro c hc
    have hq0 : 0<q := by omega
    have hqtop : q<(b.val+1)*(2*β) := by omega
    have hqm : q<k*β := lt_of_lt_of_le hqtop hl
    let r : Chain.Level k (2*β) := ⟨⟨q,by omega⟩,hq0⟩
    let e : Chain.EdgeIndex k (2*β) := ⟨r,by change q+1<k*(2*β); omega⟩
    have heb : Chain.edgeBlock k (2*β) hg e=b :=
      Chain.edgeBlock_of_bounds k (2*β) hg e b hq hqtop
    have he := hv.2 e heb
    have hev := (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mp he
    change edgeValues _ q at hev
    rw [edgeValues,if_pos hqm] at hev
    have h := hev c hc
    rw [← hrow (q+1) c (by omega) (by omega),← hrow q c hq (by omega),
      ← hrow (q+1) (c+1) (by omega) (by omega)] at h
    exact h
  · intro hv
    refine ⟨?_,?_⟩
    · intro t i
      have hb := trapezoid_bounds hv hz t (Fin.cast (leftBlock_rowLength k β hβ b hl t) i)
      change 0≤v t (Fin.cast (leftBlock_rowLength k β hβ b hl t).symm
        (Fin.cast (leftBlock_rowLength k β hβ b hl t) i)) ∧
        v t (Fin.cast (leftBlock_rowLength k β hβ b hl t).symm
          (Fin.cast (leftBlock_rowLength k β hβ b hl t) i))≤1 at hb
      simpa using hb
    · intro e heb
      have hbounds := Chain.edgeBlock_bounds k (2*β) hg e b heb
      let q := e.val.val.val
      have hq : b.val*(2*β)≤q := hbounds.1
      have hqt : q<b.val*(2*β)+(2*β-1)+1 := by dsimp [q]; omega
      have hqm : q<k*β := lt_of_lt_of_le hbounds.2 hl
      have hi := (interlaces_iff_entries _ _).mp (hv q hq hqt)
      apply (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mpr
      change edgeValues _ q
      rw [edgeValues,if_pos hqm]
      intro c hc
      have h := hi c hc
      rw [hrow (q+1) c (by omega) (by omega),hrow q c hq (by omega),
        hrow (q+1) (c+1) (by omega) (by omega)] at h
      exact h

/-- The increasing-block independent-coordinate volume equals the literal GT
trapezoid volume, with the normalization of equations (8) and (9). -/
theorem blockVolume_left (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β)
    (hz : ∀ i,0≤leftTop k β hβ a b hl i ∧ leftTop k β hβ a b hl i≤1) :
    blockVolume k β hβ a b=
      trapezoidVolume (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl) := by
  have hset : (leftBlockEquiv k β hβ b hl) ⁻¹'
      Trapezoid (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl)=blockRegion k β hβ a b :=
    Set.ext (fun v => (mem_blockRegion_left k β hβ a b hl hz v).symm)
  have hμ := congrArg (fun μ : Measure (Interior (b.val*(2*β)) (2*β-1)) =>
    μ (Trapezoid (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl)))
      (leftBlockEquiv_preserving k β hβ b hl).map_eq
  rw [Measure.map_apply (leftBlockEquiv k β hβ b hl).measurable
    (trapezoid_closed _ _).measurableSet,hset] at hμ
  exact congrArg ENNReal.toReal hμ

end
end Moments.Pyramid
