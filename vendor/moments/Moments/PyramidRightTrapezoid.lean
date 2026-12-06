import Moments.PyramidRightRows

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

 theorem rightTop_length (k β : ℕ) (hβ : 0<β) (b : Fin k) :
    (k-b.val-1)*(2*β)+(2*β-1)+1=(k-b.val)*(2*β) := by
  have he : k-b.val-1+1=k-b.val := Nat.sub_add_cancel (by have := b.isLt; omega)
  simpa only [he] using leftTop_length β hβ (k-b.val-1)

 theorem rightBottom_level_sum (k β : ℕ) (b : Fin k) :
    (k-b.val-1)*(2*β)+(b.val+1)*(2*β)=2*(k*β) := by
  have he : k-b.val-1=k-(b.val+1) := by omega
  simpa only [he] using reflected_cut_level k β (b.val+1) (by have := b.isLt; omega)

/-- Decreasing-side interlacings become the ordinary GT inequalities when the
absolute row levels are reversed. No coordinate within a row is reversed. -/
theorem mem_blockRegion_right (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hr : k*β≤b.val*(2*β))
    (hz : ∀ i,0≤rightTop k β hβ a b hr i ∧ rightTop k β hβ a b hr i≤1)
    (v : BlockRows k β hβ b) :
    v∈blockRegion k β hβ a b ↔
      rightBlockEquiv k β hβ b hr v∈Trapezoid (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr) := by
  classical
  have hg : 0<2*β := by omega
  have htotal : k*(2*β)=2*(k*β) := by ring
  have hm : 0<k*β := Nat.mul_pos (by have := b.isLt; omega) hβ
  have hlen := rightTop_length k β hβ b
  have hsum := rightBottom_level_sum k β b
  have htop := reflected_cut_level k β b.val (show b.val≤k by have := b.isLt; omega)
  have hprod : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  have hrow := right_rowAt_entry k β hβ a b hr v
  constructor
  · intro hv q hq hqt
    rw [interlaces_iff_entries]
    intro c hc
    have hq0 : 0<q := by omega
    have hqtop : q<(k-b.val)*(2*β) := by omega
    have hqm : q<k*β := by omega
    let R := 2*(k*β)-q-1
    have hRl : b.val*(2*β)≤R := by dsimp [R]; omega
    have hRu : R<(b.val+1)*(2*β) := by dsimp [R]; omega
    have hR0 : 0<R := by omega
    have hRt : R+1<k*(2*β) := by dsimp [R]; omega
    let r : Chain.Level k (2*β) := ⟨⟨R,by omega⟩,hR0⟩
    let e : Chain.EdgeIndex k (2*β) := ⟨r,hRt⟩
    have heb : Chain.edgeBlock k (2*β) hg e=b :=
      Chain.edgeBlock_of_bounds k (2*β) hg e b hRl hRu
    have he := hv.2 e heb
    have hev := (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mp he
    change edgeValues _ R at hev
    rw [edgeValues,if_neg (by omega : ¬R<k*β)] at hev
    have hcount : 2*(k*β)-R-1=q := by dsimp [R]; omega
    rw [hcount] at hev
    have h := hev c hc
    have hqcur : 2*(k*β)-q=R+1 := by dsimp [R]; omega
    have hqnext : 2*(k*β)-(q+1)=R := by dsimp [R]; omega
    have h0 := hrow q c hq (by omega)
    have h1 := hrow (q+1) c (by omega) (by omega)
    have h2 := hrow (q+1) (c+1) (by omega) (by omega)
    rw [hqcur] at h0
    rw [hqnext] at h1 h2
    rw [← h0,← h1,← h2] at h
    exact h
  · intro hv
    refine ⟨?_,?_⟩
    · intro t i
      have hn : rowLength (k*β) (chainLevelEquiv k β
          (Chain.internalLevel k (2*β) (by omega) b t)).val.val=
          (k-b.val-1)*(2*β)+t.rev.val+1 := by
        simpa only [Fin.rev_rev] using rightBlock_rowLength k β hβ b hr t.rev
      let j : Fin ((k-b.val-1)*(2*β)+t.rev.val+1) := Fin.cast hn i
      have hb := trapezoid_bounds hv hz t.rev j
      have hlookup := rightBlockEquiv_entry k β hβ b hr v t.rev i.val
      rw [Fin.rev_rev] at hlookup
      have hx : rowEntry (rightBlockEquiv k β hβ b hr v t.rev) i.val=
          rightBlockEquiv k β hβ b hr v t.rev j := rowEntry_fin _ j
      rw [hx,rowEntry_fin] at hlookup
      rwa [hlookup] at hb
    · intro e heb
      have hbounds := Chain.edgeBlock_bounds k (2*β) hg e b heb
      let R := e.val.val.val
      have hRl : b.val*(2*β)≤R := hbounds.1
      have hRu : R<(b.val+1)*(2*β) := hbounds.2
      have hRt : R+1<2*(k*β) := by have := e.property; omega
      let q := 2*(k*β)-R-1
      have hq : (k-b.val-1)*(2*β)≤q := by dsimp [q]; omega
      have hqt : q<(k-b.val-1)*(2*β)+(2*β-1)+1 := by dsimp [q]; omega
      have hi := (interlaces_iff_entries _ _).mp (hv q hq hqt)
      apply (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mpr
      change edgeValues _ R
      rw [edgeValues,if_neg (by omega : ¬R<k*β)]
      intro c hc
      have h := hi c hc
      have hqcur : 2*(k*β)-q=R+1 := by dsimp [q]; omega
      have hqnext : 2*(k*β)-(q+1)=R := by dsimp [q]; omega
      have h0 := hrow q c hq (by omega)
      have h1 := hrow (q+1) c (by omega) (by omega)
      have h2 := hrow (q+1) (c+1) (by omega) (by omega)
      rw [hqcur] at h0
      rw [hqnext] at h1 h2
      rw [h0,h1,h2] at h
      exact h

/-- The decreasing-side block volume has the same GT normalization. -/
theorem blockVolume_right (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hr : k*β≤b.val*(2*β))
    (hz : ∀ i,0≤rightTop k β hβ a b hr i ∧ rightTop k β hβ a b hr i≤1) :
    blockVolume k β hβ a b=
      trapezoidVolume (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr) := by
  have hset : (rightBlockEquiv k β hβ b hr) ⁻¹'
      Trapezoid (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr)=blockRegion k β hβ a b :=
    Set.ext (fun v => (mem_blockRegion_right k β hβ a b hr hz v).symm)
  have hμ := congrArg (fun μ : Measure (Interior ((k-b.val-1)*(2*β)) (2*β-1)) =>
    μ (Trapezoid (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr)))
      (rightBlockEquiv_preserving k β hβ b hr).map_eq
  rw [Measure.map_apply (rightBlockEquiv k β hβ b hr).measurable
    (trapezoid_closed _ _).measurableSet,hset] at hμ
  exact congrArg ENNReal.toReal hμ

end
end Moments.Pyramid
