import Moments.PyramidCentralRows
import Moments.BlockSplineFormulas

namespace Moments.ContinuousGT
noncomputable section

/-- Every direct GT trapezoid forces its top row into the Weyl chamber. -/
theorem trapezoid_top_chamber {m d : ℕ} {z : Row (m+d+1)} {a : Row m}
    {v : Interior m d} (hv : v∈Trapezoid z a) : Chamber z := by
  have h := hv (m+d) (by omega) (by omega)
  rw [rowAt_top] at h
  exact interlaces_top_chamber h

end
end Moments.ContinuousGT

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
noncomputable section

/-- The increasing half of the central block is a literal GT trapezoid. -/
theorem centralBlock_left_trapezoid (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b)
    (hv : v∈blockRegion k β hβ a b) :
    (centralBlockEquiv k β hβ b hc v).2.1∈Trapezoid
      (centralBlockEquiv k β hβ b hc v).1 (centralBottomLeft k β hβ a b hc) := by
  classical
  have hg : 0<2*β := by omega
  have htotal : k*(2*β)=2*(k*β) := by ring
  have hm := central_height k β b hc
  have hprod : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  have hrow := centralLeft_rowAt_entry k β hβ a b hc v
  intro q hq hqt
  rw [interlaces_iff_entries]
  intro c hcc
  have hq0 : 0<q := by omega
  have hqm : q<k*β := by omega
  have hqu : q<(b.val+1)*(2*β) := by omega
  let r : Chain.Level k (2*β) := ⟨⟨q,by omega⟩,hq0⟩
  let e : Chain.EdgeIndex k (2*β) := ⟨r,by change q+1<k*(2*β); omega⟩
  have heb : Chain.edgeBlock k (2*β) hg e=b :=
    Chain.edgeBlock_of_bounds k (2*β) hg e b hq hqu
  have he := hv.2 e heb
  have hev := (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mp he
  change edgeValues _ q at hev
  rw [edgeValues,if_pos hqm] at hev
  have h := hev c hcc
  rw [← hrow (q+1) c (by omega) (by omega),← hrow q c hq (by omega),
    ← hrow (q+1) (c+1) (by omega) (by omega)] at h
  exact h

/-- The decreasing half gives a second independent GT interior with the
same bounded top row. -/
theorem centralBlock_right_trapezoid (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b)
    (hv : v∈blockRegion k β hβ a b) :
    (centralBlockEquiv k β hβ b hc v).2.2∈Trapezoid
      (centralBlockEquiv k β hβ b hc v).1 (centralBottomRight k β hβ a b hc) := by
  classical
  have hg : 0<2*β := by omega
  have htotal : k*(2*β)=2*(k*β) := by ring
  have hm := central_height k β b hc
  have hprod : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
  have hrow := centralRight_rowAt_entry k β hβ a b hc v
  intro q hq hqt
  rw [interlaces_iff_entries]
  intro c hcc
  have hq0 : 0<q := by omega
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
  rw [edgeValues,if_neg (by dsimp [R]; omega : ¬R<k*β)] at hev
  have hcount : 2*(k*β)-R-1=q := by dsimp [R]; omega
  rw [hcount] at hev
  have h := hev c hcc
  have hqcur : 2*(k*β)-q=R+1 := by dsimp [R]; omega
  have hqnext : 2*(k*β)-(q+1)=R := by dsimp [R]; omega
  have h0 := hrow q c hq (by omega)
  have h1 := hrow (q+1) c (by omega) (by omega)
  have h2 := hrow (q+1) (c+1) (by omega) (by omega)
  rw [hqcur] at h0
  rw [hqnext] at h1 h2
  rw [← h0,← h1,← h2] at h
  exact h

/-- The common top retains [0,1] bounds as well as chamber order. -/
theorem centralBlock_top_unit (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b)
    (hv : v∈blockRegion k β hβ a b) : UnitChamber (centralBlockEquiv k β hβ b hc v).1 := by
  refine ⟨trapezoid_top_chamber (centralBlock_left_trapezoid k β hβ a b hc v hv),?_⟩
  rw [centralBlockEquiv_top]
  exact castRow_bounds _ _ (hv.1 (centralMiddle β hβ))

end
end Moments.Pyramid
