import Moments.PyramidCentralTrapezoids

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
noncomputable section

 theorem castRow_bounds_inverse {n p : ℕ} (h : n=p) (x : Row n)
    (hx : ∀ i,0≤castRow h x i ∧ castRow h x i≤1) : ∀ i,0≤x i ∧ x i≤1 := by
  intro i
  have hi := hx (Fin.cast h i)
  change 0≤x (Fin.cast h.symm (Fin.cast h i)) ∧ x (Fin.cast h.symm (Fin.cast h i))≤1 at hi
  simpa using hi

/-- Every original central row is either the common top or a row in exactly
one of the two GT interiors. Bounds transfer through those coordinate casts. -/
theorem centralBlock_bounds_inverse (k β : ℕ) (hβ : 0<β) (b : Fin k) (hc : k=2*b.val+1)
    (v : BlockRows k β hβ b)
    (hz : ∀ i,0≤(centralBlockEquiv k β hβ b hc v).1 i ∧ (centralBlockEquiv k β hβ b hc v).1 i≤1)
    (hl : ∀ j i,0≤(centralBlockEquiv k β hβ b hc v).2.1 j i ∧ (centralBlockEquiv k β hβ b hc v).2.1 j i≤1)
    (hr : ∀ j i,0≤(centralBlockEquiv k β hβ b hc v).2.2 j i ∧ (centralBlockEquiv k β hβ b hc v).2.2 j i≤1) :
    ∀ t i,0≤v t i ∧ v t i≤1 := by
  intro t
  obtain ⟨p,hp⟩ := (centralIndexEquiv β hβ).surjective t
  cases p with
  | inl u =>
    cases u
    have he : centralMiddle β hβ=t := hp
    clear hp
    subst t
    rw [centralBlockEquiv_top] at hz
    exact castRow_bounds_inverse _ _ hz
  | inr p =>
    cases p with
    | inl j =>
      have he : centralLeft β j=t := hp
      clear hp
      subst t
      have h := hl j
      rw [centralBlockEquiv_left] at h
      exact castRow_bounds_inverse _ _ h
    | inr j =>
      have he : centralRight β j=t := hp
      clear hp
      subst t
      have h := hr j
      rw [centralBlockEquiv_right] at h
      exact castRow_bounds_inverse _ _ h

/-- Exact region equivalence for the odd central block, retaining the bounded
common top. No positive-dimensional-interior hypothesis is required. -/
theorem mem_blockRegion_central (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) (v : BlockRows k β hβ b) :
    v∈blockRegion k β hβ a b ↔
      centralBlockEquiv k β hβ b hc v∈centralRegion
        (centralBottomLeft k β hβ a b hc) (centralBottomRight k β hβ a b hc) := by
  classical
  constructor
  · intro hv
    exact ⟨centralBlock_top_unit k β hβ a b hc v hv,
      centralBlock_left_trapezoid k β hβ a b hc v hv,
      centralBlock_right_trapezoid k β hβ a b hc v hv⟩
  · intro hv
    refine ⟨?_,?_⟩
    · exact centralBlock_bounds_inverse k β hβ b hc v hv.1.2
        (trapezoid_bounds hv.2.1 hv.1.2) (trapezoid_bounds hv.2.2 hv.1.2)
    · intro e heb
      have hg : 0<2*β := by omega
      have htotal : k*(2*β)=2*(k*β) := by ring
      have hm := central_height k β b hc
      have hprod : (b.val+1)*(2*β)=b.val*(2*β)+2*β := by ring
      have hbounds := Chain.edgeBlock_bounds k (2*β) hg e b heb
      let R := e.val.val.val
      have hRl : b.val*(2*β)≤R := hbounds.1
      have hRu : R<(b.val+1)*(2*β) := hbounds.2
      have hRt : R+1<2*(k*β) := by have := e.property; omega
      apply (chainEdge_joinCutRows k β hβ a (Pi.single b v) e).mpr
      change edgeValues _ R
      by_cases hRm : R<k*β
      · rw [edgeValues,if_pos hRm]
        intro c hcc
        have hqt : R<b.val*(2*β)+(β-1)+1 := by omega
        have hi := (interlaces_iff_entries _ _).mp (hv.2.1 R hRl hqt)
        have h := hi c hcc
        have hrow := centralLeft_rowAt_entry k β hβ a b hc v
        rw [hrow (R+1) c (by omega) (by omega),hrow R c hRl (by omega),
          hrow (R+1) (c+1) (by omega) (by omega)] at h
        exact h
      · rw [edgeValues,if_neg hRm]
        intro c hcc
        let q := 2*(k*β)-R-1
        have hq : b.val*(2*β)≤q := by dsimp [q]; omega
        have hqt : q<b.val*(2*β)+(β-1)+1 := by dsimp [q]; omega
        have hi := (interlaces_iff_entries _ _).mp (hv.2.2 q hq hqt)
        have h := hi c hcc
        have hqcur : 2*(k*β)-q=R+1 := by dsimp [q]; omega
        have hqnext : 2*(k*β)-(q+1)=R := by dsimp [q]; omega
        have hrow := centralRight_rowAt_entry k β hβ a b hc v
        have h0 := hrow q c hq (by omega)
        have h1 := hrow (q+1) c (by omega) (by omega)
        have h2 := hrow (q+1) (c+1) (by omega) (by omega)
        rw [hqcur] at h0
        rw [hqnext] at h1 h2
        rw [h0,h1,h2] at h
        exact h

/-- The odd central block equals the finite bounded central GT volume. -/
theorem blockVolume_central (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) :
    blockVolume k β hβ a b=centralVolume (d := β-1)
      (centralBottomLeft k β hβ a b hc) (centralBottomRight k β hβ a b hc) := by
  have hset : (centralBlockEquiv k β hβ b hc) ⁻¹'
      centralRegion (d := β-1) (centralBottomLeft k β hβ a b hc)
        (centralBottomRight k β hβ a b hc)=blockRegion k β hβ a b :=
    Set.ext (fun v => (mem_blockRegion_central k β hβ a b hc v).symm)
  have hμ := congrArg (fun μ : Measure (Row (b.val*(2*β)+(β-1)+1) ×
      (Interior (b.val*(2*β)) (β-1) × Interior (b.val*(2*β)) (β-1))) =>
    μ (centralRegion (d := β-1) (centralBottomLeft k β hβ a b hc)
      (centralBottomRight k β hβ a b hc))) (centralBlockEquiv_preserving k β hβ b hc).map_eq
  rw [Measure.map_apply (centralBlockEquiv k β hβ b hc).measurable
    (centralRegion_closed _ _).measurableSet,hset] at hμ
  exact congrArg ENNReal.toReal hμ

/-- Consequently its volume is exactly the bounded up/down kernel, including
β=1 and the constraint-free k=1 case. -/
theorem blockVolume_central_kernel (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (b : Fin k) (hc : k=2*b.val+1) :
    blockVolume k β hβ a b=centralKernel (d := β-1)
      (centralBottomLeft k β hβ a b hc) (centralBottomRight k β hβ a b hc) := by
  rw [blockVolume_central,centralVolume_eq_kernel]

end
end Moments.Pyramid
