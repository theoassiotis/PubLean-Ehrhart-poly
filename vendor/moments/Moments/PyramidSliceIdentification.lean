import Moments.PyramidRowSlices

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
noncomputable section

/-- An unselected row has every coordinate free. -/
def unselectedPositionEquiv (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (hr : ∀ s : Lattice.Diagonal k, selectedLevel k β hβ s≠r) :
    Fin (rowLength (k*β) r.val.val) ≃ FreePosition k β hβ r where
  toFun i := ⟨i,(freePosition_iff k β hβ r i).mpr (fun s hs => (hr s hs).elim)⟩
  invFun i := i.val
  left_inv i := rfl
  right_inv i := rfl

/-- A selected row has precisely its first coordinate removed. -/
def selectedPositionEquiv (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    {n : ℕ} (hn : rowLength (k*β) (selectedLevel k β hβ s).val.val=n+1) :
    Fin n ≃ FreePosition k β hβ (selectedLevel k β hβ s) where
  toFun i := ⟨⟨i.val+1,by have := i.isLt; omega⟩,
    (freePosition_iff k β hβ _ _).mpr (fun t ht => by simp)⟩
  invFun i := ⟨i.val.val-1,by
    have hi := i.val.isLt
    have hp := (freePosition_iff k β hβ _ i.val).mp i.property s rfl
    omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hp := (freePosition_iff k β hβ _ i.val).mp i.property s rfl
    dsimp only
    omega

 theorem rowFill_unselected (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (hr : ∀ s : Lattice.Diagonal k, selectedLevel k β hβ s≠r)
    (u : FreePosition k β hβ r → ℝ) :
    rowFill k β hβ r u=fun i => u (unselectedPositionEquiv k β hβ r hr i) := by
  funext i
  exact rowFill_free k β hβ r u (unselectedPositionEquiv k β hβ r hr i)

/-- Ordinary rows carry ordinary Lebesgue measure, with no extraneous factors. -/
theorem rowSliceMeasure_unselected (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (hr : ∀ s : Lattice.Diagonal k, selectedLevel k β hβ s≠r) :
    rowSliceMeasure k β hβ r=volume := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : FreePosition k β hβ r => ℝ)
    (unselectedPositionEquiv k β hβ r hr)
  have he : rowFill k β hβ r=E.symm := funext (rowFill_unselected k β hβ r hr)
  unfold rowSliceMeasure
  rw [he]
  exact ((volume_measurePreserving_piCongrLeft _ _).symm E).map_eq

/-- Unit-coordinate first-pivot restoration is the same affine sum slice as
δ(sum x-c), after shifting the surviving coordinates down by one position. -/
theorem rowFill_selected (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    {n : ℕ} (hn : rowLength (k*β) (selectedLevel k β hβ s).val.val=n+1)
    (u : FreePosition k β hβ (selectedLevel k β hβ s) → ℝ) :
    castRow hn (rowFill k β hβ (selectedLevel k β hβ s) u)=
      Slices.embedFirst n (Lattice.weight k β s:ℝ)
        (fun i => u (selectedPositionEquiv k β hβ s hn i)) := by
  let r := selectedLevel k β hβ s
  have hsum : ∑ i,rowExtend k β hβ r u i=
      ∑ i : Fin n,u (selectedPositionEquiv k β hβ s hn i) := by
    have he : (∑ i : Fin (rowLength (k*β) r.val.val),rowExtend k β hβ r u i)=
        ∑ i : Fin (n+1),rowExtend k β hβ r u (Fin.cast hn.symm i) := by
      exact (finCongr hn).symm.sum_comp _ |>.symm
    rw [he,Fin.sum_univ_succ]
    have h0 : rowExtend k β hβ r u (Fin.cast hn.symm 0)=0 := by
      unfold rowExtend
      rw [dif_neg]
      intro h
      exact (freePosition_iff k β hβ r _).mp h s rfl rfl
    rw [h0,zero_add]
    apply sum_congr rfl
    intro i hi
    have hf := (selectedPositionEquiv k β hβ s hn i).property
    change rowExtend k β hβ r u (Fin.cast hn.symm i.succ)=_
    have hp : Fin.cast hn.symm i.succ=(selectedPositionEquiv k β hβ s hn i).val := Fin.ext rfl
    rw [hp]
    simp only [rowExtend,r,dif_pos hf]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change rowFill k β hβ r u (Fin.cast hn.symm 0)=_
    unfold rowFill
    rw [dif_neg]
    · rw [show rowMass k β hβ r=(Lattice.weight k β s:ℝ) from rowMass_selected k β hβ s,hsum]
      rfl
    · intro h
      exact (freePosition_iff k β hβ r _).mp h s rfl rfl
  · change rowFill k β hβ r u (Fin.cast hn.symm j.succ)=_
    have hp : Fin.cast hn.symm j.succ=(selectedPositionEquiv k β hβ s hn j).val := Fin.ext rfl
    rw [hp,rowFill_free]
    rfl

/-- The selected-row integral has exactly the coordinate-slice normalization
used in Proposition 4.1; the pivot choice contributes no Jacobian. -/
theorem integral_rowSliceMeasure_selected (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    {n : ℕ} (hn : rowLength (k*β) (selectedLevel k β hβ s).val.val=n+1)
    (f : (Fin (n+1) → ℝ) → ℝ) :
    (∫ x,f (castRow hn x) ∂rowSliceMeasure k β hβ (selectedLevel k β hβ s))=
      ∫ x,f x ∂Slices.sumMeasure n (Lattice.weight k β s:ℝ) := by
  rw [rowSliceMeasure]
  rw [((rowFill_continuous k β hβ _).measurableEmbedding
    (rowFill_injective k β hβ _)).integral_map]
  simp_rw [rowFill_selected k β hβ s hn]
  rw [← Slices.integral_embedFirst]
  let E := MeasurableEquiv.piCongrLeft
    (fun _ : FreePosition k β hβ (selectedLevel k β hβ s) => ℝ)
    (selectedPositionEquiv k β hβ s hn)
  exact (((volume_measurePreserving_piCongrLeft _ _).symm E).integral_comp'
    (fun v => f (Slices.embedFirst n (Lattice.weight k β s:ℝ) v)))

end
end Moments.Pyramid
