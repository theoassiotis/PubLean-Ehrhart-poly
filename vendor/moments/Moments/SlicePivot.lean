import Moments.SliceBoundary
import Moments.FirstInterior
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Moments.Slices
open Finset MeasureTheory Measure
noncomputable section

/-- Reflection of one free coordinate, with the other coordinates fixed. -/
def reflectedPair (n : ℕ) (c : ℝ) : ℝ × (Fin n → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) where
  toFun p := (c-∑ i,p.2 i-p.1,p.2)
  invFun p := (c-∑ i,p.2 i-p.1,p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  measurable_toFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (c-∑ i,p.2 i-p.1,p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × (Fin n → ℝ) => (c-∑ i,p.2 i-p.1,p.2))
    fun_prop

 theorem reflectedPair_preserving (n : ℕ) (c : ℝ) :
    MeasurePreserving (reflectedPair n c) volume volume := by
  have h : MeasurePreserving
      (fun p : (Fin n → ℝ) × ℝ => (p.1,c-∑ i,p.1 i-p.2)) volume volume := by
    exact (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product
      (g := fun v : Fin n → ℝ => fun x : ℝ => c-∑ i,v i-x) (by fun_prop)
      (Filter.Eventually.of_forall (fun v => ((volume : Measure ℝ).measurePreserving_sub_left (c-∑ i,v i)).map_eq))
  have h' := (measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
    (ν := (volume : Measure ℝ))).comp
    (h.comp (measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ)))))
  exact h'

/-- Reflect the first coordinate around half of the remaining sum deficit. -/
def reflectFirst (n : ℕ) (c : ℝ) : (Fin (n+1) → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).trans
    ((reflectedPair n c).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm)

 theorem reflectFirst_preserving (n : ℕ) (c : ℝ) :
    MeasurePreserving (reflectFirst n c) volume volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  exact (hE.symm E).comp ((reflectedPair_preserving n c).comp hE)

 theorem reflectFirst_zero (n : ℕ) (c : ℝ) (u : Fin (n+1) → ℝ) :
    reflectFirst n c u 0=c-∑ i,u i := by
  change c-(∑ i : Fin n,u ((0 : Fin (n+1)).succAbove i))-u 0=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.zero_succAbove]
  ring

 theorem reflectFirst_succ (n : ℕ) (c : ℝ) (u : Fin (n+1) → ℝ) (i : Fin n) :
    reflectFirst n c u i.succ=u i.succ := by
  change ((reflectedPair n c) (u 0,Fin.tail u)).2 i=u i.succ
  rfl

/-- The coordinate permutation moving the last coordinate to the first. -/
def rotateFree (n : ℕ) : (Fin (n+1) → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) (finRotate (n+1))

 theorem rotateFree_preserving (n : ℕ) : MeasurePreserving (rotateFree n) volume volume :=
  volume_measurePreserving_piCongrLeft _ _

 theorem rotateFree_zero (n : ℕ) (u : Fin (n+1) → ℝ) :
    rotateFree n u 0=u (Fin.last n) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (n+1) => ℝ) (finRotate (n+1)) u (Fin.last n)
  simpa only [rotateFree,finRotate_last] using h

 theorem rotateFree_succ (n : ℕ) (u : Fin (n+1) → ℝ) (i : Fin n) :
    rotateFree n u i.succ=u i.castSucc := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (n+1) => ℝ) (finRotate (n+1)) u i.castSucc
  have hi : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
  simpa only [rotateFree,hi] using h

 theorem rotateFree_sum (n : ℕ) (u : Fin (n+1) → ℝ) :
    ∑ i,rotateFree n u i=∑ i,u i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [rotateFree_zero,rotateFree_succ]
  ring

/-- Coordinate change from first-pivot free coordinates to last-pivot ones. -/
def pivotChange (n : ℕ) (c : ℝ) : (Fin (n+1) → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  (rotateFree n).trans (reflectFirst n c)

 theorem pivotChange_preserving (n : ℕ) (c : ℝ) :
    MeasurePreserving (pivotChange n c) volume volume :=
  (reflectFirst_preserving n c).comp (rotateFree_preserving n)

/-- Eliminate the first coordinate, as in the original square diagonal pivots. -/
def embedFirst (r : ℕ) (c : ℝ) (u : Fin r → ℝ) : Fin (r+1) → ℝ :=
  Fin.cons (c-∑ i,u i) u

 theorem embed_pivotChange (n : ℕ) (c : ℝ) (u : Fin (n+1) → ℝ) :
    embed (n+1) c (pivotChange n c u)=embedFirst (n+1) c u := by
  have h0 : pivotChange n c u 0=c-∑ i,u i := by
    change reflectFirst n c (rotateFree n u) 0=_
    rw [reflectFirst_zero,rotateFree_sum]
  have hs (i : Fin n) : pivotChange n c u i.succ=u i.castSucc := by
    change reflectFirst n c (rotateFree n u) i.succ=_
    rw [reflectFirst_succ,rotateFree_succ]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [embed_last]
    have hsum : ∑ j,pivotChange n c u j=c-u (Fin.last n) := by
      rw [Fin.sum_univ_succ]
      simp only [h0,hs]
      have hu := Fin.sum_univ_castSucc u
      linarith
    rw [hsum]
    have he : embedFirst (n+1) c u (Fin.last (n+1))=u (Fin.last n) := by
      change @Fin.cons (n+1) (fun _ => ℝ) (c-∑ i,u i) u (Fin.last n).succ=u (Fin.last n)
      rw [Fin.cons_succ]
    rw [he]
    ring
  · rw [embed_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [embedFirst] using h0
    · change pivotChange n c u k.succ= @Fin.cons (n+1) (fun _ => ℝ) (c-∑ i,u i) u k.castSucc.succ
      rw [Fin.cons_succ,hs]

/-- Choosing the first rather than last unit-coefficient pivot leaves the
Dirac-slice integral unchanged. -/
theorem integral_embedFirst (r : ℕ) (c : ℝ) (f : (Fin (r+1) → ℝ) → ℝ) :
    (∫ u : Fin r → ℝ, f (embedFirst r c u))=∫ x,f x ∂sumMeasure r c := by
  rw [integral_sumMeasure]
  cases r with
  | zero =>
    apply integral_congr_ae
    filter_upwards [] with u
    congr 1
    funext i
    have hi : i=Fin.last 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [embed_last]
    simp [embedFirst,Fin.last]
  | succ n =>
    have h := (pivotChange_preserving n c).integral_comp' (fun u => f (embed (n+1) c u))
    simpa only [embed_pivotChange] using h

end
end Moments.Slices
