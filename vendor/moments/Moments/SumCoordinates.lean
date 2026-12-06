import Moments.SliceDensityContinuity
import Mathlib.MeasureTheory.Group.Prod

namespace Moments.Slices
open Finset MeasureTheory Measure
noncomputable section

/-- Replace the first coordinate by the complete coordinate sum. -/
def sumPair (r : ℕ) : ℝ × (Fin r → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) where
  toFun p := (p.1+∑ i,p.2 i,p.2)
  invFun p := (p.1-∑ i,p.2 i,p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  measurable_toFun := by
    change Measurable (fun p : ℝ × (Fin r → ℝ) => (p.1+∑ i,p.2 i,p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × (Fin r → ℝ) => (p.1-∑ i,p.2 i,p.2))
    fun_prop

 theorem sumPair_preserving (r : ℕ) : MeasurePreserving (sumPair r) volume volume := by
  have h : MeasurePreserving (fun p : (Fin r → ℝ) × ℝ => (p.1,p.2+∑ i,p.1 i)) volume volume := by
    exact (MeasurePreserving.id (volume : Measure (Fin r → ℝ))).skew_product
      (g := fun u : Fin r → ℝ => fun x : ℝ => x+∑ i,u i) (by fun_prop)
      (Filter.Eventually.of_forall (fun u => (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (∑ i,u i)).map_eq))
  have h' := (measurePreserving_swap (μ := (volume : Measure (Fin r → ℝ))) (ν := (volume : Measure ℝ))).comp
    (h.comp (measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin r → ℝ)))))
  exact h'

/-- Unit-Jacobian sum/free-coordinate decomposition of the ambient space. -/
def sumCoordinates (r : ℕ) : (Fin (r+1) → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) 0).trans (sumPair r)

 theorem sumCoordinates_preserving (r : ℕ) :
    MeasurePreserving (sumCoordinates r) volume volume :=
  (sumPair_preserving r).comp (volume_preserving_piFinSuccAbove (fun _ : Fin (r+1) => ℝ) 0)

 theorem sumCoordinates_fst (r : ℕ) (x : Fin (r+1) → ℝ) :
    (sumCoordinates r x).1=∑ i,x i := by
  change x 0+∑ i : Fin r,x ((0 : Fin (r+1)).succAbove i)=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.zero_succAbove]

 theorem sumCoordinates_symm (r : ℕ) (c : ℝ) (u : Fin r → ℝ) :
    (sumCoordinates r).symm (c,u)=embedFirst r c u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

 theorem sum_embedFirst (r : ℕ) (c : ℝ) (u : Fin r → ℝ) : ∑ i,embedFirst r c u i=c := by
  rw [Fin.sum_univ_succ]
  simp only [embedFirst,Fin.cons_zero,Fin.cons_succ]
  ring

 theorem integral_sumMeasure_complex (r : ℕ) (c : ℝ) (F : (Fin (r+1) → ℝ) → ℂ) :
    (∫ x,F x ∂sumMeasure r c)=∫ u : Fin r → ℝ,F (embed r c u) :=
  ((embed_continuous r c).measurableEmbedding (embed_injective r c)).integral_map F

 theorem integral_embedFirst_complex (r : ℕ) (c : ℝ) (F : (Fin (r+1) → ℝ) → ℂ) :
    (∫ u : Fin r → ℝ,F (embedFirst r c u))=∫ x,F x ∂sumMeasure r c := by
  rw [← map_embedFirst r c]
  have hi : Function.Injective (embedFirst r c) := by
    intro u v h
    funext i
    have he := congrFun h i.succ
    simpa only [embedFirst,Fin.cons_succ] using he
  exact (((embedFirst_continuous r c).measurableEmbedding hi).integral_map F).symm

/-- A genuine ambient Fubini theorem for the normalized sum-slice measure. -/
theorem integral_sumSlices (r : ℕ) (F : (Fin (r+1) → ℝ) → ℂ) (hF : Integrable F) :
    (∫ x,F x)=∫ c : ℝ,∫ x,F x ∂sumMeasure r c := by
  have hE := (sumCoordinates_preserving r).symm (sumCoordinates r)
  calc
    _ = ∫ p : ℝ × (Fin r → ℝ),F ((sumCoordinates r).symm p) := (hE.integral_comp' F).symm
    _ = ∫ c : ℝ,∫ u : Fin r → ℝ,F ((sumCoordinates r).symm (c,u)) :=
      integral_prod _ (hE.integrable_comp_of_integrable hF)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with c
      rw [← integral_embedFirst_complex]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [sumCoordinates_symm]

end
end Moments.Slices
