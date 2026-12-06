import Moments.SortingChambers

namespace Moments.Slices
open Set Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Exact Weyl-chamber symmetrization for the normalized coordinate-slice
measure. This proves the factorial; it does not assume ambient hypersurface
measure or use ambient nullness in place of slice nullness. -/
theorem weyl_slice_integral (r : ℕ) (c : ℝ) (F : (Fin (r+1) → ℝ) → ℝ)
    (hF : Integrable F (sumMeasure r c))
    (hSym : ∀ σ : Equiv.Perm (Fin (r+1)),∀ x,F (rowPerm σ x)=F x) :
    (∫ x,F x ∂sumMeasure r c)=
      ((r+1).factorial:ℝ)*(∫ x,if Monotone x then F x else 0 ∂sumMeasure r c) := by
  let G : Equiv.Perm (Fin (r+1)) → (Fin (r+1) → ℝ) → ℝ :=
    fun σ x => if StrictMono (rowPerm σ x) then F x else 0
  have hGI (σ : Equiv.Perm (Fin (r+1))) : Integrable (G σ) (sumMeasure r c) := by
    have hs : MeasurableSet {x | StrictMono (rowPerm σ x)} :=
      (strictChamber_measurable (r+1)).preimage (rowPerm σ).measurable
    exact (hF.indicator hs).congr (Filter.Eventually.of_forall (fun x => by simp [Set.indicator,G]))
  have hG (σ : Equiv.Perm (Fin (r+1))) :
      (∫ x,G σ x ∂sumMeasure r c)=∫ x,if StrictMono x then F x else 0 ∂sumMeasure r c := by
    have he : G σ=(fun x => if StrictMono x then F x else 0) ∘ rowPerm σ := by
      funext x
      change (if StrictMono (rowPerm σ x) then F x else 0)=
        (if StrictMono (rowPerm σ x) then F (rowPerm σ x) else 0)
      rw [hSym σ x]
    rw [he]
    simpa only [Function.comp_def] using (sumMeasure_perm_preserving r c σ).integral_comp'
      (fun x : Fin (r+1) → ℝ => if StrictMono x then F x else 0)
  have hch : (∫ x,if StrictMono x then F x else 0 ∂sumMeasure r c)=
      ∫ x,if Monotone x then F x else 0 ∂sumMeasure r c := by
    apply integral_congr_ae
    filter_upwards [sumMeasure_ae_injective r c] with x hx
    have he : StrictMono x ↔ Monotone x := by
      constructor
      · exact StrictMono.monotone
      · intro h i j hij
        exact lt_of_le_of_ne (h hij.le) (fun he => (ne_of_lt hij) (hx he))
    simp only [he]
  have hsum : (fun x => ∑ σ : Equiv.Perm (Fin (r+1)),G σ x)=ᵐ[sumMeasure r c] F :=
    sum_sorting_indicators r c F
  calc
    _ = ∫ x,∑ σ : Equiv.Perm (Fin (r+1)),G σ x ∂sumMeasure r c :=
      integral_congr_ae (Filter.EventuallyEq.symm hsum)
    _ = ∑ σ : Equiv.Perm (Fin (r+1)),∫ x,G σ x ∂sumMeasure r c :=
      integral_finsetSum _ (fun σ hσ => hGI σ)
    _ = ((r+1).factorial:ℝ)*(∫ x,if StrictMono x then F x else 0 ∂sumMeasure r c) := by
      simp only [hG,sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    _ = _ := by rw [hch]

end
end Moments.Slices
