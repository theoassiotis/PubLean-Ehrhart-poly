import Moments.PyramidSliceIdentification
import Moments.SliceMeasurePivot

namespace Moments.Pyramid
open Set MeasureTheory ContinuousGT
noncomputable section

 theorem castRow_continuous {n p : ℕ} (h : n=p) : Continuous (castRow h) :=
  continuous_pi (fun i => continuous_apply (Fin.cast h.symm i))

/-- The cut's normalized sum-slice identification is an equality of actual
measures, so it transports null sets without any finiteness proviso. -/
theorem rowSliceMeasure_selected_map (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    {n : ℕ} (hn : rowLength (k*β) (selectedLevel k β hβ s).val.val=n+1) :
    Measure.map (castRow hn) (rowSliceMeasure k β hβ (selectedLevel k β hβ s))=
      Slices.sumMeasure n (Lattice.weight k β s:ℝ) := by
  let E := MeasurableEquiv.piCongrLeft
    (fun _ : FreePosition k β hβ (selectedLevel k β hβ s) => ℝ)
    (selectedPositionEquiv k β hβ s hn)
  have hE := (volume_measurePreserving_piCongrLeft
    (fun _ : FreePosition k β hβ (selectedLevel k β hβ s) => ℝ)
    (selectedPositionEquiv k β hβ s hn)).symm E
  rw [rowSliceMeasure,Measure.map_map (castRow_continuous hn).measurable
    (rowFill_continuous k β hβ _).measurable]
  have he : castRow hn ∘ rowFill k β hβ (selectedLevel k β hβ s)=
      Slices.embedFirst n (Lattice.weight k β s:ℝ) ∘ E.symm := by
    funext u
    exact rowFill_selected k β hβ s hn u
  rw [he,← Measure.map_map (Slices.embedFirst_continuous _ _).measurable E.symm.measurable,
    hE.map_eq,Slices.map_embedFirst]

/-- Coincident coordinates are null under the original first-pivot cut measure. -/
theorem rowSliceMeasure_selected_tie_null (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k)
    (i j : Fin (rowLength (k*β) (selectedLevel k β hβ s).val.val)) (hij : i≠j) :
    rowSliceMeasure k β hβ (selectedLevel k β hβ s) {x | x i=x j}=0 := by
  let n := rowLength (k*β) (selectedLevel k β hβ s).val.val-1
  have hn : rowLength (k*β) (selectedLevel k β hβ s).val.val=n+1 := by
    have h := rowLength_pos (selectedLevel k β hβ s)
    exact (Nat.sub_add_cancel h).symm
  let i' : Fin (n+1) := Fin.cast hn i
  let j' : Fin (n+1) := Fin.cast hn j
  have hne : i'≠j' := by
    intro h
    apply hij
    apply Fin.ext
    have hv := congrArg (fun t : Fin (n+1) => t.val) h
    exact hv
  have ht := Slices.sumMeasure_tie_null (Lattice.weight k β s:ℝ) i' j' hne
  rw [← rowSliceMeasure_selected_map k β hβ s hn,
    Measure.map_apply (castRow_continuous hn).measurable
      (isClosed_eq (continuous_apply i') (continuous_apply j')).measurableSet] at ht
  have he : castRow hn ⁻¹' {x | x i'=x j'}={x | x i=x j} := by
    ext x
    simp [castRow,i',j']
  rwa [he] at ht

/-- Chamber interiors are sufficient under the actual constrained cut measure. -/
theorem rowSliceMeasure_selected_ae_strict (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    ∀ᵐ x ∂rowSliceMeasure k β hβ (selectedLevel k β hβ s), Chamber x → StrictMono x := by
  have hav : ∀ᵐ x ∂rowSliceMeasure k β hβ (selectedLevel k β hβ s),
      ∀ i j,i≠j → x i≠x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun x h => (h hij).elim)
    · have h := rowSliceMeasure_selected_tie_null k β hβ s i j hij
      have ht := (measure_eq_zero_iff_ae_notMem).mp h
      filter_upwards [ht] with x hx hne
      exact hx
  filter_upwards [hav] with x hx hch i j hij
  exact lt_of_le_of_ne (hch hij.le) (hx i j (ne_of_lt hij))

end
end Moments.Pyramid
