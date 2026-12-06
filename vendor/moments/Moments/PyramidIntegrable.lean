import Moments.PyramidSliceIdentification

namespace Moments.Pyramid
open Set Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The original compact reduced region has an integrable indicator. -/
theorem coefficient_indicator_integrable (k β : ℕ) (hβ : 0<β) :
    Integrable (fun v : Lattice.Free k β hβ → ℝ =>
      if Lattice.Shape (1:ℝ) ((Lattice.paperSystem k β hβ).fill
        (fun s => (Lattice.weight k β s:ℝ)) v) then (1:ℝ) else 0) := by
  have h := (integrableOn_const (μ := volume) ((Lattice.region_compact k β hβ).measure_lt_top.ne)
    (C := (1:ℝ))).integrable_indicator (Lattice.region_closed k β hβ).measurableSet
  exact h.congr (Filter.Eventually.of_forall (fun v => by simp [Set.indicator,Lattice.region]))

/-- The coordinate permutation retains integrability, not merely the value of
the totalized Bochner integral. -/
theorem pyramid_indicator_integrable (k β : ℕ) (hβ : 0<β) :
    Integrable (fun v : (coefficientSystem k β hβ).Free → ℝ =>
      if Shape ((coefficientSystem k β hβ).fill
        (fun s => (Lattice.weight k β s:ℝ)) v) then (1:ℝ) else 0) := by
  let S := Lattice.paperSystem k β hβ
  let e := coefficientCoordinates k β
  let E := MeasurableEquiv.piCongrLeft (fun _ : S.Free => ℝ) (S.freeReindexEquiv e)
  have hE : MeasurePreserving E volume volume := S.freeReindex_preserving e
  have hI := hE.integrable_comp_of_integrable (coefficient_indicator_integrable k β hβ)
  apply hI.congr
  filter_upwards [] with v
  have hf := S.fill_reindex e (fun s => (Lattice.weight k β s:ℝ)) (E v)
  have hev : (fun i => E v (S.freeReindexEquiv e i))=v := by
    have hv := E.symm_apply_apply v
    exact hv
  rw [hev] at hf
  change (if Lattice.Shape (1:ℝ) (S.fill (fun s => (Lattice.weight k β s:ℝ)) (E v))
    then (1:ℝ) else 0)=_
  change _=(if Shape ((S.reindex e).fill (fun s => (Lattice.weight k β s:ℝ)) v)
    then (1:ℝ) else 0)
  rw [hf]
  simp only [e,coefficientCoordinates,pyramidShape_iff_original]

/-- The full-row product-slice integrand is genuinely integrable. This is the
hypothesis required for all subsequent Fubini disintegrations. -/
theorem productSlice_indicator_integrable (k β : ℕ) (hβ : 0<β) :
    Integrable (fun x => if Shape (fun p : Cell (k*β) => x p.1 p.2) then (1:ℝ) else 0)
      (Measure.pi (rowSliceMeasure k β hβ)) := by
  rw [← rowSliceMeasure_product]
  have hc : Continuous (fun v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ =>
      fun r => rowFill k β hβ r (v r)) :=
    continuous_pi (fun r => (rowFill_continuous k β hβ r).comp (continuous_apply r))
  have hi : Function.Injective (fun v : (r : Level (k*β)) → FreePosition k β hβ r → ℝ =>
      fun r => rowFill k β hβ r (v r)) := by
    intro u v h
    funext r
    exact rowFill_injective k β hβ r (congrFun h r)
  apply (hc.measurableEmbedding hi).integrable_map_iff.mpr
  have h := ((splitFreeRows_preserving k β hβ).symm (splitFreeRows k β hβ)).integrable_comp_of_integrable
    (pyramid_indicator_integrable k β hβ)
  apply h.congr
  filter_upwards [] with v
  change (if Shape ((coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ))
    ((splitFreeRows k β hβ).symm v)) then (1:ℝ) else 0)=_
  have he : (coefficientSystem k β hβ).fill (fun s => (Lattice.weight k β s:ℝ))
      ((splitFreeRows k β hβ).symm v)=fun p : Cell (k*β) => rowFill k β hβ p.1 (v p.1) p.2 := by
    funext p
    exact fill_splitFreeRows k β hβ v p.1 p.2
  rw [he]
  rfl

end
end Moments.Pyramid
