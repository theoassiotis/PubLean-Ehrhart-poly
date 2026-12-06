import Moments.SlicePivot

namespace Moments.Slices
open MeasureTheory
noncomputable section

 theorem embedFirst_continuous (r : ℕ) (c : ℝ) : Continuous (embedFirst r c) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun u : Fin r → ℝ => c-∑ i,u i)
    exact continuous_const.sub (continuous_finsetSum _ (fun i hi => continuous_apply i))
  · change Continuous (fun u : Fin r → ℝ => u j)
    exact continuous_apply j

/-- Pivot independence holds as an equality of measures, in addition to the
previously proved equality of all row integrals. -/
theorem map_embedFirst (r : ℕ) (c : ℝ) : Measure.map (embedFirst r c) volume=sumMeasure r c := by
  cases r with
  | zero =>
    have he : embedFirst 0 c=embed 0 c := by
      funext u i
      have hi : i=Fin.last 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [embed_last]
      simp [embedFirst,Fin.last]
    rw [he]
    rfl
  | succ n =>
    have he : embedFirst (n+1) c=embed (n+1) c ∘ pivotChange n c :=
      funext (fun u => (embed_pivotChange n c u).symm)
    rw [he,← Measure.map_map (embed_continuous (n+1) c).measurable (pivotChange n c).measurable,
      (pivotChange_preserving n c).map_eq]
    rfl

end
end Moments.Slices
