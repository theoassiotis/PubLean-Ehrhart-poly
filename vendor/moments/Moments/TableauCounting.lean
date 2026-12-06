import Moments.SchurExpansion

namespace Moments.Tableaux
open MeasureTheory
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

instance (N k β : ℕ) : Fintype (ContentRect N k β) :=
  Fintype.ofEquiv (GT N k β) (contentGTEquiv N k β).symm

/-- Proposition 2.8's combinatorial step, independent of the analytic moment formula. -/
theorem content_count_eq (N k β : ℕ) :
    Fintype.card (ContentRect N k β) = Fintype.card (GT N k β) :=
  Fintype.card_congr (contentGTEquiv N k β)

/-- The paper's content-constrained tableaux are equivalent to the integer arrays. -/
def contentArrayEquiv (N k β : ℕ) : ContentRect N k β ≃ Arrays N k β :=
  (contentGTEquiv N k β).trans (gtArrayEquiv N k β)

 theorem content_array_count_eq (N k β : ℕ) :
    Fintype.card (ContentRect N k β) = Fintype.card (Arrays N k β) :=
  Fintype.card_congr (contentArrayEquiv N k β)

/-- Averaging the exact Schur quotient retains precisely the tableaux in Proposition 2.7. -/
theorem integral_schur_quotient {N k β : ℕ} (hβ : 0<β) :
    (∫ θ : UnitAddTorus (Fin k), rectSchur (k*β) N (phaseVariables hβ θ) /
      (∏ j : Fin k, fourier ((N:ℤ)*β) (θ j))) =
        (Fintype.card (ContentRect N k β):ℂ) := by
  simp_rw [schur_quotient_eq hβ]
  rw [Projection.coefficient_extraction,content_count_eq]

end
end Moments.Tableaux
