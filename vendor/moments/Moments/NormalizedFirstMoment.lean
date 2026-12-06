import Moments.FirstMoment
import Moments.MomentProjection

namespace Moments.Analytic
open MeasureTheory
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual joint Haar expectation for the first characteristic-polynomial moment. -/
theorem phaseAverage_first (N : ℕ) (θ : UnitAddTorus (Fin 1)) :
    phaseAverage N 1 1 θ = (N+1:ℕ) := by
  unfold phaseAverage jointIntegrand torusPower torusCharacteristic
  simp only [Fin.prod_univ_one,Nat.mul_one]
  apply integral_characteristic_sqnorm
  simp only [fourier_apply,Circle.norm_coe]

/-- An unconditional instance of the actual random-matrix moment identity, for all N. -/
theorem moment_first (N : ℕ) : moment N 1 1 = (N+1:ℕ) := by
  rw [moment_eq_torus_average]
  simp only [phaseAverage_first,integral_const,probReal_univ,one_smul]

end
end Moments.Analytic
