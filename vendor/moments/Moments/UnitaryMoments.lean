import Moments.Counting
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Moments
namespace Analytic
open MeasureTheory Set
open scoped Topology
noncomputable section

abbrev Unitary (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

 theorem closed_unitary (N : ℕ) :
    IsClosed {U : Matrix (Fin N) (Fin N) ℂ | U ∈ Matrix.unitaryGroup (Fin N) ℂ} := by
  change IsClosed {U : Matrix (Fin N) (Fin N) ℂ | star U * U = 1 ∧ U * star U = 1}
  exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)

open scoped Matrix.Norms.Elementwise in
 theorem compact_unitary (N : ℕ) :
    IsCompact {U : Matrix (Fin N) (Fin N) ℂ | U ∈ Matrix.unitaryGroup (Fin N) ℂ} := by
  apply (isCompact_closedBall (0 : Matrix (Fin N) (Fin N) ℂ) 1).of_isClosed_subset
    (closed_unitary N)
  intro U hU
  simpa only [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU

instance (N : ℕ) : CompactSpace (Unitary N) := isCompact_iff_compactSpace.mp (compact_unitary N)

instance (N : ℕ) : MeasurableSpace (Unitary N) := borel (Unitary N)
instance (N : ℕ) : BorelSpace (Unitary N) := ⟨rfl⟩

/-- Haar probability measure on U(N); the whole compact group has mass one. -/
def unitaryHaar (N : ℕ) : Measure (Unitary N) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Unitary N))

instance (N : ℕ) : IsProbabilityMeasure (unitaryHaar N) where
  measure_univ := by
    unfold unitaryHaar
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Unitary N))))

instance (N : ℕ) : Measure.IsHaarMeasure (unitaryHaar N) :=
  Measure.isHaarMeasure_haarMeasure _

/-- Characteristic polynomial on the circle: det(I-U exp(-iθ)). -/
def characteristic {N : ℕ} (U : Unitary N) (θ : ℝ) : ℂ :=
  Matrix.det (1 - Complex.exp (-Complex.I * (θ:ℂ)) • U.val)

/-- Equation (1), with the actual Haar-unitary integral as its definition. -/
def moment (N k β : ℕ) : ℝ :=
  ∫ U : Unitary N,
    ((1 / (2*Real.pi)) * ∫ θ in (0:ℝ)..(2*Real.pi), ‖characteristic U θ‖^(2*β))^k
    ∂unitaryHaar N

theorem characteristic_continuous (N : ℕ) :
    Continuous (fun p : Unitary N × ℝ => characteristic p.1 p.2) := by
  unfold characteristic
  fun_prop

 theorem characteristic_power_continuous (N β : ℕ) :
    Continuous (Function.uncurry (fun (U : Unitary N) (θ : ℝ) =>
      ‖characteristic U θ‖^(2*β))) :=
  (characteristic_continuous N).norm.pow _

 theorem inner_intervalIntegrable {N : ℕ} (U : Unitary N) (β : ℕ) :
    IntervalIntegrable (fun θ => ‖characteristic U θ‖^(2*β)) volume 0 (2*Real.pi) :=
  ((characteristic_power_continuous N β).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

 theorem inner_continuous (N β : ℕ) :
    Continuous (fun U : Unitary N =>
      (1 / (2*Real.pi)) * ∫ θ in (0:ℝ)..(2*Real.pi), ‖characteristic U θ‖^(2*β)) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (characteristic_power_continuous N β) 0 (2*Real.pi))

 theorem moment_integrable (N k β : ℕ) :
    Integrable (fun U : Unitary N =>
      ((1 / (2*Real.pi)) * ∫ θ in (0:ℝ)..(2*Real.pi), ‖characteristic U θ‖^(2*β))^k)
      (unitaryHaar N) :=
  ((inner_continuous N β).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

 theorem moment_nonneg (N k β : ℕ) : 0 ≤ moment N k β := by
  apply integral_nonneg
  intro U
  apply pow_nonneg
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ hθ
  positivity

/-- Proposition 2.8 identifies the Haar-unitary moment with the Gelfand–Tsetlin count. -/
def MomentCountIdentity (k β : ℕ) : Prop :=
  ∀ N, moment N k β = (Fintype.card (GT N k β) : ℝ)

/-- Proposition 2.12 follows from the assumed moment-count identity of Proposition 2.8.
The pattern–array counting equivalence converts one count into the other. -/
theorem proposition_2_12_of_2_8 {k β : ℕ} (h : MomentCountIdentity k β) (N : ℕ) :
    moment N k β = (Fintype.card (Arrays N k β) : ℝ) := by
  rw [h N, count_eq]

end
end Analytic
end Moments
