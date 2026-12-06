import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exact degree and leading coefficient from a normalized limit

A nonzero finite limit along natural arguments determines the degree
and leading coefficient of a real polynomial. Polynomial asymptotics
exclude both smaller and larger degrees.
-/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Filter
open scoped Topology

theorem polynomial_degree_leadingCoeff_of_normalized_limit (p : ℝ[X]) (d : ℕ) (A : ℝ)
    (hA : A ≠ 0)
    (hlimit : Tendsto (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^d) atTop (𝓝 A)) :
    p.natDegree=d ∧ p.leadingCoeff=A := by
  have hdeg : p.degree=(X^d : ℝ[X]).degree := by
    rcases lt_trichotomy p.degree (X^d : ℝ[X]).degree with hlt | heq | hgt
    · have hz : Tendsto (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^d) atTop (𝓝 0) := by
        simpa only [Function.comp_def,eval_pow,eval_X] using
          (p.div_tendsto_atTop_zero_of_degree_lt (X^d) hlt).comp tendsto_natCast_atTop_atTop
      exact (hA (tendsto_nhds_unique hlimit hz)).elim
    · exact heq
    · have hinf : Tendsto (fun N : ℕ => |p.eval (N : ℝ)/(N : ℝ)^d|) atTop atTop := by
        simpa only [Function.comp_def,eval_pow,eval_X] using
          (p.abs_div_tendsto_atTop_atTop_of_degree_gt (X^d) hgt (pow_ne_zero _ X_ne_zero)).comp
            tendsto_natCast_atTop_atTop
      exact (not_tendsto_nhds_of_tendsto_atTop hinf |A| hlimit.abs).elim
  have hcoeff : Tendsto (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^d)
      atTop (𝓝 p.leadingCoeff) := by
    simpa only [Function.comp_def,eval_pow,eval_X,leadingCoeff_pow,leadingCoeff_X,one_pow,div_one] using
      (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X^d) hdeg).comp tendsto_natCast_atTop_atTop
  exact ⟨by simpa only [natDegree_X_pow] using natDegree_eq_of_degree_eq hdeg,
    tendsto_nhds_unique hcoeff hlimit⟩

end BaileyKeating.Polynomiality
