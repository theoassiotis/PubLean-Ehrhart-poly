import Moments.BSpline

namespace Moments.Splines
open Finset MeasureTheory Set
noncomputable section
open scoped Classical

/-- Compactly supported summands, obtained using the cancellation below the first knot. -/
def boundedTerm {d : ℕ} (y : Fin (d+2) → ℝ) (i : Fin (d+2)) (a : ℝ) : ℝ :=
  (Set.Ico (y 0) (y i)).indicator (fun t => (y i-t)^d/denominator y i) a

 theorem bSpline_eq_bounded_sum {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y) (a : ℝ) :
    bSpline y a=(d+1:ℝ)*∑ i,boundedTerm y i a := by
  by_cases ha : y 0≤a
  · simp only [bSpline,boundedTerm,Set.indicator,Set.mem_Ico,ha,true_and]
  · rw [bSpline_zero_left y hy a (lt_of_not_ge ha)]
    have he (i : Fin (d+2)) : a∉Set.Ico (y 0) (y i) := fun h => ha h.1
    simp only [boundedTerm,Set.indicator_of_notMem (he _),sum_const_zero,mul_zero]

 theorem boundedTerm_integrable {d : ℕ} (y : Fin (d+2) → ℝ) (i : Fin (d+2)) :
    Integrable (boundedTerm y i) volume := by
  have hc : Continuous (fun t : ℝ => (y i-t)^d/denominator y i) := by fun_prop
  exact ((ContinuousOn.integrableOn_compact isCompact_Icc hc.continuousOn).mono_set
    Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

 theorem bSpline_integrable {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y) :
    Integrable (bSpline y) volume := by
  have he : bSpline y=(fun a => (d+1:ℝ)*∑ i,boundedTerm y i a) := funext (bSpline_eq_bounded_sum y hy)
  rw [he]
  exact (integrable_finsetSum _ (fun i hi => boundedTerm_integrable y i)).const_mul _

 theorem integral_boundedTerm {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Monotone y) (i : Fin (d+2)) :
    (∫ a : ℝ,boundedTerm y i a) =
      ((y i-y 0)^(d+1)/(d+1:ℝ))/denominator y i := by
  unfold boundedTerm
  rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,integral_div,
    ← intervalIntegral.integral_of_le (hy (Fin.zero_le i)),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^d) (y i),integral_pow]
  simp only [sub_self,zero_pow (by omega : d+1≠0),sub_zero]

/-- The paper's finite-sum spline has integral exactly one, with no
normalization assumption or distributional convention. -/
theorem integral_bSpline {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y) :
    (∫ a : ℝ,bSpline y a)=1 := by
  have he : bSpline y=(fun a => (d+1:ℝ)*∑ i,boundedTerm y i a) := funext (bSpline_eq_bounded_sum y hy)
  rw [he,integral_const_mul,integral_finsetSum _ (fun i hi => boundedTerm_integrable y i)]
  simp_rw [integral_boundedTerm y hy.monotone]
  rw [mul_sum]
  have hn : (d+1:ℝ)≠0 := by positivity
  have ht (i : Fin (d+2)) : (d+1:ℝ)*
      (((y i-y 0)^(d+1)/(d+1:ℝ))/denominator y i)=
        (y i-y 0)^(d+1)/denominator y i := by field_simp
  simp_rw [ht]
  exact barycentric_sub_pow_one y hy.injective (y 0)

end
end Moments.Splines
