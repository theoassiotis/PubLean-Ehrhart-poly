import Moments.BSplineNormalization
import Moments.BarycentricRecursion

namespace Moments.Splines
open Finset MeasureTheory Set
noncomputable section
open scoped Classical

/-- A truncated power restricted to a half-line is an ordinary compactly
supported integrable function. -/
def anchoredTerm {d : ℕ} (y : Fin (d+2) → ℝ) (i : Fin (d+2)) (l : ℝ) (t : ℝ) : ℝ :=
  (Set.Ico l (y i)).indicator (fun t => (y i-t)^d/denominator y i) t

 theorem anchoredTerm_integrable {d : ℕ} (y : Fin (d+2) → ℝ) (i : Fin (d+2)) (l : ℝ) :
    Integrable (anchoredTerm y i l) volume := by
  have hc : Continuous (fun t : ℝ => (y i-t)^d/denominator y i) := by fun_prop
  exact ((ContinuousOn.integrableOn_compact isCompact_Icc hc.continuousOn).mono_set
    Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

 theorem integral_anchoredTerm {d : ℕ} (y : Fin (d+2) → ℝ) (i : Fin (d+2)) (l : ℝ) :
    (∫ t : ℝ,anchoredTerm y i l t)=
      if l<y i then ((y i-l)^(d+1)/(d+1:ℝ))/denominator y i else 0 := by
  by_cases hl : l<y i
  · rw [if_pos hl]
    unfold anchoredTerm
    rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,integral_div,
      ← intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^d) (y i),integral_pow]
    simp only [sub_self,zero_pow (by omega : d+1≠0),sub_zero]
  · have he : Set.Ico l (y i)=∅ := Set.Ico_eq_empty_of_le (le_of_not_gt hl)
    simp [anchoredTerm,he,hl]

/-- The explicit upper-tail primitive of the normalized spline. -/
def tailSpline {d : ℕ} (y : Fin (d+2) → ℝ) (a : ℝ) : ℝ :=
  ∑ i, if a<y i then (y i-a)^(d+1)/denominator y i else 0

 theorem integral_bSpline_Ici {d : ℕ} (y : Fin (d+2) → ℝ) (a : ℝ) :
    (∫ t : ℝ in Set.Ici a,bSpline y t)=tailSpline y a := by
  rw [← integral_indicator measurableSet_Ici]
  have he (t : ℝ) : (Set.Ici a).indicator (bSpline y) t =
      (d+1:ℝ)*∑ i,anchoredTerm y i a t := by
    simp only [Set.indicator,Set.mem_Ici,bSpline,anchoredTerm,Set.mem_Ico]
    by_cases ht : a≤t
    · simp only [ht,true_and,ite_true]
    · simp only [if_neg ht,ht,false_and,if_false,sum_const_zero,mul_zero]
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun i hi => anchoredTerm_integrable y i a),mul_sum]
  simp_rw [integral_anchoredTerm]
  unfold tailSpline
  apply sum_congr rfl
  intro i hi
  split_ifs
  · have hn : (d+1:ℝ)≠0 := by positivity
    field_simp
  · simp

 theorem integral_bSpline_Iic {d : ℕ} (y : Fin (d+2) → ℝ) (hy : StrictMono y) (a : ℝ) :
    (∫ t : ℝ in Set.Iic a,bSpline y t)=1-tailSpline y a := by
  have h := integral_add_compl (s := Set.Iic a) measurableSet_Iic (bSpline_integrable y hy)
  rw [integral_bSpline y hy] at h
  rw [Set.compl_Iic,← integral_Ici_eq_integral_Ioi,integral_bSpline_Ici] at h
  linarith

end
end Moments.Splines
