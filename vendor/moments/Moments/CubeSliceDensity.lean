import Moments.VandermondeSlice

namespace Moments.Slices
open Set Finset MeasureTheory Moments.ContinuousGT
open scoped Classical
noncomputable section

/-- The density of the cube Vandermonde weight under the coordinate sum. -/
def sliceDensity (r : ℕ) (c : ℝ) : ℝ :=
  ∫ x,cubeVandermonde (r+1) x ∂sumMeasure r c

 theorem sliceDensity_eq_integral (r : ℕ) (c : ℝ) :
    sliceDensity r c=∫ u : Fin r → ℝ,cubeVandermonde (r+1) (embed r c u) :=
  integral_sumMeasure _ _ _

 theorem vandermondeSquared_nonneg (n : ℕ) (x : Fin n → ℝ) : 0≤vandermondeSquared n x :=
  sq_nonneg _

 theorem vandermondeSquared_le_one (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) :
    vandermondeSquared n x≤1 := by
  unfold vandermondeSquared
  rw [Matrix.det_vandermonde,← Finset.prod_pow]
  apply prod_le_one₀
  · intro i hi; exact sq_nonneg _
  · intro i hi
    rw [← Finset.prod_pow]
    apply prod_le_one₀
    · intro j hj; exact sq_nonneg _
    · intro j hj
      apply (sq_le_one_iff_abs_le_one _).mpr
      apply abs_le.mpr
      constructor <;> linarith [(hx i).1,(hx i).2,(hx j).1,(hx j).2]

 theorem cubeVandermonde_nonneg (n : ℕ) (x : Fin n → ℝ) : 0≤cubeVandermonde n x := by
  unfold cubeVandermonde
  split_ifs
  · exact vandermondeSquared_nonneg _ _
  · exact le_rfl

 theorem cubeVandermonde_le_one (n : ℕ) (x : Fin n → ℝ) : cubeVandermonde n x≤1 := by
  unfold cubeVandermonde
  split_ifs with hx
  · exact vandermondeSquared_le_one _ _ hx
  · exact zero_le_one

 theorem cubeVandermonde_measurable (n : ℕ) : Measurable (cubeVandermonde n) := by
  have hs : IsClosed {x : Fin n → ℝ | ∀ i,0≤x i ∧ x i≤1} := by
    simp only [setOf_forall,setOf_and]
    exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const))
  have he : cubeVandermonde n=
      {x : Fin n → ℝ | ∀ i,0≤x i ∧ x i≤1}.indicator (vandermondeSquared n) := by
    funext x
    simp [cubeVandermonde,Set.indicator]
  rw [he]
  exact (vandermondeSquared_continuous n).measurable.indicator hs.measurableSet

/-- All free entries of the slice parametrization are actual cube entries. -/
theorem cubeVandermonde_embed_zero_of_outside (r : ℕ) (c : ℝ) (u : Fin r → ℝ)
    (hu : u∉Icc (0 : Fin r → ℝ) 1) : cubeVandermonde (r+1) (embed r c u)=0 := by
  unfold cubeVandermonde
  apply if_neg
  intro h
  apply hu
  constructor <;> intro i
  · change (0:ℝ)≤u i
    simpa only [embed_castSucc] using (h i.castSucc).1
  · change u i≤(1:ℝ)
    simpa only [embed_castSucc] using (h i.castSucc).2

/-- A single integrable dominator works for all sum parameters. -/
theorem cubeVandermonde_embed_bound (r : ℕ) (c : ℝ) (u : Fin r → ℝ) :
    ‖cubeVandermonde (r+1) (embed r c u)‖≤
      (Icc (0 : Fin r → ℝ) 1).indicator (fun _ => (1:ℝ)) u := by
  by_cases hu : u∈Icc (0 : Fin r → ℝ) 1
  · rw [Set.indicator_of_mem hu,Real.norm_eq_abs,
      abs_of_nonneg (cubeVandermonde_nonneg _ _)]
    exact cubeVandermonde_le_one _ _
  · rw [Set.indicator_of_notMem hu,cubeVandermonde_embed_zero_of_outside r c u hu,norm_zero]

 theorem freeCube_dominator_integrable (r : ℕ) :
    Integrable ((Icc (0 : Fin r → ℝ) 1).indicator (fun _ => (1:ℝ))) volume :=
  (integrableOn_const (μ := volume) (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc

/-- The density vanishes outside the sum range [0,r+1]. -/
theorem sliceDensity_support (r : ℕ) (c : ℝ) (hc : c∉Icc (0:ℝ) (r+1:ℝ)) :
    sliceDensity r c=0 := by
  rw [sliceDensity_eq_integral]
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  unfold cubeVandermonde
  apply if_neg
  intro h
  have hl : (0:ℝ)≤∑ i,embed r c u i := sum_nonneg (fun i hi => (h i).1)
  have hu : (∑ i,embed r c u i)≤∑ _i : Fin (r+1),(1:ℝ) :=
    sum_le_sum (fun i hi => (h i).2)
  rw [sum_embed] at hl hu
  have hsum : (∑ _i : Fin (r+1),(1:ℝ))=(r+1:ℝ) := by simp
  rw [hsum] at hu
  exact hc ⟨hl,hu⟩

/-- The affine slice parametrization is jointly continuous in its sum and
free coordinates, which is used for parameter limits and Fourier Fubini. -/
theorem embed_joint_continuous (r : ℕ) :
    Continuous (fun p : ℝ × (Fin r → ℝ) => embed r p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [embed_last]
    exact continuous_fst.sub (continuous_finsetSum _ (fun j hj => (continuous_apply j).comp continuous_snd))
  · simp only [embed_castSucc]
    exact (continuous_apply j).comp continuous_snd

end
end Moments.Slices
