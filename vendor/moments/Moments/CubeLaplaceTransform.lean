import Moments.SumCoordinates
import Moments.HankelDeterminant

namespace Moments.Slices
open Set Finset MeasureTheory Moments.ContinuousGT
open scoped Classical
noncomputable section

 theorem cube_bounds_iff (n : ℕ) (x : Fin n → ℝ) :
    x∈Set.Icc (0 : Fin n → ℝ) 1 ↔ ∀ i,0≤x i ∧ x i≤1 := by
  constructor
  · intro h i
    exact ⟨h.1 i,h.2 i⟩
  · intro h
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩

 theorem ofReal_vandermonde_det {n : ℕ} (x : Fin n → ℝ) :
    ((Matrix.det (Matrix.vandermonde x):ℝ):ℂ)=
      Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))) := by
  have h := Complex.ofRealHom.map_det (Matrix.vandermonde x)
  have he : Complex.ofRealHom.mapMatrix (Matrix.vandermonde x)=
      Matrix.vandermonde (fun i => (x i:ℂ)) := by
    funext i j
    change Complex.ofRealHom (x i^j.val)=(x i:ℂ)^j.val
    exact map_pow Complex.ofRealHom (x i) j.val
  rw [he] at h
  exact h

 theorem ofReal_vandermondeSquared {n : ℕ} (x : Fin n → ℝ) :
    (vandermondeSquared n x:ℂ)=(Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))))^2 := by
  change Complex.ofRealHom ((Matrix.det (Matrix.vandermonde x))^2)=_
  rw [map_pow]
  change (((Matrix.det (Matrix.vandermonde x):ℝ):ℂ))^2=_
  rw [ofReal_vandermonde_det]

/-- The full-cube exponential weight, on ambient Lebesgue coordinates. -/
def cubeLaplaceWeight (n : ℕ) (t : ℂ) (x : Fin n → ℝ) : ℂ :=
  (cubeVandermonde n x:ℂ)*Complex.exp (-t*∑ i,(x i:ℂ))

 theorem cubeLaplaceWeight_indicator (n : ℕ) (t : ℂ) :
    cubeLaplaceWeight n t=(Set.Icc (0 : Fin n → ℝ) 1).indicator
      (fun x => (vandermondeSquared n x:ℂ)*Complex.exp (-t*∑ i,(x i:ℂ))) := by
  funext x
  by_cases hx : x∈Set.Icc (0 : Fin n → ℝ) 1
  · rw [cubeLaplaceWeight,cubeVandermonde,if_pos ((cube_bounds_iff n x).mp hx),Set.indicator_of_mem hx]
  · rw [cubeLaplaceWeight,cubeVandermonde,if_neg (fun h => hx ((cube_bounds_iff n x).mpr h)),
      Set.indicator_of_notMem hx]
    simp

 theorem cubeLaplaceWeight_integrable (n : ℕ) (t : ℂ) : Integrable (cubeLaplaceWeight n t) := by
  rw [cubeLaplaceWeight_indicator]
  have hP : Continuous (fun x : Fin n → ℝ =>
      (vandermondeSquared n x:ℂ)*Complex.exp (-t*∑ i,(x i:ℂ))) := by
    apply Continuous.mul
    · exact Complex.ofRealCLM.continuous.comp (vandermondeSquared_continuous n)
    · apply Complex.continuous_exp.comp
      exact continuous_const.mul (continuous_finsetSum _ (fun i hi =>
        Complex.ofRealCLM.continuous.comp (continuous_apply i)))
  exact (hP.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

/-- The full-cube integral is exactly the Andréief Hankel determinant. -/
theorem integral_cubeLaplaceWeight (n : ℕ) (t : ℂ) :
    (∫ x : Fin n → ℝ,cubeLaplaceWeight n t x)=(n.factorial:ℂ)*Moments.Hankel.hankelDet n t := by
  rw [cubeLaplaceWeight_indicator,integral_indicator measurableSet_Icc]
  have he : (fun x : Fin n → ℝ => (vandermondeSquared n x:ℂ)*Complex.exp (-t*∑ i,(x i:ℂ)))=
      (fun x => (Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))))^2*Complex.exp (-t*∑ i,(x i:ℂ))) := by
    funext x
    rw [ofReal_vandermondeSquared]
  rw [he]
  change (∫ x : Fin n → ℝ,
    (Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))))^2*Complex.exp (-t*∑ i,(x i:ℂ))
      ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (Set.Icc 0 1))=_
  rw [← Set.pi_univ_Icc,Measure.restrict_pi_pi]
  exact Moments.Hankel.andreief_hankel n t

theorem laplace_sliceDensity (r : ℕ) (t : ℂ) :
    (∫ c : ℝ,Complex.exp (-t*(c:ℂ))*(sliceDensity r c:ℂ))=
      ((r+1).factorial:ℂ)*Moments.Hankel.hankelDet (r+1) t := by
  rw [← integral_cubeLaplaceWeight (r+1) t,
    integral_sumSlices r _ (cubeLaplaceWeight_integrable (r+1) t)]
  apply integral_congr_ae
  filter_upwards [] with c
  rw [integral_sumMeasure_complex]
  have he (u : Fin r → ℝ) : cubeLaplaceWeight (r+1) t (embed r c u)=
      Complex.exp (-t*(c:ℂ))*(cubeVandermonde (r+1) (embed r c u):ℂ) := by
    unfold cubeLaplaceWeight
    have hs : (∑ i,(embed r c u i:ℂ))=(c:ℂ) := by
      have hs0 := congrArg Complex.ofReal (sum_embed r c u)
      push_cast at hs0
      exact hs0
    rw [hs]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  rw [sliceDensity_eq_integral]
  have hi : Integrable (fun u : Fin r → ℝ => cubeVandermonde (r+1) (embed r c u)) :=
    ((embed_continuous r c).measurableEmbedding (embed_injective r c)).integrable_map_iff.mp
      (cubeVandermonde_integrable r c)
  exact (Complex.ofRealCLM.integral_comp_comm hi).symm

end
end Moments.Slices
