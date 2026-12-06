import Moments.CubeLaplaceTransform
import Moments.EndpointPainleve

namespace Moments.Hankel
open Set Finset MeasureTheory Moments.Slices
noncomputable section

 def realCubeIntegrand (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
   vandermondeSquared n x*Real.exp (-t*∑ i,x i)

 theorem realCubeIntegrand_continuous (n : ℕ) (t : ℝ) :
    Continuous (realCubeIntegrand n t) := by
  apply Continuous.mul (vandermondeSquared_continuous n)
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ (fun i hi => continuous_apply i)))

 theorem realCubeIntegrand_nonneg (n : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    0≤realCubeIntegrand n t x := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

 theorem interior_distinct_tuple (n : ℕ) :
    ∃ x : Fin n → ℝ,(∀ i,0<x i ∧ x i<1) ∧ Function.Injective x := by
  let x : Fin n → ℝ := fun i => ((i.val:ℝ)+1)/((n:ℝ)+1)
  have hn : 0<(n:ℝ)+1 := by positivity
  refine ⟨x,?_,?_⟩
  · intro i
    constructor
    · dsimp [x]; positivity
    · dsimp [x]
      apply (div_lt_one hn).mpr
      have hi : (i.val:ℝ)<(n:ℝ) := by exact_mod_cast i.isLt
      linarith
  · intro i j hij
    apply Fin.ext
    have he : (i.val:ℝ)+1=(j.val:ℝ)+1 := (div_left_inj' (ne_of_gt hn)).mp hij
    have hv : (i.val:ℝ)=(j.val:ℝ) := by linarith
    exact_mod_cast hv

 theorem realCubeIntegral_pos (n : ℕ) (t : ℝ) :
    0<∫ x : Fin n → ℝ in Icc 0 1,realCubeIntegrand n t x := by
  let P := realCubeIntegrand n t
  have hP := realCubeIntegrand_continuous n t
  have hI : IntegrableOn P (Icc 0 1) := hP.continuousOn.integrableOn_compact isCompact_Icc
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (realCubeIntegrand_nonneg n t)) hI).mpr
  let U : Set (Fin n → ℝ) := Set.pi univ (fun _ => Ioo (0:ℝ) 1)
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hsub : U∩Function.support P ⊆ Function.support P∩Icc 0 1 := by
    intro x hx
    refine ⟨hx.2,?_,?_⟩
    · intro i
      exact (hx.1 i (mem_univ i)).1.le
    · intro i
      exact (hx.1 i (mem_univ i)).2.le
  have hnonempty : (U∩Function.support P).Nonempty := by
    obtain ⟨x,hx,hinj⟩ := interior_distinct_tuple n
    refine ⟨x,?_,?_⟩
    · exact fun i hi => hx i
    · change realCubeIntegrand n t x≠0
      apply mul_ne_zero
      · exact pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
      · exact ne_of_gt (Real.exp_pos _)
  exact lt_of_lt_of_le ((hU.inter hP.isOpen_support).measure_pos volume hnonempty) (measure_mono hsub)

 theorem ofReal_realCubeIntegral (n : ℕ) (t : ℝ) :
    (((∫ x : Fin n → ℝ in Icc 0 1,realCubeIntegrand n t x):ℝ):ℂ)=
      (n.factorial:ℂ)*hankelDet n (t:ℂ) := by
  have h := integral_cubeLaplaceWeight n (t:ℂ)
  rw [cubeLaplaceWeight_indicator,integral_indicator measurableSet_Icc] at h
  have he (x : Fin n → ℝ) :
      (vandermondeSquared n x:ℂ)*Complex.exp (-(t:ℂ)*∑ i,(x i:ℂ))=
        (realCubeIntegrand n t x:ℂ) := by
    unfold realCubeIntegrand
    push_cast
    rfl
  simp_rw [he] at h
  have hI : IntegrableOn (realCubeIntegrand n t) (Icc 0 1) volume :=
    (realCubeIntegrand_continuous n t).continuousOn.integrableOn_compact isCompact_Icc
  have hmap : (∫ x : Fin n → ℝ in Icc 0 1,(realCubeIntegrand n t x:ℂ))=
      (((∫ x : Fin n → ℝ in Icc 0 1,realCubeIntegrand n t x):ℝ):ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hI
  exact hmap.symm.trans h

/-- The actual exponential-weight Hankel determinant is positive on the real
axis, so the logarithmic derivative has no real poles. -/
theorem hankelDet_real_re_pos (n : ℕ) (t : ℝ) : 0<(hankelDet n (t:ℂ)).re := by
  have h := congrArg Complex.re (ofReal_realCubeIntegral n t)
  have hp := realCubeIntegral_pos n t
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at h
  have hf : 0<(n.factorial:ℝ) := by positivity
  nlinarith

 theorem hankelDet_real_ne_zero (n : ℕ) (t : ℝ) : hankelDet n (t:ℂ)≠0 := by
  intro h
  have hp := hankelDet_real_re_pos n t
  rw [h,Complex.zero_re] at hp
  exact lt_irrefl _ hp

 theorem section4_painleve_real (β : ℕ) (hβ : 0<β) (t : ℝ) :
    ((t:ℂ)*deriv (deriv (sigma (2*β))) (t:ℂ))^2=
      (sigma (2*β) (t:ℂ)+(4*(β:ℂ)-(t:ℂ))*deriv (sigma (2*β)) (t:ℂ))^2-
        4*(deriv (sigma (2*β)) (t:ℂ))^2*
          ((2*(β:ℂ))^2-sigma (2*β) (t:ℂ)+(t:ℂ)*deriv (sigma (2*β)) (t:ℂ)) :=
  section4_painleve β hβ (t:ℂ) (hankelDet_real_ne_zero _ t)

end
end Moments.Hankel
