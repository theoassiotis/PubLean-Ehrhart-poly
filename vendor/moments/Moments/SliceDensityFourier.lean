import Moments.CubeLaplaceTransform
import Mathlib.Analysis.Fourier.Inversion

namespace Moments.Slices
open MeasureTheory
open scoped FourierTransform
noncomputable section

/-- The Fourier line parameter in the normalization used by the paper. -/
def fourierParameter (u : ℝ) : ℂ := ((2*Real.pi*u:ℝ):ℂ)*Complex.I

def complexSliceDensity (r : ℕ) (c : ℝ) : ℂ := (sliceDensity r c:ℂ)

 theorem complexSliceDensity_continuous {r : ℕ} (hr : 0<r) : Continuous (complexSliceDensity r) :=
  Complex.ofRealCLM.continuous.comp (sliceDensity_continuous hr)

 theorem complexSliceDensity_integrable {r : ℕ} (hr : 0<r) : Integrable (complexSliceDensity r) :=
  (sliceDensity_integrable hr).ofReal

/-- Exact Fourier/Hankel identification, obtained from the genuine normalized
slice Fubini theorem and Andréief. -/
theorem fourier_sliceDensity (r : ℕ) (u : ℝ) :
    𝓕 (complexSliceDensity r) u=
      ((r+1).factorial:ℂ)*Moments.Hankel.hankelDet (r+1) (fourierParameter u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (c : ℝ) : Complex.exp (((-2*Real.pi*c*u:ℝ):ℂ)*Complex.I)=
      Complex.exp (-fourierParameter u*(c:ℂ)) := by
    congr 1
    unfold fourierParameter
    push_cast
    ring
  simp_rw [he]
  change (∫ c : ℝ,Complex.exp (-fourierParameter u*(c:ℂ))*(sliceDensity r c:ℂ))=_
  exact laplace_sliceDensity r (fourierParameter u)

 theorem norm_fourierParameter (u : ℝ) : ‖fourierParameter u‖=2*Real.pi*|u| := by
  simp [fourierParameter,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos Real.pi_pos]

 theorem norm_exp_neg_fourierParameter (u : ℝ) : ‖Complex.exp (-fourierParameter u)‖=1 := by
  rw [Complex.norm_exp]
  simp [fourierParameter]

end
end Moments.Slices
