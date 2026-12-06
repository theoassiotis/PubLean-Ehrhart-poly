import Moments.HankelFourierIntegrable
import Moments.Section4Two

namespace Moments.Slices
open MeasureTheory
open scoped FourierTransform
noncomputable section

 theorem fourier_sliceDensity_integrable {r : ℕ} (hr : 0<r) :
    Integrable (𝓕 (complexSliceDensity r)) := by
  have h := (Hankel.hankelDet_fourier_integrable (n:=r+1) (by omega)).const_mul
    (((r+1).factorial:ℕ):ℂ)
  exact h.congr (Filter.Eventually.of_forall (fun u => (fourier_sliceDensity r u).symm))

/-- Pointwise, absolutely convergent Fourier inversion for the actual cube
slice density. No distributional delta or assumed inversion formula is used. -/
theorem sliceDensity_fourier_inversion {r : ℕ} (hr : 0<r) (c : ℝ) :
    (sliceDensity r c:ℂ)=((r+1).factorial:ℂ)*
      ∫ u : ℝ,Complex.exp (fourierParameter u*(c:ℂ))*Hankel.hankelDet (r+1) (fourierParameter u) := by
  have h := (complexSliceDensity_integrable hr).fourierInv_fourier_eq
    (fourier_sliceDensity_integrable hr) (complexSliceDensity_continuous hr).continuousAt (v:=c)
  rw [Real.fourierInv_eq'] at h
  simp_rw [fourier_sliceDensity] at h
  have he (u : ℝ) : Complex.exp (((2*Real.pi*inner ℝ u c:ℝ):ℂ)*Complex.I)=
      Complex.exp (fourierParameter u*(c:ℂ)) := by
    congr 1
    simp only [real_inner_comm,Real.inner_apply,fourierParameter]
    push_cast
    ring
  simp_rw [he] at h
  change (∫ u : ℝ,Complex.exp (fourierParameter u*(c:ℂ))*
    (((r+1).factorial:ℂ)*Hankel.hankelDet (r+1) (fourierParameter u)))=(sliceDensity r c:ℂ) at h
  rw [← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

end
end Moments.Slices

namespace Moments.Pyramid
open MeasureTheory Moments.ContinuousGT Moments.Slices
noncomputable section

/-- The Fourier/Hankel formula in §4.3, with the exact integer Barnes-G
normalization. The row count (2β-1)+1 is proved equal to 2β. -/
theorem leadingCoefficient_two_fourier (β : ℕ) (hβ : 0<β) :
    (Lattice.leadingCoefficient 2 β hβ:ℂ)=
      (∫ u : ℝ,Complex.exp (fourierParameter u*(β:ℂ))*
        Hankel.hankelDet (2*β) (fourierParameter u)) /
          (gtNormalizer (2*β):ℂ)^2 := by
  have hr : 0<2*β-1 := by omega
  have hc := leadingCoefficient_two_cube_vandermonde β hβ
  change Lattice.leadingCoefficient 2 β hβ=
    sliceDensity (2*β-1) (β:ℝ)/
      ((((2*β-1)+1).factorial:ℝ)*gtNormalizer ((2*β-1)+1)^2) at hc
  have hrow : 2*β-1+1=2*β := by omega
  have h := sliceDensity_fourier_inversion hr (β:ℝ)
  rw [hrow] at h hc
  have hcC := congrArg Complex.ofReal hc
  push_cast at hcC
  rw [hcC,h]
  have hf : ((2*β).factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg : (gtNormalizer (2*β):ℂ)≠0 := by exact_mod_cast ne_of_gt (gtNormalizer_pos _)
  push_cast
  field_simp
  congr 1
  funext u
  rw [mul_comm (fourierParameter u)]

end
end Moments.Pyramid
