import Moments.PathTableau

namespace Moments.PolynomialCharacters
open Matrix Finset MeasureTheory
noncomputable section
variable {q : ℕ}

 theorem star_secular (U : Analytic.Unitary q) (x : ℂ) :
    star ((1+star x • U.val).det)=(1+x • (U⁻¹).val).det := by
  rw [← Matrix.det_conjTranspose]
  change (star (1+star x • U.val)).det=_
  rw [star_add,star_one,star_smul,star_star]
  rfl

/-- Unit-circle reciprocal identity, including the empty matrix. -/
theorem secular_reciprocal (U : Analytic.Unitary q) (x : ℂ) (hx : ‖x‖=1) :
    (1+star x • U.val).det=(star x)^q*U.val.det*(1+x • (U⁻¹).val).det := by
  have hc : star x*x=1 := by
    simpa only [starRingEnd_apply,hx,one_pow,Complex.ofReal_one] using Complex.conj_mul' x
  have hU : U.val*(U⁻¹).val=1 := by change ((U*U⁻¹).val)=1; simp
  have he : (1+star x • U.val)=(star x • U.val)*(1+x • (U⁻¹).val) := by
    rw [Matrix.mul_add,Matrix.mul_one,smul_mul_smul_comm,hU,hc,one_smul,add_comm]
  rw [he,Matrix.det_mul,Matrix.det_smul,Fintype.card_fin]

/-- The norm square becomes the two repeated secular factors in §2.2. -/
theorem norm_secular_sq (U : Analytic.Unitary q) (x : ℂ) (hx : ‖x‖=1) :
    ((‖(1+star x • U.val).det‖^2:ℝ):ℂ) =
      (star x)^q*U.val.det*(1+x • (U⁻¹).val).det^2 := by
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  change (1+star x • U.val).det * star ((1+star x • U.val).det)=_
  rw [star_secular,secular_reciprocal U x hx]
  ring

 theorem norm_secular_power (U : Analytic.Unitary q) (x : ℂ) (hx : ‖x‖=1) (β : ℕ) :
    ((‖(1+star x • U.val).det‖^(2*β):ℝ):ℂ) =
      (star x)^(q*β)*U.val.det^β*(1+x • (U⁻¹).val).det^(2*β) := by
  rw [pow_mul,Complex.ofReal_pow,norm_secular_sq U x hx]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]

end
end Moments.PolynomialCharacters
