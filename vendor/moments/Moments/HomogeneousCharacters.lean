import Moments.MatrixCharacters
import Moments.MinorOrthogonality
import Mathlib.Analysis.Complex.Trigonometric

namespace Moments.PolynomialCharacters
open Matrix Finset TensorPower MeasureTheory
noncomputable section
variable {q k h : ℕ}

 theorem tensorPow_smul (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    tensorPow (k := k) (c • A) = c^k • tensorPow A := by
  ext x y
  simp only [TensorPower.tensorPow_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]

 theorem matrixCharacter_smul (l : IrrepLabel (Equiv.Perm (Fin k)))
    (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    matrixCharacter l (c • A) = c^k * matrixCharacter l A := by
  rw [matrixCharacter,tensorPow_smul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rfl

/-- A scalar unitary matrix, used to project to a fixed homogeneous tensor degree. -/
def scalarUnitary (q : ℕ) (z : ℂ) (hz : ‖z‖=1) : Analytic.Unitary q :=
  ⟨z • (1 : Matrix (Fin q) (Fin q) ℂ),by
    rw [mem_unitaryGroup_iff,star_smul,star_one,smul_mul_smul_comm,one_mul]
    have he : z*star z=1 := by simpa only [starRingEnd_apply,hz,one_pow,Complex.ofReal_one] using Complex.mul_conj' z
    rw [he,one_smul]⟩

 theorem scalarUnitary_mul_val (z : ℂ) (hz : ‖z‖=1) (U : Analytic.Unitary q) :
    (scalarUnitary q z hz*U).val = z • U.val := by
  change (z • (1 : Matrix (Fin q) (Fin q) ℂ))*U.val = _
  rw [smul_mul_assoc,one_mul]

 theorem scalarUnitary_mul_inv_val (z : ℂ) (hz : ‖z‖=1) (U : Analytic.Unitary q) :
    ((scalarUnitary q z hz*U)⁻¹).val = star z • (U⁻¹).val := by
  change star (scalarUnitary q z hz*U).val = _
  rw [scalarUnitary_mul_val,star_smul]
  rfl

/-- An explicit unit-circle dth root of -1, for each positive d. -/
theorem exists_unit_root_neg_one (d : ℕ) (hd : 0<d) :
    ∃ z : ℂ, ‖z‖=1 ∧ z^d=-1 := by
  let z := Complex.exp (((Real.pi/(d:ℝ):ℝ):ℂ)*Complex.I)
  refine ⟨z,Complex.norm_exp_ofReal_mul_I _,?_⟩
  rw [← Complex.exp_nat_mul]
  have hdc : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have he : (d:ℂ)*(((Real.pi/(d:ℝ):ℝ):ℂ)*Complex.I) = (Real.pi:ℂ)*Complex.I := by
    push_cast
    field_simp
  rw [he,Complex.exp_pi_mul_I]

/-- Haar orthogonality between two polynomial characters of different total degrees. -/
theorem integral_matrixCharacter_different_degree
    (l : IrrepLabel (Equiv.Perm (Fin k)))
    (t : IrrepLabel (Equiv.Perm (Fin h))) (hkh : k≠h) :
    (∫ U : Analytic.Unitary q, matrixCharacter l (U⁻¹).val * matrixCharacter t U.val
      ∂Analytic.unitaryHaar q) = 0 := by
  rcases lt_or_gt_of_ne hkh with hlt|hgt
  · obtain ⟨z,hz,hpow⟩ := exists_unit_root_neg_one (h-k) (by omega)
    apply Analytic.integral_eq_zero_of_neg_translate (Analytic.unitaryHaar q) (scalarUnitary q z hz)
    intro U
    rw [scalarUnitary_mul_inv_val,scalarUnitary_mul_val,matrixCharacter_smul,matrixCharacter_smul]
    have hnorm : star z*z=1 := by
      simpa only [starRingEnd_apply,hz,one_pow,Complex.ofReal_one] using Complex.conj_mul' z
    have he : (star z)^k*z^h=-1 := by
      rw [show h=k+(h-k) by omega,pow_add,← mul_assoc,← mul_pow,hnorm,one_pow,one_mul,hpow]
    calc
      (star z)^k*matrixCharacter l (U⁻¹).val*(z^h*matrixCharacter t U.val) =
          ((star z)^k*z^h)*(matrixCharacter l (U⁻¹).val*matrixCharacter t U.val) := by ring
      _ = _ := by rw [he,neg_one_mul]
  · obtain ⟨z,hz,hpow⟩ := exists_unit_root_neg_one (k-h) (by omega)
    apply Analytic.integral_eq_zero_of_neg_translate (Analytic.unitaryHaar q) (scalarUnitary q z hz)
    intro U
    rw [scalarUnitary_mul_inv_val,scalarUnitary_mul_val,matrixCharacter_smul,matrixCharacter_smul]
    have hnorm : star z*z=1 := by
      simpa only [starRingEnd_apply,hz,one_pow,Complex.ofReal_one] using Complex.conj_mul' z
    have hconj : (star z)^(k-h)=-1 := by
      rw [← star_pow,hpow,star_neg,star_one]
    have he : (star z)^k*z^h=-1 := by
      rw [show k=(k-h)+h by omega,pow_add,mul_assoc,← mul_pow,hnorm,one_pow,mul_one,hconj]
    calc
      (star z)^k*matrixCharacter l (U⁻¹).val*(z^h*matrixCharacter t U.val) =
          ((star z)^k*z^h)*(matrixCharacter l (U⁻¹).val*matrixCharacter t U.val) := by ring
      _ = _ := by rw [he,neg_one_mul]

end
end Moments.PolynomialCharacters
