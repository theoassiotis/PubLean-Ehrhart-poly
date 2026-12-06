import Moments.MinorNormalization

namespace Moments.Analytic
open Matrix MeasureTheory Equiv
noncomputable section

/-- The exact squared-minor expectation is the reciprocal binomial coefficient. -/
theorem integral_minorSquare_eq {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (r : n → Fin N) (hr : Function.Injective r) :
    (∫ U : Unitary N, minorSquare U r r ∂unitaryHaar N) =
      1/(N.choose (Fintype.card n):ℂ) := by
  have h := integral_minorSquare_normalization r hr
  rw [Fintype.card_embedding_eq,Fintype.card_perm,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc] at h
  have hf : ((Fintype.card n).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : (N.choose (Fintype.card n):ℂ) *
      (∫ U : Unitary N, minorSquare U r r ∂unitaryHaar N) = 1 :=
    mul_left_cancel₀ hf (by simpa only [mul_one] using h)
  have hc : (N.choose (Fintype.card n):ℂ) ≠ 0 := by
    intro hc
    rw [hc,zero_mul] at h1
    exact zero_ne_one h1
  apply (eq_div_iff hc).mpr
  simpa only [mul_comm] using h1

/-- A real-valued form of the principal-minor normalization, including the empty minor. -/
theorem integral_principalMinor_sqnorm {N : ℕ} (S : Finset (Fin N)) :
    (∫ U : Unitary N, ‖principalMinor U S‖^2 ∂unitaryHaar N) =
      1/(N.choose S.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (U : Unitary N) : ((‖principalMinor U S‖^2:ℝ):ℂ) =
      minorSquare U (fun a : S => a.val) (fun a : S => a.val) := by
    simpa only [minorSquare,principalMinor,starRingEnd_apply,Complex.ofReal_pow] using
      (Complex.mul_conj' (principalMinor U S)).symm
  simp_rw [he]
  rw [integral_minorSquare_eq _ Subtype.val_injective]
  simp

end
end Moments.Analytic
