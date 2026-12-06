import EhrhartPoly.Reuse.UnitaryAsymptotics
import EhrhartPoly.Reuse.UnitaryMoments
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace EhrhartPoly
open Filter Asymptotics

/-- A nonzero leading power along the natural ranks determines a complex polynomial’s degree. -/
theorem polynomial_natDegree_of_nat_equivalent (P : Polynomial ℂ) (hP : P ≠ 0) (d : ℕ) (c : ℂ) (hc : c ≠ 0)
    (heq : (fun N : ℕ => P.eval (N : ℂ)) ~[atTop] (fun N : ℕ => c * (N : ℂ)^d)) :
    P.natDegree = d := by
  have ht : Tendsto (fun N : ℕ => (N : ℂ)) atTop (Bornology.cobounded ℂ) :=
    tendsto_natCast_atTop_cobounded
  have hlead : (fun N : ℕ => P.eval (N : ℂ)) ~[atTop]
      (fun N : ℕ => P.leadingCoeff * (N : ℂ)^P.natDegree) :=
    Polynomial.isEquivalent_cobounded_leading_monomial.comp_tendsto ht
  have hleadne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hPpow : (fun N : ℕ => P.eval (N : ℂ)) =O[atTop] (fun N : ℕ => (N : ℂ)^P.natDegree) :=
    hlead.isBigO.trans (isBigO_const_mul_self _ _ _)
  have hpowP : (fun N : ℕ => (N : ℂ)^P.natDegree) =O[atTop] (fun N : ℕ => P.eval (N : ℂ)) :=
    (isBigO_const_mul_left_iff hleadne).mp hlead.isBigO_symm
  have hPpowD : (fun N : ℕ => P.eval (N : ℂ)) =O[atTop] (fun N : ℕ => (N : ℂ)^d) :=
    heq.isBigO.trans (isBigO_const_mul_self _ _ _)
  have hpowDP : (fun N : ℕ => (N : ℂ)^d) =O[atTop] (fun N : ℕ => P.eval (N : ℂ)) :=
    (isBigO_const_mul_left_iff hc).mp heq.isBigO_symm
  have hfreq (n : ℕ) : ∃ᶠ N : ℕ in atTop, (N : ℂ)^n ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact pow_ne_zero n (by exact_mod_cast (by omega : N ≠ 0))
  have hpow {a b : ℕ} (hab : a < b) :
      (fun N : ℕ => (N : ℂ)^a) =o[atTop] (fun N : ℕ => (N : ℂ)^b) :=
    (isLittleO_pow_pow_cobounded_of_lt hab).comp_tendsto ht
  apply le_antisymm
  · by_contra h
    exact (hpow (by omega : d < P.natDegree)).not_isBigO (hfreq d) (hpowP.trans hPpowD)
  · by_contra h
    exact (hpow (by omega : P.natDegree < d)).not_isBigO (hfreq P.natDegree) (hpowDP.trans hPpow)

theorem degreeU_pos (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : 0 < degreeU k q := by
  have hkpow : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  have hqpow : 1 ≤ q ^ 2 := le_trans hq (Nat.le_self_pow (by decide) q)
  have hprod := Nat.mul_le_mul_left (k ^ 2) hqpow
  simp only [mul_one] at hprod
  unfold degreeU
  omega

theorem unitaryMoMPolynomial_natDegree (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (P : Polynomial ℂ)
    (hP : IsUnitaryMoMPolynomial k q P) : P.natDegree = degreeU k q := by
  obtain ⟨c, hc, herror⟩ := Reuse.momU_positive_leading_asymptotic k q hk hq
  have hPne : P ≠ 0 := by
    intro heq
    have hn := Reuse.unitaryMoMPolynomial_eval_nat_ne_zero k q P hP hq 1 (by omega)
    apply hn
    rw [heq, Polynomial.eval_zero]
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hf : (fun N : ℕ => (momU N k q : ℂ) - (c : ℂ)*(N : ℂ)^degreeU k q) =
      (fun N : ℕ => ((momU N k q - c*(N : ℝ)^degreeU k q : ℝ) : ℂ)) := by
    funext N
    push_cast
    rfl
  have hg : (fun N : ℕ => (N : ℂ)^(degreeU k q - 1)) =
      (fun N : ℕ => (((N : ℝ)^(degreeU k q - 1) : ℝ) : ℂ)) := by
    funext N
    push_cast
    rfl
  have hC : (fun N : ℕ => (momU N k q : ℂ) - (c : ℂ)*(N : ℂ)^degreeU k q) =O[atTop]
      (fun N : ℕ => (N : ℂ)^(degreeU k q - 1)) := by
    rw [hf, hg, ← isBigO_norm_norm]
    simpa only [Complex.norm_real] using herror.norm_norm
  have hevent : (fun N : ℕ => (momU N k q : ℂ) - (c : ℂ)*(N : ℂ)^degreeU k q) =ᶠ[atTop]
      (fun N : ℕ => P.eval (N : ℂ) - (c : ℂ)*(N : ℂ)^degreeU k q) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hP N (by omega)]
  have hPE := hC.congr' hevent (Filter.EventuallyEq.refl _ _)
  have hlt : degreeU k q - 1 < degreeU k q := by
    have := degreeU_pos k q hk hq
    omega
  have hsmall : (fun N : ℕ => (N : ℂ)^(degreeU k q - 1)) =o[atTop]
      (fun N : ℕ => (N : ℂ)^degreeU k q) :=
    (isLittleO_pow_pow_cobounded_of_lt hlt).comp_tendsto tendsto_natCast_atTop_cobounded
  have hmain : (fun N : ℕ => P.eval (N : ℂ)) ~[atTop]
      (fun N : ℕ => (c : ℂ)*(N : ℂ)^degreeU k q) :=
    (hPE.trans_isLittleO hsmall).const_mul_right hcn
  exact polynomial_natDegree_of_nat_equivalent P hPne (degreeU k q) (c : ℂ) hcn hmain

end EhrhartPoly
