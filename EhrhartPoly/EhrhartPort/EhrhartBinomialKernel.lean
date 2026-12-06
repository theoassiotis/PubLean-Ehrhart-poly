import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-! # The binomial kernel at every nonnegative index

For a numerator shift at most the pole order minus one, the usual
Hilbert polynomial is correct at all indices, including those before the
shift. Its values at these small indices vanish by Pochhammer roots.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem preHilbertPoly_eval_zero_of_lt (d j n : ℕ) (hjd : j ≤ d) (hnj : n < j) :
    (preHilbertPoly K d j).eval (n : K) = 0 := by
  simp only [preHilbertPoly,eval_smul,eval_comp,eval_add,eval_sub,eval_X,eval_C,eval_one,
    smul_eq_mul]
  have hr : (ascPochhammer K d).eval ((n : K)-(j : K)+1) = 0 := by
    apply (ascPochhammer_eval_eq_zero_iff d _).mpr
    refine ⟨j-n-1,by omega,?_⟩
    have hj : j-n-1+n+1=j := by omega
    have hcast : (j-n-1 : ℕ) + (n : K)+1 = (j : K) := by exact_mod_cast hj
    linear_combination hcast
  rw [hr,mul_zero]

/-- The finite-shift bound removes every exceptional small index. -/
theorem shifted_simple_pole_coeff_all (d j n : ℕ) (hjd : j ≤ d) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries K)^j *
      (PowerSeries.invOneSubPow K (d+1)).val) =
        (preHilbertPoly K d j).eval (n : K) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hjn : j ≤ n
  · rw [if_pos hjn,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk,
      preHilbertPoly_eq_choose_add_sub K d (by omega)]
    congr 2 <;> omega
  · rw [if_neg hjn,preHilbertPoly_eval_zero_of_lt d j n hjd (by omega)]

def stretchSeries (h : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.subst ((PowerSeries.X : PowerSeries K)^h) f

omit [CharZero K] in
theorem stretchSeries_coeff (h n : ℕ) (hh : 0 < h) (f : PowerSeries K) :
    PowerSeries.coeff n (stretchSeries h f) =
      if h ∣ n then PowerSeries.coeff (n/h) f else 0 := by
  classical
  rw [stretchSeries,PowerSeries.coeff_subst' (PowerSeries.HasSubst.X_pow (Nat.ne_of_gt hh))]
  simp only [← pow_mul,PowerSeries.coeff_X_pow,smul_eq_mul]
  by_cases hn : h ∣ n
  · rw [if_pos hn]
    rw [finsum_eq_single _ (n/h)]
    · rw [Nat.mul_div_cancel' hn,if_pos rfl,mul_one]
    · intro i hi
      have hni : n ≠ h*i := by
        intro he
        have : n/h=i := by rw [he,Nat.mul_div_right _ hh]
        exact hi this.symm
      rw [if_neg hni,mul_zero]
  · rw [if_neg hn]
    have hz (i : ℕ) : PowerSeries.coeff i f*(if n=h*i then (1 : K) else 0) = 0 := by
      have hni : n ≠ h*i := fun he => hn ⟨i,he⟩
      rw [if_neg hni,mul_zero]
    simp only [hz,finsum_zero]

omit [CharZero K] in
theorem stretchSeries_mul_denominator (h d : ℕ) (hh : 0 < h) :
    stretchSeries h (PowerSeries.invOneSubPow K d).val *
      (1-(PowerSeries.X : PowerSeries K)^h)^d = 1 := by
  let F := PowerSeries.substAlgHom (R := K) (PowerSeries.HasSubst.X_pow (R := K) (Nat.ne_of_gt hh))
  have he := congrArg F (PowerSeries.invOneSubPow K d).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at he
  dsimp only [F] at he
  simpa only [map_mul,map_pow,map_sub,map_one,PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom,stretchSeries] using he

def periodicPole (h d : ℕ) : PowerSeries K :=
  stretchSeries h (PowerSeries.invOneSubPow K (d+1)).val

omit [CharZero K] in
theorem periodicPole_coeff (h d n : ℕ) (hh : 0 < h) :
    PowerSeries.coeff n (periodicPole h d : PowerSeries K) =
      if h ∣ n then ((d+n/h).choose d : K) else 0 := by
  rw [periodicPole,stretchSeries_coeff h n hh,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk]

end BaileyKeating.Ehrhart
