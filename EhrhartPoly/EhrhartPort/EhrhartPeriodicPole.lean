import EhrhartPoly.EhrhartPort.EhrhartBinomialKernel

/-! # Periodic poles with no exceptional small indices

The strict height bound is the one supplied by a half-open fundamental
parallelepiped. Under that bound the residue-class polynomials are valid
at every nonnegative index, not merely eventually.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem shifted_periodic_pole_progression (h d j a n : ℕ) (hh : 0 < h)
    (ha : a < h) (hj : j < h*(d+1)) :
    PowerSeries.coeff (a+h*n) ((PowerSeries.X : PowerSeries K)^j * periodicPole h d) =
      if a=j%h then (preHilbertPoly K d (j/h)).eval (n : K) else 0 := by
  have hqd : j/h ≤ d := by
    have ht : j/h < d+1 := (Nat.div_lt_iff_lt_mul hh).mpr (by simpa only [Nat.mul_comm] using hj)
    omega
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hmatch : a=j%h
  · rw [if_pos hmatch]
    have he : j=a+h*(j/h) := by rw [hmatch]; exact (Nat.mod_add_div j h).symm
    by_cases hle : j ≤ a+h*n
    · rw [if_pos hle,periodicPole_coeff h d _ hh]
      have hdiff : a+h*n-j=h*(n-j/h) := by
        calc
          _ = (a+h*n)-(a+h*(j/h)) := congrArg (fun t => a+h*n-t) he
          _ = h*n-h*(j/h) := Nat.add_sub_add_left _ _ _
          _ = _ := (Nat.mul_sub_left_distrib _ _ _).symm
      have hqn : j/h ≤ n := by
        by_contra hqn
        have hgap : n+1 ≤ j/h := by omega
        nlinarith only [hle,he,hh,hgap]
      rw [if_pos (show h ∣ a+h*n-j from ⟨n-j/h,hdiff⟩),hdiff,Nat.mul_div_right _ hh,
        preHilbertPoly_eq_choose_add_sub K d (by omega)]
      congr 2 <;> omega
    · rw [if_neg hle]
      have hnq : n < j/h := by
        by_contra hnq
        have hm := Nat.mul_le_mul_left h (Nat.le_of_not_gt hnq)
        omega
      rw [preHilbertPoly_eval_zero_of_lt d (j/h) n hqd hnq]
  · rw [if_neg hmatch]
    by_cases hle : j ≤ a+h*n
    · rw [if_pos hle,periodicPole_coeff h d _ hh]
      have hnot : ¬ h ∣ a+h*n-j := by
        intro hd
        have he := congrArg (fun t => t%h) (Nat.add_sub_of_le hle)
        have hnmod : (a+h*n)%h=a := by simp [Nat.add_mod,Nat.mod_eq_of_lt ha]
        simp only [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod,hnmod] at he
        exact hmatch he.symm
      rw [if_neg hnot]
    · rw [if_neg hle]

def periodicPoleConstituent (h d j a : ℕ) : K[X] :=
  if a=j%h then
    (preHilbertPoly K d (j/h)).comp (C ((h : K)⁻¹)*(X-C (a : K)))
  else 0

theorem periodicPoleConstituent_eval (h d j a n : ℕ) (hh : 0 < h) :
    (periodicPoleConstituent (K := K) h d j a).eval ((a+h*n : ℕ) : K) =
      if a=j%h then (preHilbertPoly K d (j/h)).eval (n : K) else 0 := by
  have hhK : (h : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hh)
  have he : (h : K)⁻¹*((a+h*n : ℕ)- (a : K)) = (n : K) := by
    push_cast
    field_simp
    ring
  by_cases hm : a=j%h
  · rw [periodicPoleConstituent,if_pos hm,eval_comp,if_pos hm]
    simp only [eval_mul,eval_C,eval_sub,eval_X,he]
  · rw [periodicPoleConstituent,if_neg hm,eval_zero,if_neg hm]

/-- A shifted periodic pole of bounded height is quasipolynomial at all ranks. -/
theorem shifted_periodic_pole_quasipolynomial (h d j : ℕ) (hh : 0 < h)
    (hj : j < h*(d+1)) :
    ∀ n : ℕ, PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries K)^j*periodicPole h d) =
        (periodicPoleConstituent h d j (n%h)).eval (n : K) := by
  intro n
  have he := shifted_periodic_pole_progression (K := K) h d j (n%h) (n/h) hh
    (Nat.mod_lt n hh) hj
  rw [← periodicPoleConstituent_eval h d j (n%h) (n/h) hh] at he
  simpa only [Nat.mod_add_div] using he

end BaileyKeating.Ehrhart
