import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! # Finite expansion of bounded partial-fraction remainders

Taylor coefficients at the pole give a finite expansion using only the
original coefficient ring. The bound is a degree bound, so the zero
remainder and multiplicity zero are included without exceptions.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial

theorem bounded_taylor_expansion {R : Type*} [CommRing R]
    (p : R[X]) (rho : R) (r : ℕ) (hp : p.degree < (r : WithBot ℕ)) :
    p = ∑ j : Fin r, C ((taylor rho p).coeff j) * (X-C rho)^(j : ℕ) := by
  have h := Polynomial.sum_fin (fun j c => C c*(X-C rho)^j)
    (fun _ => by simp only [C_0, zero_mul])
    (p := taylor rho p) (n := r) (by rwa [degree_taylor])
  exact (h.trans (sum_taylor_eq p rho)).symm

theorem positive_pole_order (r : ℕ) (j : Fin r) : 0 < r-j.val := by omega

theorem bounded_pole_power_cancel {F : Type*} [Field F] (c d : F)
    (hd : d ≠ 0) (r : ℕ) (j : Fin r) :
    c*d^(j : ℕ)/d^r = c/d^(r-j.val) := by
  apply (div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd)).mpr
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le]

/-- A bounded remainder over a monic pole power becomes a finite sum of
pure pole powers, with all coefficients still in R. -/
theorem bounded_pole_remainder {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    (p : R[X]) (rho : R) (r : ℕ) (hp : p.degree < (r : WithBot ℕ)) :
    algebraMap R[X] F p / algebraMap R[X] F ((X-C rho)^r) =
      ∑ j : Fin r, algebraMap R[X] F (C ((taylor rho p).coeff j)) /
        algebraMap R[X] F ((X-C rho)^(r-j.val)) := by
  have hd : algebraMap R[X] F (X-C rho) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective R[X] F).ne (X_sub_C_ne_zero rho)
  have hexp := congrArg (algebraMap R[X] F) (bounded_taylor_expansion p rho r hp)
  rw [hexp, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow, map_pow, map_pow]
  exact bounded_pole_power_cancel _ _ hd r j

theorem normalized_pole_factor {R : Type*} [CommRing R] (u : Rˣ) :
    (1-C ((u⁻¹ : Rˣ) : R)*X : R[X]) =
      C (-((u⁻¹ : Rˣ) : R)) * (X-C (u : R)) := by
  rw [mul_sub, ← C_mul]
  simp only [neg_mul, Units.inv_mul, C_neg, C_1]
  ring

/-- Normalizing a monic pole introduces only a power of its inverse unit,
so the new numerator coefficient remains in the original ring. -/
theorem pure_pole_normalize {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    (u : Rˣ) (c : R) (m : ℕ) :
    algebraMap R[X] F (C c) / algebraMap R[X] F ((X-C (u : R))^m) =
      algebraMap R[X] F (C (c*(-((u⁻¹ : Rˣ) : R))^m)) /
        algebraMap R[X] F ((1-C ((u⁻¹ : Rˣ) : R)*X)^m) := by
  have hu : algebraMap R[X] F (C (-((u⁻¹ : Rˣ) : R))) ≠ 0 :=
    (((u⁻¹).isUnit.neg.map (C : R →+* R[X])).map (algebraMap R[X] F)).ne_zero
  rw [normalized_pole_factor]
  simp only [map_pow, map_mul, mul_pow]
  let v : F := algebraMap R[X] F (C (-((u⁻¹ : Rˣ) : R)))
  rw [mul_comm (v^m)]
  exact (mul_div_mul_right _ _ (pow_ne_zero m hu)).symm

theorem bounded_normalized_pole_remainder {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    (p : R[X]) (u : Rˣ) (r : ℕ) (hp : p.degree < (r : WithBot ℕ)) :
    algebraMap R[X] F p / algebraMap R[X] F ((X-C (u : R))^r) =
      ∑ j : Fin r,
        algebraMap R[X] F
          (C ((taylor (u : R) p).coeff j * (-((u⁻¹ : Rˣ) : R))^(r-j.val))) /
        algebraMap R[X] F ((1-C ((u⁻¹ : Rˣ) : R)*X)^(r-j.val)) := by
  rw [bounded_pole_remainder p (u : R) r hp]
  apply Finset.sum_congr rfl
  intro j _
  exact pure_pole_normalize u _ _

end BaileyKeating.Polynomiality
