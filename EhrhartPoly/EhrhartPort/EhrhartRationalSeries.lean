import EhrhartPoly.EhrhartPort.EhrhartPeriodicPole

/-! # All-rank quasipolynomial coefficients of bounded-height rational series

This is the coefficient calculation for a rational simplex once its
fundamental-parallelepiped numerator has been constructed. It does not
assume or assert a generating function for the source region.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]

def rationalEhrhartSeries (h d : ℕ) (p : K[X]) : PowerSeries K :=
  (p : PowerSeries K)*periodicPole h d

def rationalEhrhartConstituent (h d : ℕ) (p : K[X]) (a : ℕ) : K[X] :=
  ∑ j ∈ p.support, C (p.coeff j)*periodicPoleConstituent h d j a

omit [CharZero K] in
theorem rationalEhrhartSeries_expansion (h d : ℕ) (p : K[X]) :
    rationalEhrhartSeries h d p =
      ∑ j ∈ p.support, PowerSeries.C (p.coeff j)*
        ((PowerSeries.X : PowerSeries K)^j*periodicPole h d) := by
  have hp := congrArg (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K)
    (Polynomial.sum_C_mul_X_pow_eq p)
  simp only [Polynomial.sum,map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] at hp
  rw [rationalEhrhartSeries,← hp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

/-- The strict numerator-height bound gives one constituent at every rank
in its residue class, including rank zero. -/
theorem rationalEhrhartSeries_quasipolynomial (h d : ℕ) (p : K[X]) (hh : 0 < h)
    (hp : p.natDegree < h*(d+1)) (n : ℕ) :
    PowerSeries.coeff n (rationalEhrhartSeries h d p) =
      (rationalEhrhartConstituent h d p (n%h)).eval (n : K) := by
  classical
  rw [rationalEhrhartSeries_expansion]
  simp only [map_sum,PowerSeries.coeff_C_mul,rationalEhrhartConstituent,
    eval_finsetSum,eval_mul,eval_C]
  apply Finset.sum_congr rfl
  intro j hj
  rw [shifted_periodic_pole_quasipolynomial h d j hh
    ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt hp)]

theorem rationalEhrhartSeries_constituents (h d : ℕ) (p : K[X]) (hh : 0 < h)
    (hp : p.natDegree < h*(d+1)) :
    ∃ E : Fin h → K[X], ∀ n : ℕ,
      PowerSeries.coeff n (rationalEhrhartSeries h d p) =
        (E ⟨n%h,Nat.mod_lt n hh⟩).eval (n : K) :=
  ⟨fun a => rationalEhrhartConstituent h d p a,fun n =>
    rationalEhrhartSeries_quasipolynomial h d p hh hp n⟩

omit [CharZero K] in
theorem rationalEhrhartSeries_mul_denominator (h d : ℕ) (p : K[X]) (hh : 0 < h) :
    rationalEhrhartSeries h d p * (1-(PowerSeries.X : PowerSeries K)^h)^(d+1) = p := by
  rw [rationalEhrhartSeries,mul_assoc,periodicPole,stretchSeries_mul_denominator h (d+1) hh,mul_one]

end BaileyKeating.Ehrhart
