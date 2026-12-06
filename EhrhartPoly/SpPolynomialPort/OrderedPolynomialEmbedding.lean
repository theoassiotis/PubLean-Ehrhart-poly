import EhrhartPoly.SpPolynomialPort.OrderedLaurentCoefficients
import EhrhartPoly.SpPolynomialPort.PhaseCoefficientRing
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Faithful polynomial evaluation in the ordered Laurent-series field

The coefficient of each nonnegative exponent vector recovers the original
multivariate polynomial coefficient. Injectivity is proved rather than
assumed as a genericity condition on the series variables.
-/

noncomputable section
namespace BaileyKeating.Polynomiality

def orderedScalar : (k : ℕ) → ℚ →+* OrderedLaurent k
  | 0 => RingHom.id ℚ
  | k+1 => HahnSeries.C.comp (orderedScalar k)

theorem orderedScalar_eq_monomial (k : ℕ) (c : ℚ) :
    orderedScalar k c = orderedMonomial k (fun _ => 0) c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change HahnSeries.single 0 (orderedScalar k c) = _
    rw [ih]
    rfl

def orderedExponentHom (k : ℕ) :
    Multiplicative (Fin k →₀ ℕ) →* OrderedLaurent k where
  toFun e := orderedMonomial k (fun i => (e.toAdd i : ℤ)) 1
  map_one' := by
    change orderedMonomial k (fun _ => (0 : ℤ)) 1 = 1
    exact orderedMonomial_zero k
  map_mul' e f := by
    change orderedMonomial k (fun i => ((e.toAdd+f.toAdd) i : ℤ)) 1 =
      orderedMonomial k (fun i => (e.toAdd i : ℤ)) 1 *
        orderedMonomial k (fun i => (f.toAdd i : ℤ)) 1
    rw [orderedMonomial_mul, one_mul]
    congr 1

def orderedPolynomialEmbedding (k : ℕ) : PhasePolynomial k →+* OrderedLaurent k :=
  AddMonoidAlgebra.liftNCRingHom (orderedScalar k) (orderedExponentHom k)
    (fun _ _ => Commute.all _ _)

theorem orderedPolynomialEmbedding_monomial (k : ℕ) (d : Fin k →₀ ℕ) (c : ℚ) :
    orderedPolynomialEmbedding k (MvPolynomial.monomial d c) =
      orderedMonomial k (fun i => (d i : ℤ)) c := by
  change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single d c) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single, orderedScalar_eq_monomial]
  change orderedMonomial k (fun _ => 0) c *
    orderedMonomial k (fun i => (d i : ℤ)) 1 = _
  rw [orderedMonomial_mul, mul_one]
  simp only [zero_add]

/-- Each polynomial coefficient is recovered by the corresponding ordered
Laurent coefficient, in every dimension including zero. -/
theorem orderedPolynomialEmbedding_coeff (k : ℕ) (p : PhasePolynomial k)
    (d : Fin k →₀ ℕ) :
    orderedCoeff k (orderedPolynomialEmbedding k p) (fun i => (d i : ℤ)) =
      p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [orderedPolynomialEmbedding_monomial, orderedCoeff_monomial,
      MvPolynomial.coeff_monomial]
    have heq : (fun i => (d i : ℤ)) = (fun i => (e i : ℤ)) ↔ e = d := by
      constructor
      · intro h
        apply Finsupp.ext
        intro i
        exact (Nat.cast_injective (congrFun h i)).symm
      · rintro rfl
        rfl
    simp only [heq]
  | add p q hp hq =>
    rw [map_add, orderedCoeff_add, MvPolynomial.coeff_add, hp, hq]

theorem orderedPolynomialEmbedding_injective (k : ℕ) :
    Function.Injective (orderedPolynomialEmbedding k) := by
  intro p q hpq
  apply MvPolynomial.ext
  intro d
  have h := congrArg (fun f => orderedCoeff k f (fun i => (d i : ℤ))) hpq
  simpa only [orderedPolynomialEmbedding_coeff] using h

theorem orderedPolynomialEmbedding_X (k : ℕ) (i : Fin k) :
    orderedPolynomialEmbedding k (MvPolynomial.X i) =
      orderedMonomial k (fun j => ((Finsupp.single i (1 : ℕ)) j : ℤ)) 1 :=
  orderedPolynomialEmbedding_monomial k (Finsupp.single i 1) 1

end BaileyKeating.Polynomiality
