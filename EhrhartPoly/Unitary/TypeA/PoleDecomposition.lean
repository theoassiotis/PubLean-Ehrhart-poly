import EhrhartPoly.Unitary.TypeA.NormalForm
import EhrhartPoly.Unitary.PositiveMonomialPole

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace EhrhartPoly.Unitary.TypeA
open Polynomial Finset BaileyKeating.Polynomiality

def variableUnit (k : ℕ) (i : Fin k) : (CoefficientRing k)ˣ :=
  denominatorUnit (MvPolynomial.X i) (Or.inl ⟨i,rfl⟩)

def inverseVariable (k : ℕ) (i : Fin k) : CoefficientRing k :=
  ((variableUnit k i)⁻¹ : (CoefficientRing k)ˣ)

theorem inclusion_variableUnit (k : ℕ) (i : Fin k) :
    Units.map (inclusion k).toMonoidHom (variableUnit k i)=phaseVariableUnit k i := by
  apply Units.ext
  rfl

theorem inclusion_inverseVariable (k : ℕ) (i : Fin k) :
    inclusion k (inverseVariable k i)=((phaseVariableUnit k i)⁻¹ : (PhaseCoefficientRing k)ˣ) := by
  change (((Units.map (inclusion k).toMonoidHom ((variableUnit k i)⁻¹)) : (PhaseCoefficientRing k)ˣ) :
    PhaseCoefficientRing k) = _
  rw [map_inv,inclusion_variableUnit]

theorem orderedEmbedding_inverseVariable (k : ℕ) (i : Fin k) :
    orderedEmbedding k (inverseVariable k i) =
      orderedMonomial k (fun j=> -((Finsupp.single i (1:ℕ)) j:ℤ)) 1 := by
  change orderedPhaseEmbedding k (inclusion k (inverseVariable k i)) = _
  rw [inclusion_inverseVariable,orderedPhaseEmbedding_inverseVariable,orderedMonomial_inv]

def pureCoefficient (k : ℕ) (i : Fin k) (p : Polynomial (CoefficientRing k)) (r : ℕ) (j : Fin r) :
    CoefficientRing k :=
  (taylor (phaseVar k i) p).coeff j * (-inverseVariable k i)^(r-j.val)

theorem pure_remainder (k : ℕ) (i : Fin k) (p : Polynomial (CoefficientRing k)) (r : ℕ)
    (hp : p.degree < (r:WithBot ℕ)) :
    algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) p /
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) ((X-C (phaseVar k i))^r) =
      ∑ j : Fin r, algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (C (pureCoefficient k i p r j)) /
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k)))
          ((1-C (inverseVariable k i)*X)^(r-j.val)) :=
  bounded_normalized_pole_remainder p (variableUnit k i) r hp

theorem pure_partialFractions (k : ℕ) (s : Finset (Fin k)) (r : Fin k → ℕ)
    (f : Polynomial (CoefficientRing k)) :
    ∃ (q : Polynomial (CoefficientRing k)) (B : (i : Fin k) → Fin (r i) → CoefficientRing k),
      algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) f /
          (∏ i ∈ s, algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) ((X-C (phaseVar k i))^(r i))) =
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) q +
          ∑ i ∈ s, ∑ j : Fin (r i),
            algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (C (B i j)) /
              algebraMap _ (FractionRing (Polynomial (CoefficientRing k)))
                ((1-C (inverseVariable k i)*X)^(r i-j.val)) := by
  obtain ⟨q,rem,hdeg,heq⟩ := partialFractions k s r f
  refine ⟨q,fun i j=>pureCoefficient k i (rem i) (r i) j,?_⟩
  rw [heq]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact pure_remainder k i (rem i) (r i)
    (by simpa only [degree_pow,degree_X_sub_C,nsmul_one] using hdeg i hi)

theorem outerFractionEmbedding_pole_inverse (k : ℕ) (lambda : CoefficientRing k) (r : ℕ) :
    outerFractionEmbedding k
      ((algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) ((1-C lambda*X)^r))⁻¹) =
      laurentPole (orderedEmbedding k lambda) r := by
  rw [map_inv₀,outerFractionEmbedding_algebraMap,map_pow,map_sub,map_one,map_mul,
    outerPolynomialEmbedding_C,outerPolynomialEmbedding_X,HahnSeries.C_apply,
    HahnSeries.single_mul_single,zero_add,mul_one]
  exact inv_eq_of_mul_eq_one_left (laurentPole_mul_denominator _ r)

theorem ordered_normalized_pole_term (k : ℕ) (B lambda : CoefficientRing k) (m : ℕ) :
    outerFractionEmbedding k
      (algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (C B) /
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) ((1-C lambda*X)^m)) =
      (HahnSeries.C (orderedEmbedding k B) : LaurentSeries (OrderedLaurent k))*laurentPole (orderedEmbedding k lambda) m := by
  rw [div_eq_mul_inv,map_mul,outerFractionEmbedding_algebraMap,
    outerPolynomialEmbedding_C,outerFractionEmbedding_pole_inverse]

theorem ordered_pure_partialFractions (k : ℕ) (s : Finset (Fin k)) (r : Fin k → ℕ)
    (f : Polynomial (CoefficientRing k)) :
    ∃ (q : Polynomial (CoefficientRing k)) (B : (i : Fin k) → Fin (r i) → CoefficientRing k),
      outerPolynomialEmbedding k f /
          (∏ i ∈ s, outerPolynomialEmbedding k ((X-C (phaseVar k i))^(r i))) =
        outerPolynomialEmbedding k q +
          ∑ i ∈ s, ∑ j : Fin (r i),
            (HahnSeries.C (orderedEmbedding k (B i j)) : LaurentSeries (OrderedLaurent k))*laurentPole (orderedEmbedding k (inverseVariable k i)) (r i-j.val) := by
  obtain ⟨q,B,heq⟩ := pure_partialFractions k s r f
  refine ⟨q,B,?_⟩
  have h := map_nestedPole_identity (outerFractionEmbedding k) s r _ _ _ _ heq
  simp only [ordered_normalized_pole_term] at h
  simpa only [map_div₀,map_prod,outerFractionEmbedding_algebraMap] using h

/-- Every fixed restricted coefficient has a finite pure-pole decomposition.
All lower coefficients remain restricted and every root is a positive monomial. -/
theorem pole_decomposition (k : ℕ) (x : CoefficientRing (k+1)) :
    ∃ (n : ℕ) (q : Polynomial (CoefficientRing k)) (B : Fin k → Fin n → CoefficientRing k),
      (orderedEmbedding (k+1) x : LaurentSeries (OrderedLaurent k)) =
        (HahnSeries.single (-(n:ℤ)) 1 : LaurentSeries (OrderedLaurent k)) *
          (outerPolynomialEmbedding k q +
            ∑ i : Fin k, ∑ j : Fin n,
              (HahnSeries.C (orderedEmbedding k (B i j)) : LaurentSeries (OrderedLaurent k))*
                laurentPole (orderedEmbedding k (inverseVariable k i)) (n-j.val)) := by
  classical
  obtain ⟨n,p,h⟩ := ordered_normal_form k x
  obtain ⟨q,B,hpure⟩ := ordered_pure_partialFractions k Finset.univ (fun _=>n) p
  refine ⟨n,q,B,?_⟩
  have hden : (∏ i : Fin k, outerPolynomialEmbedding k ((X-C (phaseVar k i))^n)) =
      ∏ i : Fin k, (outerPolynomialEmbedding k (X-C (phaseVar k i)))^n := by simp only [map_pow]
  rw [hden] at hpure
  rw [h,hpure]

end EhrhartPoly.Unitary.TypeA
