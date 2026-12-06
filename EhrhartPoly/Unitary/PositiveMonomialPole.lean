import EhrhartPoly.SpPolynomialPort.EvenRayCoefficientReduction

set_option autoImplicit false
noncomputable section

/-! A local positive monomial-pole recursion step, independent of slope parity.
The updated lower-dimensional coefficient tail is an explicit input. This is
not a closure theorem for a unitary coefficient algebra and does not assert
a Type-A rectangle expansion or the actual unitary constant-term tail. -/

namespace EhrhartPoly.Unitary
open Polynomial Filter BaileyKeating.Polynomiality

/-- A monomial-root pole has no sign oscillation. A positive outer slope
therefore preserves a supplied polynomial tail on the updated lower ray. -/
theorem positiveMonomialPole_eventually_polynomial (k : ℕ) (B : PhaseCoefficientRing k)
    (v : Fin k → ℤ) (r : ℕ) (A c : ℤ) (hA : 0<A) (a b : Fin k → ℤ)
    (lowerCoefficientPolynomialTail : ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
      phaseRayCoefficient k B (fun i=>a i-A*v i) (fun i=>b i-c*v i) N = p.eval (N:ℚ)) :
    ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
      outerRayCoefficient k
        (HahnSeries.C (orderedPhaseEmbedding k B)*laurentPole (orderedMonomial k v 1) (r+1))
        A c a b N = p.eval (N:ℚ) := by
  have hproduct := polynomial_tail_mul (binomial_affine_polynomial_tail A c hA r)
    lowerCoefficientPolynomialTail
  apply polynomial_tail_congr ?_ hproduct
  apply (affine_eventually_large A c hA 0).mono
  intro N hN
  simpa only [map_one,one_mul,one_pow] using
    outerRayPole_encoded k B 1 v r A c a b N hN

end EhrhartPoly.Unitary
