import EhrhartPoly.SpPolynomialPort.OrderedPartialFractionTransport
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Compatibility of global and recursively split phase coordinates

Splitting off coordinate zero and evaluating the remaining polynomial
coefficients in the phase ring gives the same ordered Laurent series as
the global multivariate embedding. This is proved on ring generators.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

def phasePolynomialCoefficientHom (k : ℕ) : PhasePolynomial k →+* PhaseCoefficientRing k :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (PhaseCoefficientRing k)) (phaseVariable k)

theorem phasePolynomialCoefficientHom_X (k : ℕ) (i : Fin k) :
    phasePolynomialCoefficientHom k (MvPolynomial.X i) = phaseVariable k i := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.X i) = _
  exact MvPolynomial.eval₂_X _ _ i

theorem phasePolynomialCoefficientHom_compatible (k : ℕ) :
    (orderedPhaseEmbedding k).comp (phasePolynomialCoefficientHom k) =
      orderedPolynomialEmbedding k := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun
      (RingHom.ext_rat
        (((orderedPhaseEmbedding k).comp (phasePolynomialCoefficientHom k)).comp MvPolynomial.C)
        ((orderedPolynomialEmbedding k).comp MvPolynomial.C)) c
  · intro i
    simp only [RingHom.comp_apply, phasePolynomialCoefficientHom_X,
      orderedPhaseEmbedding_variable, orderedPolynomialEmbedding_X]

theorem phasePolynomialCoefficientHom_injective (k : ℕ) :
    Function.Injective (phasePolynomialCoefficientHom k) := by
  intro p q h
  apply orderedPolynomialEmbedding_injective k
  have hm := congrArg (orderedPhaseEmbedding k) h
  change ((orderedPhaseEmbedding k).comp (phasePolynomialCoefficientHom k)) p =
    ((orderedPhaseEmbedding k).comp (phasePolynomialCoefficientHom k)) q at hm
  rwa [phasePolynomialCoefficientHom_compatible] at hm

def splitPhasePolynomial (k : ℕ) :
    PhasePolynomial (k+1) →+* Polynomial (PhaseCoefficientRing k) :=
  (Polynomial.mapRingHom (phasePolynomialCoefficientHom k)).comp
    (MvPolynomial.finSuccEquiv ℚ k).toRingHom

theorem splitPhasePolynomial_head (k : ℕ) :
    splitPhasePolynomial k (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

theorem splitPhasePolynomial_tail (k : ℕ) (i : Fin k) :
    splitPhasePolynomial k (MvPolynomial.X i.succ) = Polynomial.C (phaseVariable k i) := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.X i.succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, phasePolynomialCoefficientHom_X]

theorem orderedPolynomialEmbedding_head (k : ℕ) :
    orderedPolynomialEmbedding (k+1) (MvPolynomial.X 0) =
      (HahnSeries.single 1 1 : LaurentSeries (OrderedLaurent k)) := by
  rw [orderedPolynomialEmbedding_X]
  change HahnSeries.single (((Finsupp.single (0 : Fin (k+1)) (1 : ℕ)) 0 : ℤ))
    (orderedMonomial k (fun j => ((Finsupp.single (0 : Fin (k+1)) (1 : ℕ)) j.succ : ℤ)) 1) = _
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
    Nat.cast_one, Nat.cast_zero, orderedMonomial_zero]

theorem orderedPolynomialEmbedding_tail (k : ℕ) (i : Fin k) :
    orderedPolynomialEmbedding (k+1) (MvPolynomial.X i.succ) =
      HahnSeries.C (orderedPolynomialEmbedding k (MvPolynomial.X i)) := by
  rw [orderedPolynomialEmbedding_X, orderedPolynomialEmbedding_X]
  change HahnSeries.single (((Finsupp.single i.succ (1 : ℕ)) 0 : ℤ))
    (orderedMonomial k (fun j => ((Finsupp.single i.succ (1 : ℕ)) j.succ : ℤ)) 1) =
      HahnSeries.single 0 (orderedMonomial k (fun j => ((Finsupp.single i (1 : ℕ)) j : ℤ)) 1)
  have hhead : (Finsupp.single i.succ (1 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i))
  rw [hhead, Nat.cast_zero]
  congr 2
  funext j
  simp only [Finsupp.single_apply, Fin.succ_inj]

/-- The global embedding and first-coordinate splitting agree on every
polynomial, including the empty remaining-variable case. -/
theorem splitPhasePolynomial_compatible (k : ℕ) :
    (orderedOuterPolynomialEmbedding k).comp (splitPhasePolynomial k) =
      (orderedPolynomialEmbedding (k+1) : PhasePolynomial (k+1) →+*
        LaurentSeries (OrderedLaurent k)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun
      (RingHom.ext_rat
        (((orderedOuterPolynomialEmbedding k).comp (splitPhasePolynomial k)).comp MvPolynomial.C)
        ((orderedPolynomialEmbedding (k+1)).comp MvPolynomial.C)) c
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change orderedOuterPolynomialEmbedding k (splitPhasePolynomial k (MvPolynomial.X 0)) = _
      rw [splitPhasePolynomial_head, orderedOuterPolynomialEmbedding_X]
      exact (orderedPolynomialEmbedding_head k).symm
    · change orderedOuterPolynomialEmbedding k (splitPhasePolynomial k (MvPolynomial.X j.succ)) = _
      rw [splitPhasePolynomial_tail, orderedOuterPolynomialEmbedding_C]
      erw [orderedPhaseEmbedding_variable, orderedPolynomialEmbedding_tail,
        orderedPolynomialEmbedding_X]

end BaileyKeating.Polynomiality
