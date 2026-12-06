import EhrhartPoly.SpPolynomialPort.RecursivePolynomialCoordinates
import EhrhartPoly.SpPolynomialPort.OrderedPoleElimination

/-! # Rational compatibility of recursive phase coordinates

The first-coordinate polynomial splitting extends injectively to fraction
fields. Its ordered-series interpretation agrees with the global embedding.
Renaming the remaining variables is likewise interpreted by constant-series
inclusion. These are commuting identities, not assumed coordinate bridges.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

theorem splitPhasePolynomial_injective (k : ℕ) :
    Function.Injective (splitPhasePolynomial k) := by
  intro p q h
  apply orderedPolynomialEmbedding_injective (k+1)
  have hm := congrArg (orderedOuterPolynomialEmbedding k) h
  change ((orderedOuterPolynomialEmbedding k).comp (splitPhasePolynomial k)) p =
    ((orderedOuterPolynomialEmbedding k).comp (splitPhasePolynomial k)) q at hm
  rwa [splitPhasePolynomial_compatible] at hm

def splitPhasePolynomialToFraction (k : ℕ) : PhasePolynomial (k+1) →+*
    FractionRing (Polynomial (PhaseCoefficientRing k)) :=
  (algebraMap _ _).comp (splitPhasePolynomial k)

theorem splitPhasePolynomialToFraction_injective (k : ℕ) :
    Function.Injective (splitPhasePolynomialToFraction k) :=
  (IsFractionRing.injective (Polynomial (PhaseCoefficientRing k))
    (FractionRing (Polynomial (PhaseCoefficientRing k)))).comp
      (splitPhasePolynomial_injective k)

def splitPhaseField (k : ℕ) : PhaseField (k+1) →+*
    FractionRing (Polynomial (PhaseCoefficientRing k)) :=
  IsFractionRing.lift (K := PhaseField (k+1)) (splitPhasePolynomialToFraction_injective k)

theorem splitPhaseField_injective (k : ℕ) : Function.Injective (splitPhaseField k) :=
  (splitPhaseField k).injective

theorem splitPhaseField_algebraMap (k : ℕ) (p : PhasePolynomial (k+1)) :
    splitPhaseField k (algebraMap _ (PhaseField (k+1)) p) =
      algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
        (splitPhasePolynomial k p) :=
  IsFractionRing.lift_algebraMap (splitPhasePolynomialToFraction_injective k) p

/-- Splitting and then evaluating a rational function is exactly the global
ordered-series evaluation, with no denominator restriction. -/
theorem splitPhaseField_compatible (k : ℕ) :
    (orderedOuterFractionEmbedding k).comp (splitPhaseField k) =
      (orderedPhaseFieldEmbedding (k+1) : PhaseField (k+1) →+*
        LaurentSeries (OrderedLaurent k)) := by
  apply IsFractionRing.ringHom_ext (A := PhasePolynomial (k+1))
  intro p
  change orderedOuterFractionEmbedding k (splitPhaseField k (algebraMap _ _ p)) = _
  rw [splitPhaseField_algebraMap, orderedOuterFractionEmbedding_algebraMap]
  change orderedOuterPolynomialEmbedding k (splitPhasePolynomial k p) =
    orderedPhaseFieldEmbedding (k+1) (algebraMap _ _ p)
  rw [orderedPhaseFieldEmbedding_algebraMap]
  exact RingHom.congr_fun (splitPhasePolynomial_compatible k) p

/-- Constant-term extraction of a globally embedded rational function
reduces to first taking its outer coefficient, then the remaining constant term. -/
theorem orderedConstantTerm_splitPhaseField (k : ℕ) (f : PhaseField (k+1)) :
    orderedConstantTerm (k+1) (orderedPhaseFieldEmbedding (k+1) f) =
      orderedConstantTerm k ((orderedOuterFractionEmbedding k (splitPhaseField k f)).coeff 0) := by
  have h := RingHom.congr_fun (splitPhaseField_compatible k) f
  change orderedOuterFractionEmbedding k (splitPhaseField k f) =
    orderedPhaseFieldEmbedding (k+1) f at h
  rw [← h]
  rfl

def phaseTailPolynomial (k : ℕ) : PhasePolynomial k →+* PhasePolynomial (k+1) :=
  (MvPolynomial.rename (Fin.succ : Fin k → Fin (k+1))).toRingHom

theorem phaseTailPolynomial_injective (k : ℕ) : Function.Injective (phaseTailPolynomial k) :=
  MvPolynomial.rename_injective Fin.succ (Fin.succ_injective k)

theorem phaseTailPolynomial_compatible (k : ℕ) :
    (orderedPolynomialEmbedding (k+1)).comp (phaseTailPolynomial k) =
      (HahnSeries.C : OrderedLaurent k →+* LaurentSeries (OrderedLaurent k)).comp
        (orderedPolynomialEmbedding k) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun
      (RingHom.ext_rat
        (((orderedPolynomialEmbedding (k+1)).comp (phaseTailPolynomial k)).comp MvPolynomial.C)
        (((HahnSeries.C : OrderedLaurent k →+* LaurentSeries (OrderedLaurent k)).comp
          (orderedPolynomialEmbedding k)).comp MvPolynomial.C)) c
  · intro i
    change orderedPolynomialEmbedding (k+1)
      (MvPolynomial.rename Fin.succ (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
    exact orderedPolynomialEmbedding_tail k i

def phaseTailPolynomialToField (k : ℕ) : PhasePolynomial k →+* PhaseField (k+1) :=
  (algebraMap _ _).comp (phaseTailPolynomial k)

theorem phaseTailPolynomialToField_injective (k : ℕ) :
    Function.Injective (phaseTailPolynomialToField k) :=
  (IsFractionRing.injective (PhasePolynomial (k+1)) (PhaseField (k+1))).comp
    (phaseTailPolynomial_injective k)

def phaseTailField (k : ℕ) : PhaseField k →+* PhaseField (k+1) :=
  IsFractionRing.lift (K := PhaseField k) (phaseTailPolynomialToField_injective k)

theorem phaseTailField_algebraMap (k : ℕ) (p : PhasePolynomial k) :
    phaseTailField k (algebraMap _ (PhaseField k) p) =
      algebraMap _ (PhaseField (k+1)) (phaseTailPolynomial k p) :=
  IsFractionRing.lift_algebraMap (phaseTailPolynomialToField_injective k) p

theorem phaseTailField_compatible (k : ℕ) :
    (orderedPhaseFieldEmbedding (k+1)).comp (phaseTailField k) =
      (HahnSeries.C : OrderedLaurent k →+* LaurentSeries (OrderedLaurent k)).comp
        (orderedPhaseFieldEmbedding k) := by
  apply IsFractionRing.ringHom_ext (A := PhasePolynomial k)
  intro p
  change orderedPhaseFieldEmbedding (k+1) (phaseTailField k (algebraMap _ _ p)) =
    HahnSeries.C (orderedPhaseFieldEmbedding k (algebraMap _ _ p))
  rw [phaseTailField_algebraMap, orderedPhaseFieldEmbedding_algebraMap,
    orderedPhaseFieldEmbedding_algebraMap]
  exact RingHom.congr_fun (phaseTailPolynomial_compatible k) p

/-- A remaining-variable rational function has exactly its old coefficient
at first-coordinate index zero, and zero coefficients at every other index. -/
theorem orderedCoeff_phaseTailField (k : ℕ) (f : PhaseField k)
    (n : Fin (k+1) → ℤ) :
    orderedCoeff (k+1) (orderedPhaseFieldEmbedding (k+1) (phaseTailField k f)) n =
      if n 0 = 0 then orderedCoeff k (orderedPhaseFieldEmbedding k f) (fun i => n i.succ)
      else 0 := by
  have h := RingHom.congr_fun (phaseTailField_compatible k) f
  change orderedPhaseFieldEmbedding (k+1) (phaseTailField k f) =
    HahnSeries.C (orderedPhaseFieldEmbedding k f) at h
  rw [h]
  change orderedCoeff k ((HahnSeries.single 0 (orderedPhaseFieldEmbedding k f)).coeff (n 0)) _ = _
  rw [HahnSeries.coeff_single]
  split_ifs
  · rfl
  · exact orderedCoeff_zero k _

theorem orderedConstantTerm_phaseTailField (k : ℕ) (f : PhaseField k) :
    orderedConstantTerm (k+1) (orderedPhaseFieldEmbedding (k+1) (phaseTailField k f)) =
      orderedConstantTerm k (orderedPhaseFieldEmbedding k f) := by
  simp only [orderedConstantTerm, orderedCoeff_phaseTailField, if_true]

end BaileyKeating.Polynomiality
