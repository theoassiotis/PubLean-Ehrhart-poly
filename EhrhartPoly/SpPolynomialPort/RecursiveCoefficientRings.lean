import EhrhartPoly.SpPolynomialPort.RecursivePhaseCoordinates

/-! # The remaining phase coefficient ring inside the larger one

Shifting each phase index by one preserves every permitted denominator.
The rational tail inclusion therefore restricts to an inclusion of the
concrete localized coefficient rings, compatible with constant Laurent series.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

theorem phaseTailPolynomial_X (k : ℕ) (i : Fin k) :
    phaseTailPolynomial k (MvPolynomial.X i) = MvPolynomial.X i.succ := by
  change MvPolynomial.rename Fin.succ (MvPolynomial.X i) = _
  exact MvPolynomial.rename_X Fin.succ i

theorem phaseTail_denominators {k : ℕ} {p : PhasePolynomial k}
    (hp : p ∈ phaseDenominators k) :
    phaseTailPolynomial k p ∈ phaseDenominators (k+1) := by
  rcases hp with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,hij,rfl⟩
  · rw [phaseTailPolynomial_X]
    exact Or.inl ⟨i.succ,rfl⟩
  · rw [map_sub, map_one, phaseTailPolynomial_X]
    exact Or.inr (Or.inl ⟨i.succ,rfl⟩)
  · rw [map_add, map_one, phaseTailPolynomial_X]
    exact Or.inr (Or.inr (Or.inl ⟨i.succ,rfl⟩))
  · rw [map_sub, map_one, map_mul, phaseTailPolynomial_X, phaseTailPolynomial_X]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i.succ,j.succ,rfl⟩)))
  · rw [map_sub, phaseTailPolynomial_X, phaseTailPolynomial_X]
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i.succ,j.succ,fun h => hij (Fin.succ_injective k h),rfl⟩)))

def phaseTailFieldAlgHom (k : ℕ) : PhaseField k →ₐ[ℚ] PhaseField (k+1) where
  toRingHom := phaseTailField k
  commutes' c := RingHom.congr_fun
    (RingHom.ext_rat ((phaseTailField k).comp (algebraMap ℚ (PhaseField k)))
      (algebraMap ℚ (PhaseField (k+1)))) c

theorem phaseTailField_coefficient_mem (k : ℕ) (x : PhaseField k)
    (hx : x ∈ phaseCoefficientAlgebra k) :
    phaseTailField k x ∈ phaseCoefficientAlgebra (k+1) := by
  have hsub : phaseCoefficientAlgebra k ≤
      (phaseCoefficientAlgebra (k+1)).comap (phaseTailFieldAlgHom k) := by
    apply Algebra.adjoin_le
    rintro y ⟨p,hp,hy⟩
    change phaseTailField k y ∈ phaseCoefficientAlgebra (k+1)
    rcases hy with h | h
    · rw [h, phaseTailField_algebraMap]
      exact phase_denominator_mem (phaseTail_denominators hp)
    · rw [h, map_inv₀, phaseTailField_algebraMap]
      exact phase_inverse_mem (phaseTail_denominators hp)
  exact hsub hx

def phaseTailCoefficientHom (k : ℕ) : PhaseCoefficientRing k →+* PhaseCoefficientRing (k+1) where
  toFun x := ⟨phaseTailField k x,phaseTailField_coefficient_mem k x x.property⟩
  map_zero' := by apply Subtype.ext; exact map_zero (phaseTailField k)
  map_one' := by apply Subtype.ext; exact map_one (phaseTailField k)
  map_add' x y := by apply Subtype.ext; exact map_add (phaseTailField k) x.val y.val
  map_mul' x y := by apply Subtype.ext; exact map_mul (phaseTailField k) x.val y.val

theorem phaseTailCoefficientHom_injective (k : ℕ) :
    Function.Injective (phaseTailCoefficientHom k) := by
  intro x y h
  apply Subtype.ext
  exact (phaseTailField k).injective (congrArg Subtype.val h)

/-- The concrete lower-dimensional coefficient ring is interpreted as
constant series in the newly adjoined first variable. -/
theorem phaseTailCoefficientHom_compatible (k : ℕ) (x : PhaseCoefficientRing k) :
    orderedPhaseEmbedding (k+1) (phaseTailCoefficientHom k x) =
      HahnSeries.C (orderedPhaseEmbedding k x) :=
  RingHom.congr_fun (phaseTailField_compatible k) x.val

theorem orderedCoeff_phaseTailCoefficientHom (k : ℕ) (x : PhaseCoefficientRing k)
    (n : Fin (k+1) → ℤ) :
    orderedCoeff (k+1) (orderedPhaseEmbedding (k+1) (phaseTailCoefficientHom k x)) n =
      if n 0 = 0 then orderedCoeff k (orderedPhaseEmbedding k x) (fun i => n i.succ)
      else 0 :=
  orderedCoeff_phaseTailField k x.val n

theorem orderedConstantTerm_phaseTailCoefficientHom (k : ℕ) (x : PhaseCoefficientRing k) :
    orderedConstantTerm (k+1) (orderedPhaseEmbedding (k+1) (phaseTailCoefficientHom k x)) =
      orderedConstantTerm k (orderedPhaseEmbedding k x) :=
  orderedConstantTerm_phaseTailField k x.val

end BaileyKeating.Polynomiality
