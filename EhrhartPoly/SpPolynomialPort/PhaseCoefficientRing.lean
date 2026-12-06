import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum.Basic

/-! # The actual localized ring of phase coefficients

We realize the localization as a subalgebra of the rational function field
on independent variables. Its specified generators and inverses give units
inside this subalgebra, rather than merely in the ambient field.
-/

noncomputable section
namespace BaileyKeating.Polynomiality

abbrev PhasePolynomial (k : ℕ) := MvPolynomial (Fin k) ℚ
abbrev PhaseField (k : ℕ) := FractionRing (PhasePolynomial k)

def phaseDenominators (k : ℕ) : Set (PhasePolynomial k) :=
  {p | (∃ i, p = MvPolynomial.X i) ∨
    (∃ i, p = 1-MvPolynomial.X i) ∨
    (∃ i, p = 1+MvPolynomial.X i) ∨
    (∃ i j, p = 1-MvPolynomial.X i*MvPolynomial.X j) ∨
    (∃ i j, i ≠ j ∧ p = MvPolynomial.X i-MvPolynomial.X j)}

theorem phaseDenominators_ne_zero {k : ℕ} {p : PhasePolynomial k}
    (hp : p ∈ phaseDenominators k) : p ≠ 0 := by
  rcases hp with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,hij,rfl⟩
  · exact MvPolynomial.X_ne_zero i
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) h
    norm_num at this
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) h
    norm_num at this
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) h
    norm_num at this
  · exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)

def phaseCoefficientAlgebra (k : ℕ) : Subalgebra ℚ (PhaseField k) :=
  Algebra.adjoin ℚ {x | ∃ p ∈ phaseDenominators k,
    x = algebraMap (PhasePolynomial k) (PhaseField k) p ∨
    x = (algebraMap (PhasePolynomial k) (PhaseField k) p)⁻¹}

abbrev PhaseCoefficientRing (k : ℕ) := phaseCoefficientAlgebra k

private instance phaseCoefficientRingMonoid (k : ℕ) : Monoid (PhaseCoefficientRing k) :=
  inferInstance

theorem phase_denominator_mem {k : ℕ} {p : PhasePolynomial k}
    (hp : p ∈ phaseDenominators k) :
    algebraMap (PhasePolynomial k) (PhaseField k) p ∈ phaseCoefficientAlgebra k :=
  Algebra.subset_adjoin ⟨p,hp,Or.inl rfl⟩

theorem phase_inverse_mem {k : ℕ} {p : PhasePolynomial k}
    (hp : p ∈ phaseDenominators k) :
    (algebraMap (PhasePolynomial k) (PhaseField k) p)⁻¹ ∈ phaseCoefficientAlgebra k :=
  Algebra.subset_adjoin ⟨p,hp,Or.inr rfl⟩

def phaseDenominatorUnit {k : ℕ} (p : PhasePolynomial k)
    (hp : p ∈ phaseDenominators k) : (PhaseCoefficientRing k)ˣ where
  val := ⟨_,phase_denominator_mem hp⟩
  inv := ⟨_,phase_inverse_mem hp⟩
  val_inv := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (by
      simpa only [map_zero] using
        (IsFractionRing.injective (PhasePolynomial k) (PhaseField k)).ne
          (phaseDenominators_ne_zero hp))
  inv_val := by
    apply Subtype.ext
    exact inv_mul_cancel₀ (by
      simpa only [map_zero] using
        (IsFractionRing.injective (PhasePolynomial k) (PhaseField k)).ne
          (phaseDenominators_ne_zero hp))

def phaseVariable (k : ℕ) (i : Fin k) : PhaseCoefficientRing k :=
  ⟨algebraMap (PhasePolynomial k) (PhaseField k) (MvPolynomial.X i),
    phase_denominator_mem (Or.inl ⟨i,rfl⟩)⟩

def phaseVariableUnit (k : ℕ) (i : Fin k) : (PhaseCoefficientRing k)ˣ :=
  phaseDenominatorUnit (MvPolynomial.X i) (Or.inl ⟨i,rfl⟩)

@[simp] theorem phaseVariableUnit_val (k : ℕ) (i : Fin k) :
    (phaseVariableUnit k i : PhaseCoefficientRing k) = phaseVariable k i := rfl

theorem phase_denominator_isUnit {k : ℕ} (p : PhasePolynomial k)
    (hp : p ∈ phaseDenominators k) :
    IsUnit (⟨algebraMap (PhasePolynomial k) (PhaseField k) p,
      phase_denominator_mem hp⟩ : PhaseCoefficientRing k) :=
  (phaseDenominatorUnit p hp).isUnit

theorem phase_one_sub_isUnit (k : ℕ) (i : Fin k) :
    IsUnit (1-phaseVariable k i) := by
  have h := phase_denominator_isUnit (1-MvPolynomial.X i) (Or.inr (Or.inl ⟨i,rfl⟩))
  convert h using 1
  apply Subtype.ext
  simp only [phaseVariable, map_sub, map_one, Subalgebra.coe_sub, Subalgebra.coe_one]

theorem phase_one_add_isUnit (k : ℕ) (i : Fin k) :
    IsUnit (1+phaseVariable k i) := by
  have h := phase_denominator_isUnit (1+MvPolynomial.X i)
    (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))
  convert h using 1
  apply Subtype.ext
  simp only [phaseVariable, map_add, map_one, Subalgebra.coe_add, Subalgebra.coe_one]

theorem phase_one_sub_mul_isUnit (k : ℕ) (i j : Fin k) :
    IsUnit (1-phaseVariable k i*phaseVariable k j) := by
  have h := phase_denominator_isUnit (1-MvPolynomial.X i*MvPolynomial.X j)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))))
  convert h using 1
  apply Subtype.ext
  simp only [phaseVariable, map_sub, map_mul, map_one,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]

theorem phase_sub_isUnit (k : ℕ) (i j : Fin k) (hij : i ≠ j) :
    IsUnit (phaseVariable k i-phaseVariable k j) := by
  have h := phase_denominator_isUnit (MvPolynomial.X i-MvPolynomial.X j)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,hij,rfl⟩))))
  convert h using 1
  apply Subtype.ext
  simp only [phaseVariable, map_sub, Subalgebra.coe_sub]

end BaileyKeating.Polynomiality
