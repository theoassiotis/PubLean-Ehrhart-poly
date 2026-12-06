import EhrhartPoly.SpPolynomialPort.RecursiveRationalNormalForm

/-! Restricted type-A coefficient algebra and recursive common denominators.
Only Laurent variables and pairwise phase differences are inverted. The
canonical split and its normal form retain coefficients in the same restricted
algebra in one fewer variable. This proves no rank-dependent character identity. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
noncomputable section

namespace EhrhartPoly.Unitary.TypeA
open Polynomial BaileyKeating.Polynomiality

/-- Restricted type-A denominators: Laurent variables and pairwise differences. -/
def denominators (k : ℕ) : Set (PhasePolynomial k) :=
  {p | (∃ i, p=MvPolynomial.X i) ∨
    (∃ i j, i≠j ∧ p=MvPolynomial.X i-MvPolynomial.X j)}

theorem denominator_ne_zero {k : ℕ} {p : PhasePolynomial k} (hp : p ∈ denominators k) : p≠0 := by
  rcases hp with ⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩
  · exact MvPolynomial.X_ne_zero i
  · exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)

def coefficientAlgebra (k : ℕ) : Subalgebra ℚ (PhaseField k) :=
  Algebra.adjoin ℚ {x | ∃ p ∈ denominators k,
    x=algebraMap (PhasePolynomial k) (PhaseField k) p ∨
    x=(algebraMap (PhasePolynomial k) (PhaseField k) p)⁻¹}

abbrev CoefficientRing (k : ℕ) := coefficientAlgebra k

theorem denominator_mem {k : ℕ} {p : PhasePolynomial k} (hp : p ∈ denominators k) :
    algebraMap (PhasePolynomial k) (PhaseField k) p ∈ coefficientAlgebra k :=
  Algebra.subset_adjoin ⟨p,hp,Or.inl rfl⟩

theorem inverse_mem {k : ℕ} {p : PhasePolynomial k} (hp : p ∈ denominators k) :
    (algebraMap (PhasePolynomial k) (PhaseField k) p)⁻¹ ∈ coefficientAlgebra k :=
  Algebra.subset_adjoin ⟨p,hp,Or.inr rfl⟩

def denominatorUnit {k : ℕ} (p : PhasePolynomial k) (hp : p ∈ denominators k) : (CoefficientRing k)ˣ where
  val := ⟨_,denominator_mem hp⟩
  inv := ⟨_,inverse_mem hp⟩
  val_inv := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (by
      simpa only [map_zero] using (IsFractionRing.injective (PhasePolynomial k) (PhaseField k)).ne
        (denominator_ne_zero hp))
  inv_val := by
    apply Subtype.ext
    exact inv_mul_cancel₀ (by
      simpa only [map_zero] using (IsFractionRing.injective (PhasePolynomial k) (PhaseField k)).ne
        (denominator_ne_zero hp))

def phaseVar (k : ℕ) (i : Fin k) : CoefficientRing k :=
  ⟨algebraMap (PhasePolynomial k) (PhaseField k) (MvPolynomial.X i),denominator_mem (Or.inl ⟨i,rfl⟩)⟩

theorem variable_isUnit (k : ℕ) (i : Fin k) : IsUnit (phaseVar k i) :=
  (denominatorUnit (MvPolynomial.X i) (Or.inl ⟨i,rfl⟩)).isUnit

theorem variable_sub_isUnit (k : ℕ) (i j : Fin k) (hij : i≠j) :
    IsUnit (phaseVar k i-phaseVar k j) := by
  convert (denominatorUnit (MvPolynomial.X i-MvPolynomial.X j) (Or.inr ⟨i,j,hij,rfl⟩)).isUnit using 1
  apply Subtype.ext
  exact (map_sub (algebraMap (PhasePolynomial k) (PhaseField k)) _ _).symm

def splitPolynomial (k : ℕ) : PhasePolynomial (k+1) →+* Polynomial (CoefficientRing k) :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℚ (CoefficientRing k)))
    (Fin.cases X (fun j=>C (phaseVar k j)))

theorem splitPolynomial_head (k : ℕ) : splitPolynomial k (MvPolynomial.X 0)=X := by
  simp [splitPolynomial]

theorem splitPolynomial_tail (k : ℕ) (j : Fin k) :
    splitPolynomial k (MvPolynomial.X j.succ)=C (phaseVar k j) := by
  simp [splitPolynomial]

/-- No constant-sign or inverse-phase roots enter this denominator. -/
def commonDenominator (k : ℕ) : Polynomial (CoefficientRing k) :=
  X * ∏ j : Fin k, (X-C (phaseVar k j))

theorem commonDenominator_ne_zero (k : ℕ) : commonDenominator k ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>X_sub_C_ne_zero (phaseVar k j))

theorem commonDenominator_X_dvd (k : ℕ) : (X : Polynomial (CoefficientRing k)) ∣ commonDenominator k :=
  dvd_mul_right _ _

theorem commonDenominator_pole_dvd (k : ℕ) (j : Fin k) :
    X-C (phaseVar k j) ∣ commonDenominator k :=
  (Finset.dvd_prod_of_mem (fun j : Fin k=>X-C (phaseVar k j)) (Finset.mem_univ j)).trans
    (dvd_mul_left _ X)

/-- Every restricted generator divides one common denominator already to
power one. The Type-C square and its additional roots are unnecessary here. -/
theorem split_denominator_dvd_common {k : ℕ} {p : PhasePolynomial (k+1)}
    (hp : p ∈ denominators (k+1)) : splitPolynomial k p ∣ commonDenominator k := by
  rcases hp with ⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩
  · refine Fin.cases ?_ (fun a=> ?_) i
    · rw [splitPolynomial_head]
      exact commonDenominator_X_dvd k
    · rw [splitPolynomial_tail]
      exact ((variable_isUnit k a).map C).dvd
  · revert hij
    refine Fin.cases ?_ (fun a=> ?_) i
    · refine Fin.cases ?_ (fun b hij=> ?_) j
      · intro hij
        exact False.elim (hij rfl)
      · rw [map_sub,splitPolynomial_head,splitPolynomial_tail]
        exact commonDenominator_pole_dvd k b
    · refine Fin.cases ?_ (fun b hij=> ?_) j
      · intro hij
        rw [map_sub,splitPolynomial_tail,splitPolynomial_head]
        have h := unit_scaled_divisor (-1 : (Polynomial (CoefficientRing k))ˣ)
          (commonDenominator_pole_dvd k a)
        convert h using 1
        simp only [Units.val_neg,Units.val_one]
        ring
      · rw [map_sub,splitPolynomial_tail,splitPolynomial_tail,←C_sub]
        exact ((variable_sub_isUnit k a b (fun he=>hij (congrArg Fin.succ he))).map C).dvd

/-- Generic separated partial fractions specialize directly to the restricted
ring. Every residue coefficient remains in that ring. -/
theorem partialFractions (k : ℕ) (s : Finset (Fin k)) (r : Fin k → ℕ)
    (f : Polynomial (CoefficientRing k)) :
    ∃ (q : Polynomial (CoefficientRing k)) (rem : Fin k → Polynomial (CoefficientRing k)),
      (∀ i ∈ s, (rem i).degree < ((X-C (phaseVar k i))^(r i)).degree) ∧
      algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) f /
        (∏ i ∈ s, algebraMap _ (FractionRing (Polynomial (CoefficientRing k)))
          ((X-C (phaseVar k i))^(r i))) =
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) q +
          ∑ i ∈ s, algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (rem i) /
            algebraMap _ (FractionRing (Polynomial (CoefficientRing k)))
              ((X-C (phaseVar k i))^(r i)) :=
  partialFractions_unit_separated s (phaseVar k) r f (fun i _ j _ hij=>variable_sub_isUnit k i j hij)

theorem denominator_mem_full {k : ℕ} {p : PhasePolynomial k} (hp : p ∈ denominators k) :
    p ∈ phaseDenominators k := by
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem coefficientAlgebra_le_full (k : ℕ) : coefficientAlgebra k ≤ phaseCoefficientAlgebra k := by
  apply Algebra.adjoin_le
  rintro x ⟨p,hp,h | h⟩
  · rw [h]
    exact phase_denominator_mem (denominator_mem_full hp)
  · rw [h]
    exact phase_inverse_mem (denominator_mem_full hp)

def inclusion (k : ℕ) : CoefficientRing k →+* PhaseCoefficientRing k where
  toFun x := ⟨x.val,coefficientAlgebra_le_full k x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem inclusion_variable (k : ℕ) (i : Fin k) : inclusion k (phaseVar k i)=phaseVariable k i := rfl

theorem splitPolynomial_compatible (k : ℕ) :
    (Polynomial.mapRingHom (inclusion k)).comp (splitPolynomial k) = splitPhasePolynomial k := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (RingHom.ext_rat
      (((Polynomial.mapRingHom (inclusion k)).comp (splitPolynomial k)).comp MvPolynomial.C)
      ((splitPhasePolynomial k).comp MvPolynomial.C)) c
  · intro i
    refine Fin.cases ?_ (fun j=> ?_) i
    · change Polynomial.map (inclusion k) (splitPolynomial k (MvPolynomial.X 0)) = _
      rw [splitPolynomial_head,Polynomial.map_X,splitPhasePolynomial_head]
    · change Polynomial.map (inclusion k) (splitPolynomial k (MvPolynomial.X j.succ)) = _
      rw [splitPolynomial_tail,Polynomial.map_C,inclusion_variable,splitPhasePolynomial_tail]

theorem splitPolynomial_injective (k : ℕ) : Function.Injective (splitPolynomial k) := by
  intro p q he
  apply splitPhasePolynomial_injective k
  have h := congrArg (Polynomial.map (inclusion k)) he
  change ((Polynomial.mapRingHom (inclusion k)).comp (splitPolynomial k)) p =
    ((Polynomial.mapRingHom (inclusion k)).comp (splitPolynomial k)) q at h
  rwa [splitPolynomial_compatible] at h

def splitPolynomialToFraction (k : ℕ) : PhasePolynomial (k+1) →+*
    FractionRing (Polynomial (CoefficientRing k)) :=
  (algebraMap _ _).comp (splitPolynomial k)

theorem splitPolynomialToFraction_injective (k : ℕ) : Function.Injective (splitPolynomialToFraction k) :=
  (IsFractionRing.injective (Polynomial (CoefficientRing k))
    (FractionRing (Polynomial (CoefficientRing k)))).comp (splitPolynomial_injective k)

def splitField (k : ℕ) : PhaseField (k+1) →+* FractionRing (Polynomial (CoefficientRing k)) :=
  IsFractionRing.lift (K := PhaseField (k+1)) (splitPolynomialToFraction_injective k)

theorem splitField_algebraMap (k : ℕ) (p : PhasePolynomial (k+1)) :
    splitField k (algebraMap _ (PhaseField (k+1)) p) =
      algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (splitPolynomial k p) :=
  IsFractionRing.lift_algebraMap (splitPolynomialToFraction_injective k) p

/-- Common-denominator closure of the actual restricted algebra,
not a normal-form premise about an arbitrary rational expression. -/
theorem common_normal_form (k : ℕ) (x : PhaseField (k+1)) (hx : x ∈ coefficientAlgebra (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (CoefficientRing k)),
      splitField k x =
        algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) p /
          (algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) (commonDenominator k))^n := by
  let F := FractionRing (Polynomial (CoefficientRing k))
  let sigma : Polynomial (CoefficientRing k) →+* F := algebraMap _ _
  have hd : sigma (commonDenominator k) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective _ F).ne (commonDenominator_ne_zero k)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨p,hp,h | h⟩
    · refine ⟨0,splitPolynomial k p,?_⟩
      rw [h,splitField_algebraMap,pow_zero,div_one]
    · obtain ⟨q,hq⟩ := split_denominator_dvd_common hp
      refine ⟨1,q,?_⟩
      rw [h,map_inv₀,splitField_algebraMap,pow_one]
      have hm : sigma (commonDenominator k)=sigma (splitPolynomial k p)*sigma q := by
        rw [hq,map_mul]
      have ha : sigma (splitPolynomial k p) ≠ 0 := by
        intro he
        rw [he,zero_mul] at hm
        exact hd hm
      apply (eq_div_iff hd).mpr
      rw [hm,←mul_assoc,inv_mul_cancel₀ ha,one_mul]
  | algebraMap c =>
    refine ⟨0,C (algebraMap ℚ (CoefficientRing k) c),?_⟩
    rw [pow_zero,div_one]
    exact RingHom.congr_fun (RingHom.ext_rat
      ((splitField k).comp (algebraMap ℚ (PhaseField (k+1))))
      (sigma.comp (C.comp (algebraMap ℚ (CoefficientRing k))))) c
  | add y z _ _ hy hz =>
    obtain ⟨m,p,hp⟩ := hy
    obtain ⟨n,q,hq⟩ := hz
    refine ⟨m+n,p*(commonDenominator k)^n+q*(commonDenominator k)^m,?_⟩
    rw [map_add,hp,hq,common_power_fraction_add _ _ _ hd]
    simp only [map_add,map_mul,map_pow,sigma,F]
  | mul y z _ _ hy hz =>
    obtain ⟨m,p,hp⟩ := hy
    obtain ⟨n,q,hq⟩ := hz
    refine ⟨m+n,p*q,?_⟩
    rw [map_mul,hp,hq,common_power_fraction_mul,map_mul]

end EhrhartPoly.Unitary.TypeA
