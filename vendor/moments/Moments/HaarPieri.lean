import Moments.SecularCharacters

namespace Moments.PolynomialCharacters
open Matrix Finset MeasureTheory TensorPower
noncomputable section
variable {q : ℕ}

 theorem matrixCharacter_continuous {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Continuous (matrixCharacter (q := q) l) := by
  change Continuous (fun A : Matrix (Fin q) (Fin q) ℂ => matrixCharacter l A)
  simp only [matrixCharacter, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    TensorPower.tensorPow_apply]
  apply continuous_finsetSum
  intro x hx
  apply continuous_finsetSum
  intro y hy
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro j hj
  exact (continuous_apply (x j)).comp (continuous_apply (y j))

 theorem schurCharacter_continuous (p : Fin q → ℕ) : Continuous (schurCharacter p) := by
  classical
  unfold schurCharacter
  split_ifs
  · exact matrixCharacter_continuous _
  · exact continuous_const

/-- A finite product of actual secular determinants. -/
def secularProduct (xs : List ℂ) (A : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (xs.map (fun x => (1+x • A).det)).prod

 theorem secularProduct_nil (A : Matrix (Fin q) (Fin q) ℂ) : secularProduct [] A=1 := rfl

 theorem secularProduct_cons (x : ℂ) (xs : List ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    secularProduct (x::xs) A=(1+x • A).det*secularProduct xs A := rfl

 theorem secularProduct_continuous (xs : List ℂ) : Continuous (secularProduct (q := q) xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
    change Continuous (fun A : Matrix (Fin q) (Fin q) ℂ => (1+x • A).det*secularProduct xs A)
    apply Continuous.mul _ ih
    fun_prop

/-- Character coefficient of a finite product, defined by the actual Haar integral. -/
def coefficientIntegrand (p t : Fin q → ℕ) (xs : List ℂ) (U : Analytic.Unitary q) : ℂ :=
  schurCharacter p (U⁻¹).val*schurCharacter t U.val*secularProduct xs (U⁻¹).val

def coefficientIntegral (p t : Fin q → ℕ) (xs : List ℂ) : ℂ :=
  ∫ U : Analytic.Unitary q, coefficientIntegrand p t xs U ∂Analytic.unitaryHaar q

 theorem coefficientIntegrand_continuous (p t : Fin q → ℕ) (xs : List ℂ) :
    Continuous (coefficientIntegrand p t xs) := by
  unfold coefficientIntegrand
  exact (((schurCharacter_continuous p).comp (continuous_subtype_val.comp continuous_inv)).mul
    ((schurCharacter_continuous t).comp continuous_subtype_val)).mul
      ((secularProduct_continuous xs).comp (continuous_subtype_val.comp continuous_inv))

 theorem coefficientIntegrand_integrable (p t : Fin q → ℕ) (xs : List ℂ) :
    Integrable (coefficientIntegrand p t xs) (Analytic.unitaryHaar q) :=
  (coefficientIntegrand_continuous p t xs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

 theorem coefficientIntegral_zero {p : Fin q → ℕ} (hp : ¬Antitone p)
    (t : Fin q → ℕ) (xs : List ℂ) : coefficientIntegral p t xs=0 := by
  simp only [coefficientIntegral,coefficientIntegrand,schurCharacter_zero_of_not_antitone hp,
    zero_mul,integral_zero]

 theorem coefficientIntegral_nil (p t : Fin q → ℕ) (hp : Antitone p) (ht : Antitone t) :
    coefficientIntegral p t []=if p=t then 1 else 0 := by
  simpa only [coefficientIntegral,coefficientIntegrand,secularProduct_nil,mul_one] using
    integral_schurCharacter_pair p t hp ht

/-- Integrating one secular factor is the exact finite vertical-strip recursion. -/
theorem coefficientIntegral_cons (p t : Fin q → ℕ) (hp : Antitone p) (x : ℂ) (xs : List ℂ) :
    coefficientIntegral p t (x::xs) =
      ∑ S : Finset (Fin q), x^S.card*coefficientIntegral (p+Partition.indic S) t xs := by
  classical
  have he (U : Analytic.Unitary q) : coefficientIntegrand p t (x::xs) U =
      ∑ S : Finset (Fin q), x^S.card*coefficientIntegrand (p+Partition.indic S) t xs U := by
    unfold coefficientIntegrand
    rw [secularProduct_cons]
    rw [show schurCharacter p (U⁻¹).val*schurCharacter t U.val*
        ((1+x • (U⁻¹).val).det*secularProduct xs (U⁻¹).val) =
      (schurCharacter p (U⁻¹).val*(1+x • (U⁻¹).val).det)*schurCharacter t U.val*
        secularProduct xs (U⁻¹).val by ring,
      schurCharacter_mul_secular p hp, sum_mul,sum_mul]
    apply sum_congr rfl
    intro S hS
    ring
  unfold coefficientIntegral
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro S hS
    exact (coefficientIntegrand_integrable (p+Partition.indic S) t xs).const_mul _

open scoped Classical in
/-- Finite weighted vertical-strip paths. Every visited shape must be a partition. -/
def verticalCoefficient (p t : Fin q → ℕ) (xs : List ℂ) : ℂ :=
  if hp : Antitone p then
    match xs with
    | [] => if p=t then 1 else 0
    | x::xs => ∑ S : Finset (Fin q), x^S.card*verticalCoefficient (p+Partition.indic S) t xs
  else 0
termination_by xs.length

/-- No character identity is assumed: actual Haar integration equals the finite path recursion. -/
theorem coefficientIntegral_eq_vertical (p t : Fin q → ℕ) (ht : Antitone t) (xs : List ℂ) :
    coefficientIntegral p t xs=verticalCoefficient p t xs := by
  classical
  induction xs generalizing p with
  | nil =>
    by_cases hp : Antitone p
    · rw [verticalCoefficient,dif_pos hp,coefficientIntegral_nil p t hp ht]
    · rw [coefficientIntegral_zero hp,verticalCoefficient,dif_neg hp]
  | cons x xs ih =>
    by_cases hp : Antitone p
    · rw [coefficientIntegral_cons p t hp,verticalCoefficient,dif_pos hp]
      apply sum_congr rfl
      intro S hS
      rw [ih]
    · rw [coefficientIntegral_zero hp,verticalCoefficient,dif_neg hp]

/-- The actual determinant-twisted Haar integral selects rectangular terminal shapes. -/
theorem integral_det_secularProduct (m : ℕ) (xs : List ℂ) :
    (∫ U : Analytic.Unitary q, U.val.det^m*secularProduct xs (U⁻¹).val
      ∂Analytic.unitaryHaar q) = verticalCoefficient (0 : Fin q → ℕ) (fun _ => m) xs := by
  have ht : Antitone (fun _ : Fin q => m) := by intro a b hab; rfl
  have h := coefficientIntegral_eq_vertical (0 : Fin q → ℕ) (fun _ => m) ht xs
  simpa only [coefficientIntegral,coefficientIntegrand,schurCharacter_zero,
    schurCharacter_rectangle,one_mul] using h

end
end Moments.PolynomialCharacters
