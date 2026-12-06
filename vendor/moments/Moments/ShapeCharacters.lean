import Moments.ExteriorCharacter
import Moments.HomogeneousCharacters
import Moments.UnitarySchurDistinct

namespace Moments.PolynomialCharacters
open Matrix Finset TensorPower MeasureTheory
noncomputable section
variable {q : ℕ}

/-- Canonical Schur label attached to an ordinary partition padded to q rows. -/
def shapeLabel (p : Fin q → ℕ) (hp : Antitone p) :
    IrrepLabel (Equiv.Perm (Fin (∑ i, p i))) := (exists_part_eq hp rfl).choose

 theorem shapeLabel_spec (p : Fin q → ℕ) (hp : Antitone p) :
    HasRows q (shapeLabel p hp) ∧ part q (shapeLabel p hp)=p :=
  (exists_part_eq hp rfl).choose_spec

open scoped Classical in
/-- Polynomial Schur character indexed by its actual padded partition; zero off partitions. -/
def schurCharacter (p : Fin q → ℕ) (A : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  if hp : Antitone p then matrixCharacter (shapeLabel p hp) A else 0

 theorem schurCharacter_zero_of_not_antitone {p : Fin q → ℕ} (hp : ¬Antitone p)
    (A : Matrix (Fin q) (Fin q) ℂ) : schurCharacter p A=0 := by
  classical
  rw [schurCharacter,dif_neg hp]

 theorem schurCharacter_eq_matrixCharacter {p : Fin q → ℕ} (hp : Antitone p)
    {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows q l) (he : part q l=p)
    (A : Matrix (Fin q) (Fin q) ℂ) : schurCharacter p A=matrixCharacter l A := by
  classical
  have hd : (∑ i, p i)=k := by rw [← he]; exact sum_part hl
  subst k
  have hlEq : shapeLabel p hp=l := hasRows_iff_part (shapeLabel_spec p hp).1 hl
    ((shapeLabel_spec p hp).2.trans he.symm)
  rw [schurCharacter,dif_pos hp,hlEq]

/-- Pieri in ordinary partition coordinates; non-partition summands are exactly zero. -/
theorem schurCharacter_mul_exterior (p : Fin q → ℕ) (hp : Antitone p) (r : ℕ)
    (A : Matrix (Fin q) (Fin q) ℂ) :
    schurCharacter p A*exteriorCharacter r A =
      ∑ S∈powersetCard r (univ : Finset (Fin q)), schurCharacter (p+Partition.indic S) A := by
  let μ := shapeLabel p hp
  have hμ := (shapeLabel_spec p hp).1
  calc
    schurCharacter p A*exteriorCharacter r A = matrixCharacter μ A*exteriorCharacter r A := by
      rw [schurCharacter_eq_matrixCharacter hp μ hμ (shapeLabel_spec p hp).2]
    _ = ∑ l∈pieriSet q μ r, matrixCharacter l A := matrixCharacter_mul_exterior hμ A
    _ = ∑ l∈pieriSet q μ r, schurCharacter (part q l) A := by
      apply sum_congr rfl
      intro l hl
      exact (schurCharacter_eq_matrixCharacter (antitone_part l) l (mem_pieriSet.mp hl).1 rfl A).symm
    _ = _ := by
      rw [sum_pieriSet hμ (fun s => schurCharacter s A)
        (fun S hS => schurCharacter_zero_of_not_antitone hS A)]
      rw [(shapeLabel_spec p hp).2]

/-- Relabelling a tensor degree transports a Schur label without changing its matrix character. -/
def castLabel {k h : ℕ} (e : k=h) (l : IrrepLabel (Equiv.Perm (Fin k))) :
    IrrepLabel (Equiv.Perm (Fin h)) := e ▸ l

 theorem castLabel_part {k h : ℕ} (e : k=h) (l : IrrepLabel (Equiv.Perm (Fin k))) :
    part q (castLabel e l)=part q l := by cases e; rfl

 theorem castLabel_character {k h : ℕ} (e : k=h) (l : IrrepLabel (Equiv.Perm (Fin k)))
    (A : Matrix (Fin q) (Fin q) ℂ) : matrixCharacter (castLabel e l) A=matrixCharacter l A := by
  cases e
  rfl

/-- Full Haar orthogonality for the constructed polynomial unitary characters. -/
theorem integral_schurCharacter_pair (p t : Fin q → ℕ) (hp : Antitone p) (ht : Antitone t) :
    (∫ U : Analytic.Unitary q, schurCharacter p (U⁻¹).val*schurCharacter t U.val
      ∂Analytic.unitaryHaar q) = if p=t then 1 else 0 := by
  classical
  by_cases he : p=t
  · subst t
    rw [if_pos rfl]
    simpa only [schurCharacter,dif_pos hp] using integral_schur_self (shapeLabel p hp) (shapeLabel_spec p hp).1
  · rw [if_neg he]
    simp only [schurCharacter,dif_pos hp,dif_pos ht]
    by_cases hd : (∑ i, p i)=(∑ i, t i)
    · let t' := castLabel hd.symm (shapeLabel t ht)
      have ht' : part q t'=t := by rw [castLabel_part,(shapeLabel_spec t ht).2]
      have hne : shapeLabel p hp≠t' := by
        intro h
        apply he
        exact (shapeLabel_spec p hp).2.symm.trans ((congrArg (part q) h).trans ht')
      have h := integral_schur_distinct (q := q) hne
      simpa only [t',castLabel_character] using h
    · exact integral_matrixCharacter_different_degree (shapeLabel p hp) (shapeLabel t ht) hd

 theorem principalMatrixMinor_univ (A : Matrix (Fin q) (Fin q) ℂ) :
    principalMatrixMinor A univ=A.det := by
  let e : ↥(univ : Finset (Fin q)) ≃ Fin q :=
    {toFun := Subtype.val
     invFun := fun i => ⟨i,mem_univ i⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  change (A.submatrix e e).det=A.det
  exact det_submatrix_equiv_self e A

 theorem exteriorCharacter_top (A : Matrix (Fin q) (Fin q) ℂ) : exteriorCharacter q A=A.det := by
  have hu : powersetCard q (univ : Finset (Fin q))={univ} := by
    simpa only [card_univ,Fintype.card_fin] using powersetCard_self (univ : Finset (Fin q))
  rw [exteriorCharacter_eq_principalMinors,hu,sum_singleton,principalMatrixMinor_univ]

 theorem matrixCharacter_zeroShape {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k)))
    (hl : HasRows q l) (hp : part q l=0) (A : Matrix (Fin q) (Fin q) ℂ) : matrixCharacter l A=1 := by
  have hk : k=0 := by rw [← sum_part hl,hp]; simp
  subst k
  have he : tensorPow (k := 0) A=tensorPow (k := 0) (diagonal (fun _ : Fin q => (1:ℂ))) := by
    ext x y
    simp [TensorPower.tensorPow_apply]
  rw [matrixCharacter,he]
  exact glChar_of_part_eq_zero hl hp _

 theorem schurCharacter_zero (A : Matrix (Fin q) (Fin q) ℂ) : schurCharacter (0 : Fin q → ℕ) A=1 := by
  have hp : Antitone (0 : Fin q → ℕ) := by intro a b hab; rfl
  classical
  rw [schurCharacter,dif_pos hp]
  exact matrixCharacter_zeroShape _ (shapeLabel_spec _ hp).1 (shapeLabel_spec _ hp).2 A

/-- The rectangular character in q matrix rows is the mth determinant character. -/
theorem schurCharacter_rectangle (m : ℕ) (A : Matrix (Fin q) (Fin q) ℂ) :
    schurCharacter (fun _ : Fin q => m) A=A.det^m := by
  induction m with
  | zero => simpa only [Pi.zero_def,pow_zero] using schurCharacter_zero A
  | succ m ih =>
    have hp : Antitone (fun _ : Fin q => m) := by intro a b hab; rfl
    have h := schurCharacter_mul_exterior (fun _ : Fin q => m) hp q A
    have hu : powersetCard q (univ : Finset (Fin q))={univ} := by
      simpa only [card_univ,Fintype.card_fin] using powersetCard_self (univ : Finset (Fin q))
    have he : (fun _ : Fin q => m)+Partition.indic (univ : Finset (Fin q)) = fun _ => m+1 := by
      funext i
      simp [Partition.indic]
    rw [exteriorCharacter_top,hu,sum_singleton,he,ih] at h
    exact h.symm.trans (pow_succ A.det m).symm

end
end Moments.PolynomialCharacters
