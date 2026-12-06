import EhrhartPoly.Reuse.SymplecticMoments
import EhrhartPoly.Symplectic.InteriorLattice
import EhrhartPoly.PolynomialStructure
import EhrhartPoly.Quasipolynomial

/-! Conditional continuation from positive closed-count data and positive-rank
reciprocity. The value at zero follows from the proved geometric shift and its
threshold count; it is not assumed in the quasipolynomial representation. No
Ehrhart existence or reciprocity theorem is asserted here. -/
set_option autoImplicit false
namespace EhrhartPoly.Symplectic

variable (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
  (P : Polynomial ℂ) (hP : IsSymplecticMoMPolynomial k q P) (Q : Quasipolynomial)
  (positiveClosedCountRepresentation : ∀ N : ℕ, 0 < N → Q.eval (N : ℤ) =
    (Nat.card (Polytope.LatticePoints N k q hk hq) : ℂ))
  (positiveRankReciprocity : ∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) =
    (-1 : ℂ) ^ degreeSp k q * (Nat.card (Polytope.InteriorLatticePoints N k q hk hq) : ℂ))

include hk hP Q positiveClosedCountRepresentation in
/-- Positive-rank count agreement already fixes the genuine quasipolynomial everywhere. -/
theorem positive_source_quasipolynomial_eq_momPolynomial :
    ∀ z : ℤ, Q.eval z = P.eval (z : ℂ) := by
  apply Q.eval_eq_polynomial_of_positive_nat_eval_eq P
  intro N hN
  rw [positiveClosedCountRepresentation N hN]
  exact (Reuse.symplecticMoMPolynomial_eval_source_lattice_count k q hk hq P hP N hN).symm

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- Transfer positive-rank reciprocity without assuming any closed-count value at zero. -/
theorem polynomial_reciprocity_of_positive_source (N : ℕ) (hN : 0 < N) :
    P.eval (-(N : ℂ)) =
      (-1 : ℂ) ^ degreeSp k q * (Nat.card (Polytope.InteriorLatticePoints N k q hk hq) : ℂ) := by
  have hc := positive_source_quasipolynomial_eq_momPolynomial k q hk hq P hP Q
    positiveClosedCountRepresentation (-(N : ℤ))
  calc
    P.eval (-(N : ℂ)) = Q.eval (-(N : ℤ)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using hc.symm
    _ = _ := positiveRankReciprocity N hN

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- The negative tail uses only positive ranks on the closed-count side. -/
theorem polynomial_negative_tail_of_positive_source (N : ℕ) (hN : (2*(k*q)+1) < N) :
    P.eval (-(N : ℂ)) = (-1 : ℂ)^degreeSp k q *
      P.eval ((N : ℂ)-(((2*(k*q)+1) : ℕ) : ℂ)) := by
  have hshift := Polytope.interior_lattice_card_shift (N-(2*(k*q)+1)) k q hk hq
  have hadd : N-(2*(k*q)+1)+2*(k*q)+1 = N-(2*(k*q)+1)+(2*(k*q)+1) := by omega
  rw [hadd] at hshift
  have hheight : N-(2*(k*q)+1)+(2*(k*q)+1) = N := Nat.sub_add_cancel (by omega)
  rw [hheight] at hshift
  have heval := Reuse.symplecticMoMPolynomial_eval_source_lattice_count k q hk hq P hP
    (N-(2*(k*q)+1)) (by omega)
  have harg : ((N-(2*(k*q)+1) : ℕ) : ℂ) = (N : ℂ)-(((2*(k*q)+1) : ℕ) : ℂ) := Nat.cast_sub (by omega)
  calc
    P.eval (-(N : ℂ)) = (-1 : ℂ)^degreeSp k q *
        (Nat.card (Polytope.InteriorLatticePoints N k q hk hq) : ℂ) :=
      polynomial_reciprocity_of_positive_source k q hk hq P hP Q positiveClosedCountRepresentation
        positiveRankReciprocity N (by omega)
    _ = (-1 : ℂ)^degreeSp k q *
        (Nat.card (Polytope.LatticePoints (N-(2*(k*q)+1)) k q hk hq) : ℂ) := by rw [hshift]
    _ = _ := by rw [← heval, harg]

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- Positive reciprocity at the proved threshold supplies the missing polynomial value at zero. -/
theorem polynomial_eval_zero_of_positive_source_reciprocity : P.eval 0 = 1 := by
  have htail := polynomial_negative_tail_of_positive_source k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity
  have href := reflection_of_negative_tail ((2*(k*q)+1)) (degreeSp k q) P htail 0
  simp only [sub_zero] at href
  have hthreshold := polynomial_reciprocity_of_positive_source k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity ((2*(k*q)+1)) (by positivity)
  rw [Polytope.interior_lattice_card_threshold k q hk hq, Nat.cast_one, mul_one] at hthreshold
  have hsign : (-1 : ℂ)^degreeSp k q ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hsign
  calc
    (-1 : ℂ)^degreeSp k q * P.eval 0 = P.eval (-(((2*(k*q)+1) : ℕ) : ℂ)) := href.symm
    _ = (-1 : ℂ)^degreeSp k q := hthreshold
    _ = (-1 : ℂ)^degreeSp k q * 1 := (mul_one _).symm

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- The closed-count representation at zero is now a consequence, so all natural ranks agree. -/
theorem source_count_representation_all_nat_of_positive_reciprocity :
    ∀ N : ℕ, Q.eval (N : ℤ) = (Nat.card (Polytope.LatticePoints N k q hk hq) : ℂ) := by
  intro N
  by_cases hN : 0 < N
  · exact positiveClosedCountRepresentation N hN
  · have hzero : N = 0 := by omega
    subst N
    rw [Polytope.lattice_card_zero k q hk hq, Nat.cast_one, Nat.cast_zero]
    calc
      Q.eval 0 = P.eval 0 := by
        simpa only [Int.cast_zero] using positive_source_quasipolynomial_eq_momPolynomial
          k q hk hq P hP Q positiveClosedCountRepresentation 0
      _ = 1 := polynomial_eval_zero_of_positive_source_reciprocity k q hk hq P hP Q
        positiveClosedCountRepresentation positiveRankReciprocity

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- All natural evaluations equal actual closed counts, after deriving the zero value. -/
theorem polynomial_nat_eval_eq_source_count_of_positive_reciprocity (N : ℕ) :
    P.eval (N : ℂ) = (Nat.card (Polytope.LatticePoints N k q hk hq) : ℂ) := by
  have hcounts := source_count_representation_all_nat_of_positive_reciprocity k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity N
  have hcont := positive_source_quasipolynomial_eq_momPolynomial k q hk hq P hP Q
    positiveClosedCountRepresentation (N : ℤ)
  simpa only [Int.cast_natCast] using hcont.symm.trans hcounts

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- Positive closed counts exclude every nonnegative integer root, including zero. -/
theorem polynomial_nat_eval_ne_zero_of_positive_reciprocity (N : ℕ) :
    P.eval (N : ℂ) ≠ 0 := by
  rw [polynomial_nat_eval_eq_source_count_of_positive_reciprocity k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity N]
  exact_mod_cast ne_of_gt (Polytope.lattice_card_pos N k q hk hq)

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- The actual positive-height interior vanishing produces each prescribed negative root. -/
theorem polynomial_negative_root_of_positive_source_reciprocity (N : ℕ) (hN : 0 < N)
    (hbelow : N ≤ 2*(k*q)) : P.eval (-(N : ℂ)) = 0 := by
  rw [polynomial_reciprocity_of_positive_source k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity N hN,
    Polytope.interior_lattice_card_eq_zero_below N k q hN hk hq hbelow,
    Nat.cast_zero, mul_zero]

include hk hP Q positiveClosedCountRepresentation positiveRankReciprocity in
/-- Conditional Theorem1.3 assembly from positive closed counts and positive reciprocity only. -/
theorem symplectic_structure_of_positive_source_quasipolynomial_reciprocity :
    SymplecticIntegerRoots k q P ∧ SymplecticReflection k q P := by
  have htail := polynomial_negative_tail_of_positive_source k q hk hq P hP Q
    positiveClosedCountRepresentation positiveRankReciprocity
  have htail' : ∀ N : ℕ, 2*k*q+1 < N → P.eval (-(N : ℂ)) =
      (-1 : ℂ)^degreeSp k q * P.eval ((N : ℂ)-((2*k*q+1 : ℕ) : ℂ)) := by
    simpa only [Nat.mul_assoc] using htail
  refine ⟨?_, symplecticReflection_of_negative_tail k q P htail'⟩
  apply symplecticIntegerRoots_of_reflection k q P
  · exact polynomial_nat_eval_ne_zero_of_positive_reciprocity k q hk hq P hP Q
      positiveClosedCountRepresentation positiveRankReciprocity
  · intro N hN hbelow
    exact polynomial_negative_root_of_positive_source_reciprocity k q hk hq P hP Q
      positiveClosedCountRepresentation positiveRankReciprocity N hN (by
        simp only [Nat.mul_assoc] at hbelow ⊢; omega)
  · exact reflection_of_negative_tail (2*k*q+1) (degreeSp k q) P htail'

end EhrhartPoly.Symplectic

namespace EhrhartPoly

/-- Conditional global assembly with only positive-rank closed-count representation. -/
theorem theorem13_of_positive_source_quasipolynomial_reciprocity
    (positiveSourceQuasipolynomialReciprocity : ∀ k q : ℕ, ∀ hk : 0 < k, ∀ hq : 0 < q,
      ∃ Q : Quasipolynomial,
        (∀ N : ℕ, 0 < N → Q.eval (N : ℤ) =
          (Nat.card (Symplectic.Polytope.LatticePoints N k q hk hq) : ℂ)) ∧
        (∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) = (-1 : ℂ)^degreeSp k q *
          (Nat.card (Symplectic.Polytope.InteriorLatticePoints N k q hk hq) : ℂ))) :
    Draft.Theorem13 := by
  intro k q hk hq P hP
  obtain ⟨Q, hc, hr⟩ := positiveSourceQuasipolynomialReciprocity k q hk hq
  exact Symplectic.symplectic_structure_of_positive_source_quasipolynomial_reciprocity
    k q hk hq P hP Q hc hr

end EhrhartPoly
