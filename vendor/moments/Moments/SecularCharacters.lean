import Moments.ShapeCharacters

namespace Moments.PolynomialCharacters
open Matrix Finset TensorPower
noncomputable section
variable {q : ℕ}

/-- Grouping all finite subsets by their size, with no ordering choice. -/
theorem sum_subsets_by_card {M : Type*} [AddCommMonoid M] (f : Finset (Fin q) → M) :
    (∑ S : Finset (Fin q), f S) =
      ∑ r∈range (q+1), ∑ S∈powersetCard r (univ : Finset (Fin q)), f S := by
  classical
  have hm : ∀ S∈(univ : Finset (Finset (Fin q))), S.card∈range (q+1) := by
    intro S hS
    rw [mem_range]
    have h := card_le_univ S
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le h
  rw [← sum_fiberwise_of_maps_to (g := fun S : Finset (Fin q) => S.card) hm f]
  apply sum_congr rfl
  intro r hr
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp

/-- The actual secular polynomial is the generating function of exterior characters. -/
theorem det_one_add_smul_characters (A : Matrix (Fin q) (Fin q) ℂ) (x : ℂ) :
    (1+x • A).det = ∑ r∈range (q+1), x^r*exteriorCharacter r A := by
  have h := RectangularDeterminant.det_one_sub_smul A (-x)
  simp only [neg_neg,neg_smul,sub_neg_eq_add] at h
  rw [h,sum_subsets_by_card]
  apply sum_congr rfl
  intro r hr
  rw [exteriorCharacter_eq_principalMinors,mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [(mem_powersetCard.mp hS).2]
  rfl

/-- Multiplication by one secular factor adds an arbitrary vertical strip. -/
theorem schurCharacter_mul_secular (p : Fin q → ℕ) (hp : Antitone p)
    (A : Matrix (Fin q) (Fin q) ℂ) (x : ℂ) :
    schurCharacter p A*(1+x • A).det =
      ∑ S : Finset (Fin q), x^S.card*schurCharacter (p+Partition.indic S) A := by
  rw [det_one_add_smul_characters,mul_sum,sum_subsets_by_card]
  apply sum_congr rfl
  intro r hr
  rw [show schurCharacter p A*(x^r*exteriorCharacter r A) =
      x^r*(schurCharacter p A*exteriorCharacter r A) by ring,
    schurCharacter_mul_exterior p hp r A,mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [(mem_powersetCard.mp hS).2]

end
end Moments.PolynomialCharacters
