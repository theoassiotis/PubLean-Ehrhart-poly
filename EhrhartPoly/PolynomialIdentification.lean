import EhrhartPoly.Draft.Statements

/-! Uniqueness of a polynomial specified by its positive-integer moments.
This proves no existence, degree, root classification or reflection theorem. -/
namespace EhrhartPoly

theorem polynomial_eq_of_positive_nat_eval_eq (P Q : Polynomial ℂ)
    (h : ∀ N : ℕ, 0 < N → P.eval (N : ℂ) = Q.eval (N : ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := by
    intro a b hab
    have hab' : a + 1 = b + 1 := Nat.cast_injective hab
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro z ⟨n, rfl⟩
  exact h (n + 1) (by omega)

theorem unitaryMoMPolynomial_unique {k q : ℕ} {P Q : Polynomial ℂ}
    (hP : IsUnitaryMoMPolynomial k q P) (hQ : IsUnitaryMoMPolynomial k q Q) : P = Q := by
  apply polynomial_eq_of_positive_nat_eval_eq
  intro N hN
  exact (hP N hN).trans (hQ N hN).symm

theorem symplecticMoMPolynomial_unique {k q : ℕ} {P Q : Polynomial ℂ}
    (hP : IsSymplecticMoMPolynomial k q P) (hQ : IsSymplecticMoMPolynomial k q Q) : P = Q := by
  apply polynomial_eq_of_positive_nat_eval_eq
  intro N hN
  exact (hP N hN).trans (hQ N hN).symm

end EhrhartPoly
