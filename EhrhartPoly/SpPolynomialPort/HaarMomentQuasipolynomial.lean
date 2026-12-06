import EhrhartPoly.SpPolynomialPort.SourceEhrhart

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial
variable {k β : ℕ}

theorem momentSp_quasipolynomial (hk : 0 < k) (hβ : 0 < β) :
    ∃ (h : ℕ) (hh : 0 < h) (E : Fin h → ℚ[X]), ∀ N : ℕ,
      Analytic.momentSp N k β=
        (((E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) : ℚ) : ℝ) := by
  obtain ⟨h,hh,E,hE⟩ := sourceHomogeneousLatticePoints_quasipolynomial hk hβ
  refine ⟨h,hh,E,fun N => ?_⟩
  rw [momentSp_eq_sourceHomogeneousLatticePoints hk hβ]
  exact_mod_cast hE N

end BaileyKeating.Polynomiality
