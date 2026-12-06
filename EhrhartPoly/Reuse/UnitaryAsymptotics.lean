import Moments.BumpGamburd
import EhrhartPoly.Analytic.Moments
import EhrhartPoly.Draft.Statements

set_option autoImplicit false
namespace EhrhartPoly.Reuse
open Filter Asymptotics

theorem upstream_dim_eq_degreeU (k q : ℕ) : Moments.Lattice.dim k q = degreeU k q := by
  simp only [Moments.Lattice.dim, degreeU, mul_pow]

/-- Actual Haar moments have positive leading growth with a one-degree lower error. -/
theorem momU_positive_leading_asymptotic (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧
      (fun N : ℕ => momU N k q - c*(N : ℝ)^degreeU k q) =O[atTop]
        (fun N : ℕ => (N : ℝ)^(degreeU k q-1)) := by
  obtain ⟨hc, hmain⟩ := Moments.Analytic.theorem1_1_positive k q hk hq
  refine ⟨Moments.Lattice.leadingCoefficient k q hq, hc, ?_⟩
  have he := Moments.Lattice.paper_exponents k q hk hq
  rw [upstream_dim_eq_degreeU] at he
  unfold Moments.Analytic.MainTheorem at hmain
  rw [← he.1, ← he.2] at hmain
  exact hmain

end EhrhartPoly.Reuse
