import EhrhartPoly.SpPolynomialPort.SymplecticMainTheorem

noncomputable section
namespace EhrhartPoly.Reuse.SymplecticPolynomial
open BaileyKeating Polynomial Filter Asymptotics
open scoped Topology

/-- Actual Haar polynomiality at every natural rank, including zero. -/
theorem actual_haar_moment_rational_polynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ,
      Analytic.momentSp N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) :=
  Polynomiality.momentSp_polynomial k β

/-- Real-polynomial formulation of the actual Haar moment. -/
theorem actual_haar_moment_real_polynomial (k β : ℕ) :
    ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N k β :=
  Polynomiality.momentSp_real_polynomial k β

/-- Exact degree and source-volume leading coefficient for positive parameters. -/
theorem actual_haar_moment_polynomial_degree_leadingCoeff {k β : ℕ}
    (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N k β) ∧
      p.natDegree = (k * β) * (2 * (k * β) + 1) - k ∧
      p.leadingCoeff = sourceRegionVolume hk hβ :=
  momentSp_polynomial_degree_leadingCoeff hk hβ

/-- The original main theorem, with actual Haar and printed count identities. -/
theorem actual_symplectic_main_theorem {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N k β) ∧
      (∀ N : ℕ, p.eval (N : ℝ) = (Nat.card (PrintedISp N k β) : ℝ)) ∧
      p.natDegree = (k * β) * (2 * (k * β) + 1) - k ∧
      p.leadingCoeff = sourceRegionVolume hk hβ ∧ 0 < sourceRegionVolume hk hβ ∧
      (fun N : ℕ => Analytic.momentSp N k β -
        sourceRegionVolume hk hβ * (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k - 1)) :=
  symplectic_main_theorem hk hβ

end EhrhartPoly.Reuse.SymplecticPolynomial
