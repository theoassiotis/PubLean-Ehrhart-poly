import Moments.UnitaryMoments
import EhrhartPoly.Analytic.CompactSymplectic

/-! Source: arXiv:2111.07879v2, pp.1–2. All measures below are normalized
Haar probability measures on the compact groups. `Sp N` has matrix size `2*N`.
No combinatorial count is used as the definition of an analytic moment. -/

noncomputable section
namespace EhrhartPoly
open MeasureTheory

/-- Actual U(N) Haar moment; upstream β is the paper's q. -/
abbrev momU (N k q : ℕ) : ℝ := Moments.Analytic.moment N k q

/-- det(I - g exp(-iθ)) for the compact unitary symplectic group SP(2N). -/
def characteristicSp {N : ℕ} (g : Analytic.Sp N) (θ : ℝ) : ℂ :=
  Matrix.det (1 - Complex.exp (-Complex.I * (θ : ℂ)) • Analytic.spMatrix g)

/-- The paper's SP(2N) moment, with interval average (2π)⁻¹∫₀²π. -/
def momSp (N k q : ℕ) : ℝ :=
  ∫ g : Analytic.Sp N,
    ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖characteristicSp g θ‖ ^ (2 * q)) ^ k ∂Analytic.spHaar N

end EhrhartPoly
