import EhrhartPoly.SpAnalyticPort.SymplecticMoments
import EhrhartPoly.Analytic.Moments

set_option autoImplicit false
noncomputable section

namespace EhrhartPoly.Reuse

/-- Both compact symplectic carriers use the same subtype and skew form. -/
theorem ported_sp_type_eq (N : ℕ) : BaileyKeating.Analytic.Sp N = Analytic.Sp N := rfl

/-- The canonical normalized Haar measures agree, including rank zero. -/
theorem ported_spHaar_eq (N : ℕ) : BaileyKeating.Analytic.spHaar N = Analytic.spHaar N := rfl

theorem momSp_eq_ported_moment (N k q : ℕ) : momSp N k q = BaileyKeating.Analytic.momentSp N k q := by
  rw [BaileyKeating.Analytic.momentSp_eq_interval]
  simp only [momSp, characteristicSp, one_div]
  rfl

end EhrhartPoly.Reuse
