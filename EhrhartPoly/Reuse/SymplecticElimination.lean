import EhrhartPoly.SpPort.SourceCoordinateElimination

set_option autoImplicit false

noncomputable section
namespace EhrhartPoly.Reuse

def symplecticSourceIntegerBalancedEquiv (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (BaileyKeating.SourceFreeCell k q → ℤ) ≃ BaileyKeating.BalancedCellVectors ℤ k q :=
  BaileyKeating.sourceBalancedEquiv (R := ℤ) hk hq

def symplecticSourceRealBalancedEquiv (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (BaileyKeating.SourceFreeCell k q → ℝ) ≃ BaileyKeating.BalancedCellVectors ℝ k q :=
  BaileyKeating.sourceBalancedEquiv (R := ℝ) hk hq

theorem symplecticSource_free_card (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Fintype.card (BaileyKeating.SourceFreeCell k q) = (k * q) * (2 * (k * q) + 1) - k :=
  BaileyKeating.card_sourceFreeCell hk hq

end EhrhartPoly.Reuse
