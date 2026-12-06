import EhrhartPoly.SpPolynomialPort.GeneralSymplecticPolynomiality
import EhrhartPoly.SpPolynomialPort.SymplecticVolumeAsymptotic
import EhrhartPoly.SpPolynomialPort.PolynomialGrowthIdentification

/-! # The symplectic main theorem of Assiotis--Bailey--Keating

The original Haar moment is a polynomial of the exact source dimension,
with leading coefficient equal to the strictly positive source volume,
and with the stated one-degree-lower asymptotic remainder.
-/
noncomputable section
namespace BaileyKeating
open Polynomial Filter Asymptotics
open scoped Topology
variable {k β : ℕ}

theorem momentSp_polynomial_degree_leadingCoeff (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ)=Analytic.momentSp N k β) ∧
      p.natDegree=(k*β)*(2*(k*β)+1)-k ∧ p.leadingCoeff=sourceRegionVolume hk hβ := by
  obtain ⟨p,hp⟩ := Polynomiality.momentSp_real_polynomial k β
  have hlimit : Tendsto
      (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^((k*β)*(2*(k*β)+1)-k))
      atTop (𝓝 (sourceRegionVolume hk hβ)) := by
    simpa only [hp] using momentSp_normalized_tendsto hk hβ
  obtain ⟨hd,hc⟩ := Polynomiality.polynomial_degree_leadingCoeff_of_normalized_limit p
    ((k*β)*(2*(k*β)+1)-k) (sourceRegionVolume hk hβ)
    (ne_of_gt (sourceRegionVolume_pos hk hβ)) hlimit
  exact ⟨p,hp,hd,hc⟩

/-- Theorem 1.1, assembled for the actual probability-Haar moment and
the literal printed count. The polynomial has exact degree and positive
source-volume leading coefficient, with the paper's error term. -/
theorem symplectic_main_theorem (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ)=Analytic.momentSp N k β) ∧
      (∀ N : ℕ, p.eval (N : ℝ)=(Nat.card (PrintedISp N k β) : ℝ)) ∧
      p.natDegree=(k*β)*(2*(k*β)+1)-k ∧
      p.leadingCoeff=sourceRegionVolume hk hβ ∧ 0 < sourceRegionVolume hk hβ ∧
      (fun N : ℕ => Analytic.momentSp N k β-
        sourceRegionVolume hk hβ*(N : ℝ)^((k*β)*(2*(k*β)+1)-k)) =O[atTop]
        (fun N : ℕ => (N : ℝ)^((k*β)*(2*(k*β)+1)-k-1)) := by
  obtain ⟨p,hp,hd,hc⟩ := momentSp_polynomial_degree_leadingCoeff hk hβ
  exact ⟨p,hp,(fun N => (hp N).trans (Analytic.momentSp_eq_printed_count N k β)),
    hd,hc,sourceRegionVolume_pos hk hβ,momentSp_volume_isBigO hk hβ⟩

end BaileyKeating
