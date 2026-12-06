import Moments.TableauCounting
import Moments.MomentProjection

namespace Moments.Analytic
noncomputable section

/-- After the proved weighted tableau/GT expansion, the exact open analytic
statement is the Bump–Gamburd Schur quotient in §2.2. This equivalence does not
assert either side. -/
theorem BGIdentity_iff_schur {k β : ℕ} (hβ : 0<β) :
    BGIdentity k β ↔ ∀ (N : ℕ) (θ : UnitAddTorus (Fin k)),
      (phaseAverage N k β θ:ℂ) =
        Tableaux.rectSchur (k*β) N (Tableaux.phaseVariables hβ θ) /
          (∏ j : Fin k, fourier ((N:ℤ)*β) (θ j)) := by
  simp only [BGIdentity,Tableaux.schur_quotient_eq hβ]

end
end Moments.Analytic
