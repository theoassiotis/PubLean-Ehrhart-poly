import EhrhartPoly.SpPolynomialPort.HaarMomentQuasipolynomial
import EhrhartPoly.SpPolynomialPort.HaarMomentEvenRayExpansion
import EhrhartPoly.EhrhartPort.QuasipolynomialCollapse

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial
variable {k β : ℕ}

/-- General polynomiality of the literal printed count, with no rank
cutoff and no quasipolynomial premise about the source. -/
theorem printedCount_polynomial_of_pos (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℚ[X], ∀ N : ℕ, (Nat.card (PrintedISp N k β) : ℚ)=p.eval (N : ℚ) := by
  obtain ⟨h,hh,E,hE⟩ := printedCount_quasipolynomial hk hβ
  obtain ⟨p,B,hp⟩ := momentSp_eventually_polynomial k β
  have htail : ∀ N : ℕ, B ≤ N → (Nat.card (PrintedISp N k β) : ℚ)=p.eval (N : ℚ) := by
    intro N hN
    have he := hp N hN
    rw [Analytic.momentSp_eq_printed_count] at he
    exact_mod_cast he
  exact ⟨p,quasipolynomial_eq_of_eventual h hh E
    (fun N => (Nat.card (PrintedISp N k β) : ℚ)) p B hE htail⟩

/-- The paper's actual probability-Haar moment is one rational
polynomial at every natural rank, including zero. -/
theorem momentSp_polynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ,
      Analytic.momentSp N k β=((p.eval (N : ℚ) : ℚ) : ℝ) := by
  by_cases hk : k=0
  · subst k
    exact ⟨1,fun N => by simp only [Analytic.momentSp_zero_order,eval_one,Rat.cast_one]⟩
  by_cases hβ : β=0
  · subst β
    exact ⟨1,fun N => by simp only [Analytic.momentSp_zero_exponent,eval_one,Rat.cast_one]⟩
  obtain ⟨p,hp⟩ := printedCount_polynomial_of_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hβ)
  refine ⟨p,fun N => ?_⟩
  rw [Analytic.momentSp_eq_printed_count]
  exact_mod_cast hp N

/-- The literal printed count is polynomial for all natural parameters;
the zero-order and zero-exponent cases have constant value one. -/
theorem printedCount_polynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ, (Nat.card (PrintedISp N k β) : ℚ)=p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := momentSp_polynomial k β
  refine ⟨p,fun N => ?_⟩
  have he := hp N
  rw [Analytic.momentSp_eq_printed_count] at he
  exact_mod_cast he

/-- The requested real-polynomial formulation for the literal printed
array count, with all natural ranks in its domain. -/
theorem printedCount_real_polynomial (k β : ℕ) :
    ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ)=(Nat.card (PrintedISp N k β) : ℝ) := by
  obtain ⟨p,hp⟩ := printedCount_polynomial k β
  refine ⟨p.map (algebraMap ℚ ℝ),fun N => ?_⟩
  have he := Polynomial.eval₂_at_apply (p := p) (algebraMap ℚ ℝ) (N : ℚ)
  rw [← Polynomial.eval_map,map_natCast,← hp N,map_natCast] at he
  exact he

/-- General all-rank polynomiality for the original real Haar moment. -/
theorem momentSp_real_polynomial (k β : ℕ) :
    ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ)=Analytic.momentSp N k β := by
  obtain ⟨p,hp⟩ := printedCount_real_polynomial k β
  exact ⟨p,fun N => (hp N).trans (Analytic.momentSp_eq_printed_count N k β).symm⟩

end BaileyKeating.Polynomiality
