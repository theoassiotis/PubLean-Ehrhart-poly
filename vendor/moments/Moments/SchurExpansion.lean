import Moments.TableauContent

/-!
The rectangular Schur polynomial is defined by the paper's tableau expansion.
`schur_quotient_eq` proves that the quotient displayed in §2.2 is exactly our
GT Fourier sum. This is a combinatorial identity; the Haar integral identity
with this quotient still requires the Bump–Gamburd argument.
-/
namespace Moments.Tableaux
open Finset
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- Tableau definition of s_(N^m)(x_1,...,x_(2m)); trailing zero rows are omitted. -/
def rectSchur (m N : ℕ) (x : Fin (2*m) → ℂ) : ℂ :=
  ∑ T : Rect m N, ∏ q : Fin m × Fin N, x (T.entry q.1 q.2)

/-- The paper repeats phase j exactly 2β times, in consecutive blocks. -/
def phaseBlock (k β : ℕ) (hβ : 0<β) (t : Fin (2*(k*β))) : Fin k :=
  ⟨t.val/(2*β), by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*β)).mpr
    have ht := t.isLt
    nlinarith⟩

theorem phaseBlock_eq {k β : ℕ} (hβ : 0<β) (t : Fin (2*(k*β))) (j : Fin k) :
    phaseBlock k β hβ t = j ↔ 2*j.val*β ≤ t.val ∧ t.val<2*(j.val+1)*β := by
  rw [Fin.ext_iff]
  change t.val/(2*β) = j.val ↔ _
  rw [Nat.div_eq_iff (by omega : 0<2*β)]
  have h1 : j.val*(2*β)=2*j.val*β := by ring
  have h2 : 2*j.val*β+2*β=2*(j.val+1)*β := by ring
  rw [h1,h2]
  have hp : 0<2*(j.val+1)*β := by positivity
  omega

/-- e^(2πiθ_j), with the multiplicities in the paper's Schur argument. -/
def phaseVariables {k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k))
    (t : Fin (2*(k*β))) : ℂ := fourier 1 (θ (phaseBlock k β hβ t))

 theorem fourier_nat (n : ℕ) (θ : UnitAddCircle) : fourier (n:ℤ) θ = (fourier 1 θ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add,Nat.cast_one,fourier_add,ih,pow_succ]

 theorem tableau_monomial {N k β : ℕ} (hβ : 0<β) (T : Rect (k*β) N)
    (θ : UnitAddTorus (Fin k)) :
    (∏ q : Fin (k*β) × Fin N, phaseVariables hβ θ (T.entry q.1 q.2)) =
      UnitAddTorus.mFourier
        (fun j : Fin k => (T.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ)) θ := by
  classical
  let g : Fin (k*β) × Fin N → Fin k := fun q => phaseBlock k β hβ (T.entry q.1 q.2)
  change (∏ q, fourier 1 (θ (g q))) = ∏ j, fourier _ (θ j)
  rw [← Finset.prod_fiberwise' univ g (fun j => fourier 1 (θ j))]
  apply prod_congr rfl
  intro j hj
  rw [prod_const,fourier_nat]
  congr 1
  unfold Rect.blockContent
  congr 1
  ext q
  simp only [mem_filter,mem_univ,true_and]
  exact phaseBlock_eq hβ _ j

/-- The numerator in the paper's Schur quotient is the sum of content monomials. -/
theorem rectSchur_phaseVariables {N k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k)) :
    rectSchur (k*β) N (phaseVariables hβ θ) =
      ∑ T : Rect (k*β) N, UnitAddTorus.mFourier
        (fun j : Fin k => (T.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ)) θ := by
  unfold rectSchur
  apply sum_congr rfl
  intro T hT
  exact tableau_monomial hβ T θ

/-- Multiplication by the denominator's inverse subtracts Nβ from every content. -/
theorem schur_prefactor_eq {N k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k)) :
    UnitAddTorus.mFourier (fun _ : Fin k => -(N:ℤ)*β) θ *
      rectSchur (k*β) N (phaseVariables hβ θ) = Projection.generatingFunction N k β θ := by
  rw [rectSchur_phaseVariables hβ θ,mul_sum,← generatingFunction_eq N k β θ]
  apply sum_congr rfl
  intro T hT
  rw [← UnitAddTorus.mFourier_add]
  have he : (fun _ : Fin k => -(N:ℤ)*β) +
      (fun j : Fin k => (T.blockContent (2*j.val*β) (2*(j.val+1)*β):ℤ)) = contentFrequency T := by
    funext j
    simp only [Pi.add_apply,contentFrequency]
    ring
  rw [he]

/-- The exact Schur quotient of §2.2, with θ measured in unit turns. -/
theorem schur_quotient_eq {N k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k)) :
    rectSchur (k*β) N (phaseVariables hβ θ) /
      (∏ j : Fin k, fourier ((N:ℤ)*β) (θ j)) = Projection.generatingFunction N k β θ := by
  rw [← schur_prefactor_eq hβ θ]
  have hinv : UnitAddTorus.mFourier (fun _ : Fin k => -(N:ℤ)*β) θ =
      (∏ j : Fin k, fourier ((N:ℤ)*β) (θ j))⁻¹ := by
    change (∏ j : Fin k, fourier (-(N:ℤ)*β) (θ j)) = _
    rw [← Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro j hj
    have h : fourier (-(N:ℤ)*β) (θ j) * fourier ((N:ℤ)*β) (θ j) = 1 := by
      rw [← fourier_add]
      rw [show -(N:ℤ)*β+(N:ℤ)*β=0 by ring]
      exact fourier_zero
    exact eq_inv_of_mul_eq_one_left h
  rw [hinv,div_eq_mul_inv,mul_comm]

end
end Moments.Tableaux
