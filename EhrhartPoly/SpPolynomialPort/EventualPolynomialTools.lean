import EhrhartPoly.SpPolynomialPort.PhaseElementPoleDecomposition
import EhrhartPoly.SpPolynomialPort.EvenPolePolynomiality
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Algebraic and cutoff tools for polynomial tails -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality
open Polynomial Filter

theorem polynomial_tail_congr {f g : ℕ → ℚ}
    (hfg : ∀ᶠ N in atTop, f N = g N)
    (hg : ∃ p : ℚ[X], ∀ᶠ N in atTop, g N = p.eval (N : ℚ)) :
    ∃ p : ℚ[X], ∀ᶠ N in atTop, f N = p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p,hfg.and hp |>.mono (fun _ h => h.1.trans h.2)⟩

theorem polynomial_tail_const (c : ℚ) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop, c = p.eval (N : ℚ) :=
  ⟨C c, Filter.Eventually.of_forall (fun _ => (eval_C ..).symm)⟩

theorem polynomial_tail_add {f g : ℕ → ℚ}
    (hf : ∃ p : ℚ[X], ∀ᶠ N in atTop, f N = p.eval (N : ℚ))
    (hg : ∃ p : ℚ[X], ∀ᶠ N in atTop, g N = p.eval (N : ℚ)) :
    ∃ p : ℚ[X], ∀ᶠ N in atTop, f N+g N = p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,(hp.and hq).mono ?_⟩
  intro N h
  rw [h.1,h.2,eval_add]

theorem polynomial_tail_mul {f g : ℕ → ℚ}
    (hf : ∃ p : ℚ[X], ∀ᶠ N in atTop, f N = p.eval (N : ℚ))
    (hg : ∃ p : ℚ[X], ∀ᶠ N in atTop, g N = p.eval (N : ℚ)) :
    ∃ p : ℚ[X], ∀ᶠ N in atTop, f N*g N = p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p*q,(hp.and hq).mono ?_⟩
  intro N h
  rw [h.1,h.2,eval_mul]

theorem polynomial_tail_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℚ)
    (hf : ∀ i ∈ s, ∃ p : ℚ[X], ∀ᶠ N in atTop, f i N = p.eval (N : ℚ)) :
    ∃ p : ℚ[X], ∀ᶠ N in atTop, ∑ i ∈ s, f i N = p.eval (N : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using polynomial_tail_const 0
  | @insert i s hi ih =>
    have hp := polynomial_tail_add (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using hp

theorem affine_eventually_large (a b : ℤ) (ha : 0 < a) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (d : ℤ) ≤ a*(N : ℤ)+b := by
  refine Filter.eventually_atTop.2 ⟨(-b).toNat+d,fun N hN => ?_⟩
  have hmul : (N : ℤ) ≤ a*(N : ℤ) := by
    have hn := Int.natCast_nonneg N
    nlinarith
  have hb : -b ≤ ((-b).toNat : ℤ) := by omega
  omega

theorem affine_eventually_negative (a b : ℤ) (ha : a < 0) :
    ∀ᶠ N : ℕ in atTop, a*(N : ℤ)+b < 0 := by
  have h := affine_eventually_large (-a) (-b) (by omega) 1
  apply h.mono
  intro N hN
  rw [neg_mul] at hN
  norm_num at hN
  omega

theorem binomial_affine_polynomial_tail (a b : ℤ) (ha : 0 < a) (r : ℕ) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop,
      (((r+(a*(N : ℤ)+b).toNat).choose r : ℕ) : ℚ) = p.eval (N : ℚ) := by
  refine ⟨poleCoefficientPolynomial a b r,?_⟩
  apply (affine_eventually_large a b ha 0).mono
  intro N hN
  exact (poleCoefficientPolynomial_eval a b r N _ (Int.toNat_of_nonneg hN)).symm

theorem orderedCoeff_scalar_mul (k : ℕ) (c : ℚ) (f : OrderedLaurent k) (n : Fin k → ℤ) :
    orderedCoeff k (orderedScalar k c*f) n = c*orderedCoeff k f n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change LaurentSeries (OrderedLaurent k) at f
    change orderedCoeff k
      ((HahnSeries.single 0 (orderedScalar k c)*f).coeff (n 0)) _ = _
    rw [laurentCoeff_single_mul, sub_zero]
    exact ih _ _

theorem orderedMonomial_inv (k : ℕ) (v : Fin k → ℤ) :
    (orderedMonomial k v 1)⁻¹ = orderedMonomial k (fun i => -v i) 1 := by
  apply inv_eq_of_mul_eq_one_right
  rw [orderedMonomial_mul, one_mul]
  simpa only [add_neg_cancel] using orderedMonomial_zero k

theorem phasePole_ordered_encoding (k : ℕ) (i : PhasePoleIndex k) :
    ∃ (s : ℚ) (v : Fin k → ℤ), (s=1 ∨ s=-1) ∧
      orderedPhaseEmbedding k (phasePole k i) = orderedScalar k s*orderedMonomial k v 1 := by
  rcases i with b | ⟨j,b⟩ <;> cases b
  · refine ⟨1,fun _ => 0,Or.inl rfl,?_⟩
    simp only [phasePole,map_one,orderedMonomial_zero,mul_one]
  · refine ⟨-1,fun _ => 0,Or.inr rfl,?_⟩
    simp only [phasePole,map_neg,map_one,orderedMonomial_zero,mul_one]
  · refine ⟨1,fun l => ((Finsupp.single j (1 : ℕ)) l : ℤ),Or.inl rfl,?_⟩
    simp only [phasePole,orderedPhaseEmbedding_variable,map_one,one_mul]
  · refine ⟨1,fun l => -((Finsupp.single j (1 : ℕ)) l : ℤ),Or.inl rfl,?_⟩
    simp only [phasePole,orderedPhaseEmbedding_inverseVariable,orderedMonomial_inv,map_one,one_mul]

end BaileyKeating.Polynomiality
