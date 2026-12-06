import EhrhartPoly.EhrhartPort.QuasipolynomialCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Algebra of quasipolynomials on the positive natural numbers -/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Finset

def PositiveQuasipolynomial (f : ℕ → ℚ) : Prop :=
  ∃ (h : ℕ) (hh : 0<h) (E : Fin h → ℚ[X]),∀ N : ℕ,0<N →
    f N=(E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ)

theorem PositiveQuasipolynomial.refine_period {f : ℕ → ℚ}
    {h H : ℕ} (hh : 0<h) (hH : 0<H) (hdiv : h∣H) (E : Fin h → ℚ[X])
    (hE : ∀ N : ℕ,0<N → f N=(E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ)) :
    ∃ F : Fin H → ℚ[X],∀ N : ℕ,0<N → f N=(F ⟨N%H,Nat.mod_lt N hH⟩).eval (N : ℚ) := by
  refine ⟨fun a => E ⟨a.val%h,Nat.mod_lt _ hh⟩,?_⟩
  intro N hN
  simpa only [Nat.mod_mod_of_dvd N hdiv] using hE N hN

theorem PositiveQuasipolynomial.sum {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℚ) (hf : ∀ i,PositiveQuasipolynomial (f i)) :
    PositiveQuasipolynomial (fun N => ∑ i,f i N) := by
  classical
  choose h hh E hE using hf
  let H := ∏ i,h i
  have hH : 0<H := Finset.prod_pos (fun i _ => hh i)
  have hdiv (i : ι) : h i∣H := Finset.dvd_prod_of_mem h (Finset.mem_univ i)
  have hp (i : ι) := PositiveQuasipolynomial.refine_period (hh i) hH (hdiv i) (E i) (hE i)
  choose F hF using hp
  refine ⟨H,hH,fun a => ∑ i,F i a,?_⟩
  intro N hN
  rw [eval_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => hF i N hN)

theorem PositiveQuasipolynomial.mul_const {f : ℕ → ℚ} (hf : PositiveQuasipolynomial f)
    (c : ℚ) : PositiveQuasipolynomial (fun N => c*f N) := by
  obtain ⟨h,hh,E,hE⟩ := hf
  refine ⟨h,hh,fun a => C c*E a,?_⟩
  intro N hN
  change c*f N=_
  rw [eval_mul,eval_C,hE N hN]

theorem positive_quasipolynomial_eq_of_eventual {f : ℕ → ℚ}
    (hf : PositiveQuasipolynomial f) (p : ℚ[X]) (B : ℕ)
    (hp : ∀ N : ℕ,B≤N → f N=p.eval (N : ℚ)) :
    ∀ N : ℕ,0<N → f N=p.eval (N : ℚ) := by
  obtain ⟨h,hh,E,hE⟩ := hf
  have he (a : Fin h) : E a=p := by
    apply eq_of_eval_eq_progression_tail (E a) p h a.val (max B 1) hh
    intro n hn
    have hbound : max B 1≤a.val+h*n :=
      hn.trans ((Nat.le_mul_of_pos_left n hh).trans (Nat.le_add_left _ _))
    have hm : (a.val+h*n)%h=a.val := by
      simp only [Nat.add_mod,Nat.mul_mod_right,add_zero,Nat.mod_eq_of_lt a.isLt]
    have hfin : (⟨(a.val+h*n)%h,Nat.mod_lt _ hh⟩ : Fin h)=a := Fin.ext hm
    have hval := hp (a.val+h*n) (le_max_left _ _ |>.trans hbound)
    rw [hE _ (by omega),hfin] at hval
    exact hval
  intro N hN
  rw [hE N hN,he]

end BaileyKeating.Polynomiality
