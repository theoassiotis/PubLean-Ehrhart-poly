import EhrhartPoly.Unitary.Collision.RayAlgebra
import EhrhartPoly.Unitary.TypeA.EventualPolynomiality

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Filter BaileyKeating.Polynomiality

theorem raySpan_constantTerm {k : ℕ} {f : ℕ → OrderedLaurent k}
    (hf : f ∈ raySpan k) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop, orderedConstantTerm k (f N) = p.eval (N : ℚ) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨R,v,p,rfl⟩ := hf
    obtain ⟨q,hq⟩ := TypeA.constantTerm_ray_eventually_polynomial k R v
    refine ⟨p*q,hq.mono ?_⟩
    intro N hN
    unfold rayTerm orderedConstantTerm
    rw [orderedCoeff_scalar_mul]
    change p.eval (N : ℚ)*orderedConstantTerm k _ = _
    rw [hN,eval_mul]
  | zero =>
    exact ⟨0,Filter.Eventually.of_forall (fun N => by
      simpa only [Pi.zero_apply,eval_zero,orderedConstantTerm] using orderedCoeff_zero k (fun _ => 0))⟩
  | add f g _ _ hf hg =>
    apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_))
      (polynomial_tail_add hf hg)
    exact orderedCoeff_add k _ _ _
  | smul c f _ hf =>
    obtain ⟨p,hp⟩ := hf
    refine ⟨C c*p,hp.mono (fun N hN => ?_)⟩
    have hs : c • f N = orderedScalar k c*f N := by
      rw [Algebra.smul_def]
      congr 1
      exact congrArg (fun h : ℚ →+* OrderedLaurent k => h c) (Subsingleton.elim _ _)
    change orderedConstantTerm k (c • f N) = _
    rw [hs]
    unfold orderedConstantTerm
    rw [orderedCoeff_scalar_mul]
    change c*orderedConstantTerm k (f N) = _
    rw [hN,eval_mul,eval_C]

end EhrhartPoly.Unitary.Collision
