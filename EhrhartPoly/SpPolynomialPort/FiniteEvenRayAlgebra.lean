import EhrhartPoly.SpPolynomialPort.EvenRayPolynomiality
import Mathlib.Algebra.Algebra.Rat

/-! # Algebra of finite polynomial-weighted even rays

Membership in this span means a finite linear combination of literal
phase-ring terms. Multiplication preserves membership, since exponent
slopes add. The zero coefficient of every member has a polynomial tail.
-/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Filter

def evenRayTerm (k : ℕ) (R : PhaseCoefficientRing k) (v : Fin k → ℤ)
    (p : ℚ[X]) (N : ℕ) : OrderedLaurent k :=
  orderedScalar k (p.eval (N : ℚ)) *
    (orderedMonomial k (fun i => (N : ℤ)*v i) 1 * orderedPhaseEmbedding k R)

def evenRayGenerators (k : ℕ) : Set (ℕ → OrderedLaurent k) :=
  {f | ∃ R v p, (∀ i, Even (v i)) ∧ f = evenRayTerm k R v p}

def evenRaySpan (k : ℕ) : Submodule ℚ (ℕ → OrderedLaurent k) :=
  Submodule.span ℚ (evenRayGenerators k)

theorem evenRayTerm_mem (k : ℕ) (R : PhaseCoefficientRing k) (v : Fin k → ℤ)
    (p : ℚ[X]) (hv : ∀ i, Even (v i)) :
    evenRayTerm k R v p ∈ evenRaySpan k :=
  Submodule.subset_span ⟨R,v,p,hv,rfl⟩

theorem evenRayTerm_mul (k : ℕ) (R S : PhaseCoefficientRing k)
    (v w : Fin k → ℤ) (p q : ℚ[X]) :
    evenRayTerm k R v p * evenRayTerm k S w q =
      evenRayTerm k (R*S) (fun i => v i+w i) (p*q) := by
  funext N
  simp only [Pi.mul_apply,evenRayTerm,eval_mul,map_mul]
  have hm : orderedMonomial k (fun i => (N : ℤ)*v i) 1 *
      orderedMonomial k (fun i => (N : ℤ)*w i) 1 =
      orderedMonomial k (fun i => (N : ℤ)*(v i+w i)) 1 := by
    rw [orderedMonomial_mul,one_mul]
    congr 1
    funext i
    ring
  calc
    _ = (orderedScalar k (p.eval (N : ℚ))*orderedScalar k (q.eval (N : ℚ))) *
        ((orderedMonomial k (fun i => (N : ℤ)*v i) 1 *
          orderedMonomial k (fun i => (N : ℤ)*w i) 1) *
          (orderedPhaseEmbedding k R*orderedPhaseEmbedding k S)) := by ring
    _ = _ := by rw [hm]

theorem evenRaySpan_mul {k : ℕ} {f g : ℕ → OrderedLaurent k}
    (hf : f ∈ evenRaySpan k) (hg : g ∈ evenRaySpan k) :
    f*g ∈ evenRaySpan k := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨R,v,p,hv,rfl⟩ := hf
    obtain ⟨S,w,q,hw,rfl⟩ := hg
    rw [evenRayTerm_mul]
    exact evenRayTerm_mem k _ _ _ (fun i => (hv i).add (hw i))
  | zero_left => simp
  | zero_right => simp
  | add_left f g h _ _ _ hf hg =>
    simpa only [add_mul] using (evenRaySpan k).add_mem hf hg
  | add_right f g h _ _ _ hf hg =>
    simpa only [mul_add] using (evenRaySpan k).add_mem hf hg
  | smul_left c f g _ _ h =>
    simpa only [smul_mul_assoc] using (evenRaySpan k).smul_mem c h
  | smul_right c f g _ _ h =>
    simpa only [mul_smul_comm] using (evenRaySpan k).smul_mem c h

theorem evenRaySpan_const (k : ℕ) (R : PhaseCoefficientRing k) :
    (fun _ : ℕ => orderedPhaseEmbedding k R) ∈ evenRaySpan k := by
  convert evenRayTerm_mem k R (fun _ => 0) 1 (fun _ => ⟨0,by simp⟩) using 1
  funext N
  simp only [evenRayTerm,eval_one,map_one,mul_zero,orderedMonomial_zero,one_mul]

theorem evenRaySpan_prod {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℕ → OrderedLaurent k) (hf : ∀ i ∈ s, f i ∈ evenRaySpan k) :
    (∏ i ∈ s, f i) ∈ evenRaySpan k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert! evenRaySpan_const k 1 using 1
    funext N
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact evenRaySpan_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem evenRaySpan_constantTerm {k : ℕ} {f : ℕ → OrderedLaurent k}
    (hf : f ∈ evenRaySpan k) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop, orderedConstantTerm k (f N) = p.eval (N : ℚ) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨R,v,p,hv,rfl⟩ := hf
    obtain ⟨q,B,hB⟩ := constantTerm_even_ray_eventually_polynomial k R v hv
    refine ⟨p*q,Filter.eventually_atTop.2 ⟨B,fun N hN => ?_⟩⟩
    unfold evenRayTerm orderedConstantTerm
    rw [orderedCoeff_scalar_mul]
    change p.eval (N : ℚ)*orderedConstantTerm k _ = _
    rw [hB N hN,eval_mul]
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

end BaileyKeating.Polynomiality
