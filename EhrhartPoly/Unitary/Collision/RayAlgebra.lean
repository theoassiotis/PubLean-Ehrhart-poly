import EhrhartPoly.Unitary.TypeA.NormalForm
import Mathlib.Algebra.Algebra.Rat

noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Filter BaileyKeating.Polynomiality

def rayTerm (k : ℕ) (R : TypeA.CoefficientRing k) (v : Fin k → ℤ)
    (p : ℚ[X]) (N : ℕ) : OrderedLaurent k :=
  orderedScalar k (p.eval (N : ℚ)) *
    (orderedMonomial k (fun i => (N : ℤ)*v i) 1 * TypeA.orderedEmbedding k R)

def rayGenerators (k : ℕ) : Set (ℕ → OrderedLaurent k) :=
  {f | ∃ R v p, f = rayTerm k R v p}

def raySpan (k : ℕ) : Submodule ℚ (ℕ → OrderedLaurent k) :=
  Submodule.span ℚ (rayGenerators k)

theorem rayTerm_mem (k : ℕ) (R : TypeA.CoefficientRing k) (v : Fin k → ℤ)
    (p : ℚ[X]) :
    rayTerm k R v p ∈ raySpan k :=
  Submodule.subset_span ⟨R,v,p,rfl⟩

theorem rayTerm_mul (k : ℕ) (R S : TypeA.CoefficientRing k)
    (v w : Fin k → ℤ) (p q : ℚ[X]) :
    rayTerm k R v p * rayTerm k S w q =
      rayTerm k (R*S) (fun i => v i+w i) (p*q) := by
  funext N
  simp only [Pi.mul_apply,rayTerm,eval_mul,map_mul]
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
          (TypeA.orderedEmbedding k R*TypeA.orderedEmbedding k S)) := by ring
    _ = _ := by rw [hm]

theorem raySpan_mul {k : ℕ} {f g : ℕ → OrderedLaurent k}
    (hf : f ∈ raySpan k) (hg : g ∈ raySpan k) :
    f*g ∈ raySpan k := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨R,v,p,rfl⟩ := hf
    obtain ⟨S,w,q,rfl⟩ := hg
    rw [rayTerm_mul]
    exact rayTerm_mem k _ _ _
  | zero_left => simp
  | zero_right => simp
  | add_left f g h _ _ _ hf hg =>
    simpa only [add_mul] using (raySpan k).add_mem hf hg
  | add_right f g h _ _ _ hf hg =>
    simpa only [mul_add] using (raySpan k).add_mem hf hg
  | smul_left c f g _ _ h =>
    simpa only [smul_mul_assoc] using (raySpan k).smul_mem c h
  | smul_right c f g _ _ h =>
    simpa only [mul_smul_comm] using (raySpan k).smul_mem c h

theorem raySpan_const (k : ℕ) (R : TypeA.CoefficientRing k) :
    (fun _ : ℕ => TypeA.orderedEmbedding k R) ∈ raySpan k := by
  convert rayTerm_mem k R (fun _ => 0) 1 using 1
  funext N
  simp only [rayTerm,eval_one,map_one,mul_zero,orderedMonomial_zero,one_mul]

theorem raySpan_prod {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℕ → OrderedLaurent k) (hf : ∀ i ∈ s, f i ∈ raySpan k) :
    (∏ i ∈ s, f i) ∈ raySpan k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert! raySpan_const k 1 using 1
    funext N
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact raySpan_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end EhrhartPoly.Unitary.Collision
