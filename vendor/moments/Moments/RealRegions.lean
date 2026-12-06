import Moments.FiniteArrays
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Moments
namespace Elimination.System
open Finset
variable {I J : Type*} [Fintype I] [Fintype J] (S : Elimination.System I J)

omit [Fintype I] in
theorem extend_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (v : S.Free → A) :
    S.extend (fun i => f (v i)) = fun i => f (S.extend v i) := by
  classical
  funext i
  unfold extend
  split_ifs <;> simp

omit [Fintype J] in
theorem fibreSum_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : I → A) (j : J) :
    S.fibreSum (fun i => f (x i)) j = f (S.fibreSum x j) := by
  simp only [fibreSum, map_sum]

 theorem fill_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (b : J → A) (v : S.Free → A) :
    S.fill (fun j => f (b j)) (fun i => f (v i)) = fun i => f (S.fill b v i) := by
  classical
  funext i
  simp only [fill, S.extend_map f v, map_add, map_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp only [map_sub, map_zero, S.fibreSum_map]

omit [Fintype I] in
theorem extend_add (u v : S.Free → ℝ) : S.extend (u+v) = S.extend u + S.extend v := by
  classical
  funext i
  simp only [Pi.add_apply, extend]
  by_cases h : ∀ j, S.pivot j ≠ i
  · simp only [dif_pos h]
  · simp only [dif_neg h, zero_add]

omit [Fintype I] in
theorem extend_smul (a : ℝ) (u : S.Free → ℝ) : S.extend (a • u) = a • S.extend u := by
  classical
  funext i
  simp only [Pi.smul_apply, extend]
  by_cases h : ∀ j, S.pivot j ≠ i
  · simp only [dif_pos h]
  · simp only [dif_neg h, smul_zero]

 theorem fill_add (b c : J → ℝ) (u v : S.Free → ℝ) :
    S.fill (b+c) (u+v) = S.fill b u + S.fill c v := by
  classical
  funext i
  by_cases hi : ∀ j, S.pivot j ≠ i
  · change S.fill (b+c) (u+v) i = S.fill b u i + S.fill c v i
    rw [S.fill_free _ _ ⟨i,hi⟩, S.fill_free _ _ ⟨i,hi⟩, S.fill_free _ _ ⟨i,hi⟩]
    rfl
  · push_neg at hi
    obtain ⟨j,rfl⟩ := hi
    simp only [fill_pivot, Pi.add_apply, S.extend_add, fibreSum, sum_add_distrib]
    abel

 theorem fill_smul (a : ℝ) (b : J → ℝ) (u : S.Free → ℝ) :
    S.fill (a • b) (a • u) = a • S.fill b u := by
  classical
  funext i
  by_cases hi : ∀ j, S.pivot j ≠ i
  · change S.fill (a • b) (a • u) i = a * S.fill b u i
    rw [S.fill_free _ _ ⟨i,hi⟩, S.fill_free _ _ ⟨i,hi⟩]
    rfl
  · push_neg at hi
    obtain ⟨j,rfl⟩ := hi
    simp only [fill_pivot, Pi.smul_apply, S.extend_smul, fibreSum, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]

 theorem fill_mix (b : J → ℝ) (u v : S.Free → ℝ) (a c : ℝ) (hac : a+c=1) :
    S.fill b (a • u + c • v) = a • S.fill b u + c • S.fill b v := by
  rw [← S.fill_smul, ← S.fill_smul, ← S.fill_add]
  have hb : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
  rw [hb]

omit [Fintype I] in
theorem continuous_extend : Continuous (S.extend : (S.Free → ℝ) → I → ℝ) := by
  classical
  apply continuous_pi
  intro i
  unfold extend
  split_ifs with h
  · exact continuous_apply (⟨i,h⟩ : S.Free)
  · exact continuous_const

 theorem continuous_fill (b : J → ℝ) : Continuous (S.fill b : (S.Free → ℝ) → I → ℝ) := by
  classical
  apply continuous_pi
  intro i
  apply (continuous_apply i |>.comp S.continuous_extend).add
  apply continuous_finsetSum
  intro j hj
  by_cases h : i = S.pivot j
  · simp only [h, ite_true]
    apply continuous_const.sub
    unfold fibreSum
    apply continuous_finsetSum
    intro q hq
    exact (continuous_apply q).comp S.continuous_extend
  · simp only [h, ite_false]
    exact continuous_const

end Elimination.System

namespace Lattice
open MeasureTheory Set
open scoped Pointwise
noncomputable section

 theorem shape_convex {m : ℤ} (N : ℝ) : Convex ℝ {x : Cell m → ℝ | Shape N x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro q
    change 0 ≤ a*x q+b*y q ∧ a*x q+b*y q ≤ N
    constructor
    · exact add_nonneg (mul_nonneg ha (hx.1 q).1) (mul_nonneg hb (hy.1 q).1)
    · calc
        _ ≤ a*N+b*N := add_le_add (mul_le_mul_of_nonneg_left (hx.1 q).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 q).2 hb)
        _ = N := by rw [← add_mul, hab, one_mul]
  · intro q r hj hi
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 q r hj hi) ha)
      (mul_le_mul_of_nonneg_left (hy.2.1 q r hj hi) hb)
  · intro q r hi hj
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 q r hi hj) ha)
      (mul_le_mul_of_nonneg_left (hy.2.2 q r hi hj) hb)

 theorem shape_closed {m : ℤ} (N : ℝ) : IsClosed {x : Cell m → ℝ | Shape N x} := by
  change IsClosed ({x : Cell m → ℝ | ∀ q, 0 ≤ x q ∧ x q ≤ N} ∩
    ({x : Cell m → ℝ | ∀ q r, (q.2:ℤ)=(r.2:ℤ) → (q.1:ℤ)+1=(r.1:ℤ) → x q ≤ x r} ∩
    {x : Cell m → ℝ | ∀ q r, (q.1:ℤ)=(r.1:ℤ) → (q.2:ℤ)+1=(r.2:ℤ) → x r ≤ x q}))
  apply IsClosed.inter
  · simp only [setOf_forall]
    exact isClosed_iInter (fun q => (isClosed_le continuous_const (continuous_apply q)).inter
      (isClosed_le (continuous_apply q) continuous_const))
  · apply IsClosed.inter <;> simp only [setOf_forall]
    · exact isClosed_iInter (fun q => isClosed_iInter (fun r => isClosed_iInter (fun _ =>
        isClosed_iInter (fun _ => isClosed_le (continuous_apply q) (continuous_apply r)))))
    · exact isClosed_iInter (fun q => isClosed_iInter (fun r => isClosed_iInter (fun _ =>
        isClosed_iInter (fun _ => isClosed_le (continuous_apply r) (continuous_apply q)))))

/-- The reduced polytope V_(k,β) of §3; deleted coordinates are explicitly filled. -/
def region (k β : ℕ) (hβ : 0 < β) : Set (Free k β hβ → ℝ) :=
  {v | Shape (1:ℝ) ((paperSystem k β hβ).fill (fun s => (weight k β s:ℝ)) v)}

 theorem region_convex (k β : ℕ) (hβ : 0 < β) : Convex ℝ (region k β hβ) := by
  intro x hx y hy a b ha hb hab
  change Shape (1:ℝ) _
  rw [(paperSystem k β hβ).fill_mix _ x y a b hab]
  exact shape_convex 1 hx hy ha hb hab

 theorem region_closed (k β : ℕ) (hβ : 0 < β) : IsClosed (region k β hβ) :=
  (shape_closed (m := (k:ℤ)*β) 1).preimage ((paperSystem k β hβ).continuous_fill _)

 theorem region_subset_cube (k β : ℕ) (hβ : 0 < β) :
    region k β hβ ⊆ Set.Icc (0 : Free k β hβ → ℝ) 1 := by
  intro v hv
  constructor <;> intro i
  · change (0:ℝ) ≤ v i
    have h := hv.1 i.val
    simpa only [Elimination.System.fill_free] using h.1
  · change v i ≤ (1:ℝ)
    have h := hv.1 i.val
    simpa only [Elimination.System.fill_free] using h.2

 theorem region_compact (k β : ℕ) (hβ : 0 < β) : IsCompact (region k β hβ) :=
  isCompact_Icc.of_isClosed_subset (region_closed k β hβ) (region_subset_cube k β hβ)

/-- Volume in the independent coordinate space, rather than ambient square volume. -/
def leadingCoefficient (k β : ℕ) (hβ : 0 < β) : ℝ :=
  (volume (region k β hβ)).toReal

end
end Lattice
end Moments
