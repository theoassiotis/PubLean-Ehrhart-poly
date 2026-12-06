import Moments.Counting

/-!
Coordinate elimination for disjoint finite sum constraints. This is the algebraic
step used in §3: one designated pivot in each constrained diagonal is recovered
with coefficient 1. The construction works over both ℤ and ℝ.
-/
namespace Moments
namespace Elimination
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The label identifies a constrained fibre; `none` means unconstrained.
Each fibre has a designated pivot. Distinct fibres cannot share a coordinate. -/
structure System (I J : Type*) where
  label : I → Option J
  pivot : J → I
  label_pivot : ∀ j, label (pivot j) = some j

namespace System

variable (S : System I J)

omit [Fintype I] [Fintype J] in
theorem pivot_injective : Function.Injective S.pivot := by
  intro j l h
  have := congrArg S.label h
  simpa only [S.label_pivot, Option.some.injEq] using this

abbrev Free := {i : I // ∀ j, S.pivot j ≠ i}
noncomputable instance : Fintype S.Free := Fintype.ofFinite _

variable {A : Type*} [AddCommGroup A]

noncomputable def fibre (j : J) : Finset I := by
  classical
  exact univ.filter (fun i => S.label i = some j)

omit [Fintype J] in
@[simp] theorem mem_fibre (i : I) (j : J) : i ∈ S.fibre j ↔ S.label i = some j := by
  classical
  simp [fibre]

omit [Fintype J] in
@[simp] theorem pivot_mem_fibre (j l : J) : S.pivot l ∈ S.fibre j ↔ l = j := by
  simp [S.label_pivot]

noncomputable def fibreSum (x : I → A) (j : J) : A := ∑ i ∈ S.fibre j, x i

/-- Extend the free coordinates by zero at every pivot. -/
noncomputable def extend (v : S.Free → A) (i : I) : A := by
  classical
  exact if h : ∀ j, S.pivot j ≠ i then v ⟨i, h⟩ else 0

omit [Fintype I] in
@[simp] theorem extend_free (v : S.Free → A) (i : S.Free) : S.extend v i = v i := by
  classical
  simp only [extend, dif_pos i.property]

omit [Fintype I] in
@[simp] theorem extend_pivot (v : S.Free → A) (j : J) : S.extend v (S.pivot j) = 0 := by
  classical
  simp [extend]

/-- Solve each pivot by subtracting the sum of the other coordinates in its fibre. -/
noncomputable def fill (b : J → A) (v : S.Free → A) (i : I) : A := by
  classical
  exact S.extend v i + ∑ j : J, if i = S.pivot j then b j - S.fibreSum (S.extend v) j else 0

@[simp] theorem fill_free (b : J → A) (v : S.Free → A) (i : S.Free) :
    S.fill b v i = v i := by
  classical
  have hn : ∀ j, (i : I) ≠ S.pivot j := fun j => (i.property j).symm
  simp [fill, hn]

 theorem fill_pivot (b : J → A) (v : S.Free → A) (j : J) :
    S.fill b v (S.pivot j) = b j - S.fibreSum (S.extend v) j := by
  classical
  simp only [fill, extend_pivot, zero_add]
  rw [sum_eq_single j]
  · simp
  · intro l hl hlj
    rw [if_neg (fun h => hlj (S.pivot_injective h).symm)]
  · simp

 theorem fibreSum_fill (b : J → A) (v : S.Free → A) (j : J) :
    S.fibreSum (S.fill b v) j = b j := by
  classical
  unfold fibreSum fill
  rw [sum_add_distrib, sum_comm]
  simp only [sum_ite_eq', pivot_mem_fibre]
  simp only [mem_univ, ite_true]
  change S.fibreSum (S.extend v) j + (b j - S.fibreSum (S.extend v) j) = b j
  simp [sub_eq_add_neg, add_left_comm]

omit [Fintype J] in
theorem free_of_fibre_ne {i : I} {j : J} (hi : i ∈ S.fibre j)
    (hn : i ≠ S.pivot j) : ∀ l, S.pivot l ≠ i := by
  intro l he
  have hl : l = j := (S.pivot_mem_fibre j l).mp (he.symm ▸ hi)
  subst l
  exact hn he.symm

/-- A solution of the fibre equations is determined by its free coordinates. -/
 theorem determined (b : J → A) {x y : I → A}
    (hx : ∀ j, S.fibreSum x j = b j) (hy : ∀ j, S.fibreSum y j = b j)
    (hf : ∀ i : S.Free, x i = y i) : x = y := by
  classical
  funext i
  by_cases hi : ∀ j, S.pivot j ≠ i
  · exact hf ⟨i, hi⟩
  · push_neg at hi
    obtain ⟨j, rfl⟩ := hi
    have hm : S.pivot j ∈ S.fibre j := (S.mem_fibre _ _).mpr (S.label_pivot j)
    have ht : (∑ q ∈ (S.fibre j).erase (S.pivot j), x q) =
        ∑ q ∈ (S.fibre j).erase (S.pivot j), y q := by
      apply sum_congr rfl
      intro q hq
      have hq' := mem_erase.mp hq
      exact hf ⟨q, S.free_of_fibre_ne hq'.2 hq'.1⟩
    have he : (∑ q ∈ (S.fibre j).erase (S.pivot j), x q) + x (S.pivot j) =
        (∑ q ∈ (S.fibre j).erase (S.pivot j), x q) + y (S.pivot j) := by
      calc
        _ = S.fibreSum x j := sum_erase_add _ _ hm
        _ = S.fibreSum y j := (hx j).trans (hy j).symm
        _ = (∑ q ∈ (S.fibre j).erase (S.pivot j), y q) + y (S.pivot j) :=
          (sum_erase_add _ _ hm).symm
        _ = _ := congrArg (fun a => a + y (S.pivot j)) ht.symm
    exact add_left_cancel he

 theorem fill_restrict (b : J → A) (x : I → A) (hx : ∀ j, S.fibreSum x j = b j) :
    S.fill b (fun i => x i) = x := by
  apply S.determined b (S.fibreSum_fill b _) hx
  intro i
  exact S.fill_free b _ i

/-- The integer solution lattice is parametrised by unrestricted integer coordinates;
the same formulas over ℝ parametrise the ambient affine constraint space. -/
noncomputable def solutionEquiv (b : J → A) :
    {x : I → A // ∀ j, S.fibreSum x j = b j} ≃ (S.Free → A) where
  toFun x i := x.val i
  invFun v := ⟨S.fill b v, S.fibreSum_fill b v⟩
  left_inv x := Subtype.ext (S.fill_restrict b x.val x.property)
  right_inv v := funext (S.fill_free b v)

 theorem card_free : Fintype.card S.Free = Fintype.card I - Fintype.card J := by
  classical
  let e : S.Free ≃ {i : I // i ∉ Set.range S.pivot} :=
    Equiv.subtypeEquivRight (fun i => by simp [Set.mem_range])
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  have hr : Fintype.card (Set.range S.pivot) = Fintype.card J :=
    (Fintype.card_congr (Equiv.ofInjective S.pivot S.pivot_injective)).symm
  rw [hr]

end System
end Elimination
end Moments
