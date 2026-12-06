import Moments.Equivalence
namespace Moments
open Finset

/-- Restriction to the finite square, with values in the finite integer interval. -/
def Box.code {m N : ℤ} (x : Box m N) :
    (↥(Icc 1 m)) → (↥(Icc 1 m)) → ↥(Icc 0 N) := fun i j =>
  ⟨x.val i j, mem_Icc.mpr (x.bounds i j
    ⟨(mem_Icc.mp i.property).1, (mem_Icc.mp i.property).2,
      (mem_Icc.mp j.property).1, (mem_Icc.mp j.property).2⟩)⟩

theorem Box.code_injective (m N : ℤ) : Function.Injective (@Box.code m N) := by
  intro x y he
  apply Box.ext
  funext i j
  by_cases hs : Square m i j
  · let a : ↥(Icc 1 m) := ⟨i, mem_Icc.mpr ⟨hs.1, hs.2.1⟩⟩
    let b : ↥(Icc 1 m) := ⟨j, mem_Icc.mpr ⟨hs.2.2.1, hs.2.2.2⟩⟩
    exact congrArg Subtype.val (congrFun (congrFun he a) b)
  · rw [x.outside i j hs, y.outside i j hs]

instance (m N : ℤ) : Finite (Box m N) := Finite.of_injective _ (Box.code_injective m N)
instance (N k β : ℕ) : Finite (Arrays N k β) := inferInstanceAs (Finite (Subtype _))
instance (N k β : ℕ) : Finite (GT N k β) :=
  Finite.of_injective (gtArrayEquiv N k β) (gtArrayEquiv N k β).injective

noncomputable instance (N k β : ℕ) : Fintype (Arrays N k β) := Fintype.ofFinite _
noncomputable instance (N k β : ℕ) : Fintype (GT N k β) := Fintype.ofFinite _

/-- Equality of the two finite counts, the combinatorial part of Proposition 2.12. -/
theorem count_eq (N k β : ℕ) : Fintype.card (GT N k β) = Fintype.card (Arrays N k β) :=
  Fintype.card_congr (gtArrayEquiv N k β)

theorem natCard_eq (N k β : ℕ) : Nat.card (GT N k β) = Nat.card (Arrays N k β) :=
  Nat.card_congr (gtArrayEquiv N k β)

end Moments
