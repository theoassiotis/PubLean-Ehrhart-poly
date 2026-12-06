import Moments.NormalizedFirstMoment

namespace Moments
open Finset
noncomputable section

/-- In the one-cell square, the single bounded entry is the whole array. -/
def boxOneEquivInterval (N : ℕ) : Box 1 N ≃ ↥(Icc (0:ℤ) N) where
  toFun x := ⟨x.val 1 1,mem_Icc.mpr (x.bounds 1 1 ⟨by omega,by omega,by omega,by omega⟩)⟩
  invFun b :=
    { val := fun i j => if i=1 ∧ j=1 then b.val else 0
      outside := by
        intro i j h
        rw [if_neg]
        intro he
        exact h (by unfold Square; omega)
      bounds := by
        intro i j h
        have hi : i=1 := by rcases h with ⟨h1,h2,h3,h4⟩; omega
        have hj : j=1 := by rcases h with ⟨h1,h2,h3,h4⟩; omega
        simp only [hi,hj,and_self,if_pos]
        exact mem_Icc.mp b.property
      rows := by intros; omega
      cols := by intros; omega }
  left_inv x := by
    apply Box.ext
    funext i j
    by_cases h : i=1 ∧ j=1
    · rcases h with ⟨rfl,rfl⟩; simp
    · have hs : ¬Square 1 i j := by unfold Square; omega
      simp only [if_neg h,x.outside i j hs]
  right_inv b := by apply Subtype.ext; simp

/-- The k=β=1 array constraints are empty; retain exactly the one-cell square. -/
def arraysOneEquivBox (N : ℕ) : Arrays N 1 1 ≃ Box 1 N where
  toFun x := x.val
  invFun x := ⟨x,by intro l hl hu; omega⟩
  left_inv x := rfl
  right_inv x := rfl

 theorem gt_count_first (N : ℕ) : Fintype.card (GT N 1 1) = N+1 := by
  let e := (gtArrayEquiv N 1 1).trans ((arraysOneEquivBox N).trans (boxOneEquivInterval N))
  rw [Fintype.card_congr e,Fintype.card_coe,Int.card_Icc]
  simp

namespace Analytic

/-- The moment/count identity is unconditional in the first-moment family, for every N. -/
theorem momentCountIdentity_first : MomentCountIdentity 1 1 := by
  intro N
  rw [moment_first,gt_count_first]

/-- An unconditional Theorem 1.1 for k=β=1, using the same actual moment and volume coefficient. -/
theorem theorem1_1_first : MainTheorem 1 1 (by decide) :=
  theorem1_1_of_moment_identity 1 1 (by decide) (by decide) momentCountIdentity_first

end Analytic
end
end Moments
