import Moments.KnotWindows
import Moments.GTVandermonde

namespace Moments.Splines
open Finset ContinuousGT
noncomputable section
open scoped Classical

/-- The pairs in the product 1 ≤ j-i ≤ gap of equation (9). -/
def spanIndices {q : ℕ} (gap : ℕ) (i : Fin q) : Finset (Fin q) :=
  univ.filter (fun j => i.val<j.val ∧ j.val≤ i.val+gap)

def spanProduct {q : ℕ} (z : Fin q → ℝ) (gap : ℕ) : ℝ :=
  ∏ i, ∏ j∈spanIndices gap i, (z j-z i)

@[simp] theorem spanProduct_zero {q : ℕ} (z : Fin q → ℝ) : spanProduct z 0=1 := by
  have he (i : Fin q) : spanIndices 0 i=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    simp only [spanIndices,mem_filter,mem_univ,true_and] at hj
    omega
  simp only [spanProduct,he,prod_empty,prod_const_one]

 theorem spanProduct_succ {q : ℕ} (z : Fin q → ℝ) (gap : ℕ) :
    spanProduct z (gap+1)=
      (∏ i : Fin q, if h : i.val+gap+1<q then z ⟨i.val+gap+1,h⟩-z i else 1)*spanProduct z gap := by
  unfold spanProduct
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  by_cases h : i.val+gap+1<q
  · rw [dif_pos h]
    let j : Fin q := ⟨i.val+gap+1,h⟩
    have he : spanIndices (gap+1) i=insert j (spanIndices gap i) := by
      ext k
      simp only [spanIndices,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hk
        by_cases he : k.val=i.val+gap+1
        · exact Or.inl (Fin.ext he)
        · exact Or.inr ⟨hk.1,by omega⟩
      · intro hk
        rcases hk with he|hk
        · subst k
          dsimp [j]
          constructor <;> omega
        · constructor <;> omega
    have hn : j∉spanIndices gap i := by
      simp only [spanIndices,mem_filter,mem_univ,true_and]
      dsimp [j]
      omega
    rw [he,prod_insert hn]
  · rw [dif_neg h,one_mul]
    have he : spanIndices (gap+1) i=spanIndices gap i := by
      ext k
      simp only [spanIndices,mem_filter,mem_univ,true_and]
      have := k.isLt
      omega
    rw [he]

/-- Increasing the gap adds exactly the pairs at that new distance. -/
theorem spanProduct_step {m gap : ℕ} (z : Fin (m+gap+1) → ℝ) :
    spanProduct z (gap+1)=
      (∏ i : Fin m,
        (z ⟨i.val+gap+1,by have := i.isLt; omega⟩-z ⟨i.val,by have := i.isLt; omega⟩))*
          spanProduct z gap := by
  rw [spanProduct_succ]
  congr 1
  let f (i : Fin (m+(gap+1))) : ℝ :=
    if h : i.val+gap+1<m+(gap+1) then z ⟨i.val+gap+1,h⟩-z i else 1
  change (∏ i : Fin (m+(gap+1)),f i)=_
  rw [Fin.prod_univ_add]
  have hfirst (i : Fin m) : f (i.castAdd (gap+1))=
      z ⟨i.val+gap+1,by have := i.isLt; omega⟩-z ⟨i.val,by have := i.isLt; omega⟩ := by
    dsimp only [f]
    rw [dif_pos (by change i.val+gap+1<m+(gap+1); have := i.isLt; omega)]
    congr 1 <;> apply congrArg z <;> apply Fin.ext <;> rfl
  have hlast (i : Fin (gap+1)) : f (i.natAdd m)=1 := by
    dsimp only [f]
    rw [dif_neg (by change ¬(m+i.val+gap+1<m+(gap+1)); omega)]
  simp only [hfirst,hlast,prod_const_one,mul_one]

/-- The explicit normalization constant is the reciprocal of this product. -/
def trapezoidNormalizer (m gap : ℕ) : ℝ := (gap.factorial:ℝ)^m*gtNormalizer gap

 theorem trapezoidNormalizer_pos (m gap : ℕ) : 0<trapezoidNormalizer m gap := by
  apply mul_pos
  · exact pow_pos (by exact_mod_cast Nat.factorial_pos gap) _
  · exact gtNormalizer_pos gap

 theorem trapezoidNormalizer_step (m gap : ℕ) :
    trapezoidNormalizer m (gap+1)=(gap+1:ℝ)^m*trapezoidNormalizer (m+1) gap := by
  simp only [trapezoidNormalizer,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_pow,gtNormalizer_succ,pow_succ]
  ring

/-- The precise right-hand side of equation (9), kept separate from the volume
so that the desired identity is a theorem rather than a definition. -/
def trapezoidSplineExpression {q : ℕ} (m d : ℕ) (z : Fin q → ℝ) (a : Row m) : ℝ :=
  spanProduct z (d+1)/trapezoidNormalizer m (d+1)*
    Matrix.det (fun i j : Fin m => splineOn d (knotWindow z i.val (d+2)) (a j))

end
end Moments.Splines
