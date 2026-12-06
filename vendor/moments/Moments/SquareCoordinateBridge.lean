import Moments.PyramidGeometry

namespace Moments.Pyramid
open Finset
noncomputable section

/-- Zero-based Fin positions correspond to the paper's one-based integer positions. -/
def indexEquiv (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) : Fin m ≃ ↥(Finset.Icc (1:ℤ) M) where
  toFun i := ⟨(i.val:ℤ)+1,by
    rw [mem_Icc]
    have hi := i.isLt
    constructor <;> omega⟩
  invFun i := ⟨(i.val-1).toNat,by
    have hi := mem_Icc.mp i.property
    omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    have hi := mem_Icc.mp i.property
    change (((i.val-1).toNat:ℕ):ℤ)+1=i.val
    omega

@[simp] theorem indexEquiv_val (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) (i : Fin m) :
    ((indexEquiv m M hM i : ↥(Finset.Icc (1:ℤ) M)) : ℤ)=(i.val:ℤ)+1 := rfl

/-- A coordinate permutation from the finite square to the original paper square. -/
def oldSquareEquiv (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) : SquareCell m ≃ Lattice.Cell M :=
  Equiv.prodCongr (indexEquiv m M hM) (indexEquiv m M hM)

/-- The exact original square inequalities, with the column/row directions
preserved under the shift of position indices. -/
theorem squareShape_iff_original (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) (x : Lattice.Cell M → ℝ) :
    SquareShape (fun p => x (oldSquareEquiv m M hM p)) ↔ Lattice.Shape (1:ℝ) x := by
  let e := oldSquareEquiv m M hM
  constructor
  · intro hx
    refine ⟨?_,?_,?_⟩
    · intro q
      obtain ⟨p,rfl⟩ := e.surjective q
      exact hx.1 p
    · intro q t hj hi
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective q
      obtain ⟨⟨i',j'⟩,rfl⟩ := e.surjective t
      change (j.val:ℤ)+1=(j'.val:ℤ)+1 at hj
      change ((i.val:ℤ)+1)+1=(i'.val:ℤ)+1 at hi
      have hjj : j=j' := Fin.ext (by omega)
      subst j'
      exact hx.2.1 i i' j (by omega)
    · intro q t hi hj
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective q
      obtain ⟨⟨i',j'⟩,rfl⟩ := e.surjective t
      change (i.val:ℤ)+1=(i'.val:ℤ)+1 at hi
      change ((j.val:ℤ)+1)+1=(j'.val:ℤ)+1 at hj
      have hii : i=i' := Fin.ext (by omega)
      subst i'
      exact hx.2.2 i j j' (by omega)
  · intro hx
    refine ⟨fun p => hx.1 _,?_,?_⟩
    · intro i i' j hi
      apply hx.2.1 (e (i,j)) (e (i',j)) rfl
      change ((i.val:ℤ)+1)+1=(i'.val:ℤ)+1
      omega
    · intro i j j' hj
      apply hx.2.2 (e (i,j)) (e (i,j')) rfl
      change ((j.val:ℤ)+1)+1=(j'.val:ℤ)+1
      omega

/-- Compose the two literal coordinate permutations. -/
def paperSquareEquiv (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) : Cell m ≃ Lattice.Cell M :=
  (squareEquiv m).trans (oldSquareEquiv m M hM)

 theorem pyramidShape_iff_original (m : ℕ) (M : ℤ) (hM : M=(m:ℤ)) (x : Lattice.Cell M → ℝ) :
    Shape (fun p => x (paperSquareEquiv m M hM p)) ↔ Lattice.Shape (1:ℝ) x :=
  (shape_iff_squareShape (fun p => x (oldSquareEquiv m M hM p))).trans
    (squareShape_iff_original m M hM x)

end
end Moments.Pyramid
