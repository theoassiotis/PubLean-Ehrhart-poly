import Moments.FiniteKnotSplines

namespace Moments.Splines
open Finset
noncomputable section

/-- Consecutive top-row positions, using zero-based indices. -/
def windowIndices (n i p : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => i≤j.val ∧ j.val < i+p)

def knotWindow {n : ℕ} (z : Fin n → ℝ) (i p : ℕ) : Finset ℝ :=
  (windowIndices n i p).image z

 theorem mem_windowIndices {n i p : ℕ} (j : Fin n) :
    j∈windowIndices n i p ↔ i≤j.val ∧ j.val < i+p := by simp [windowIndices]

 theorem card_windowIndices (n i p : ℕ) (h : i+p≤n) : (windowIndices n i p).card=p := by
  have he : (univ : Finset (Fin p)).card=(windowIndices n i p).card := by
    apply card_bij (fun j _ => (⟨i+j.val,by have := j.isLt; omega⟩ : Fin n))
    · intro j hj
      rw [mem_windowIndices]
      have := j.isLt
      change i ≤ i+j.val ∧ i+j.val < i+p
      constructor <;> omega
    · intro j hj k hk he
      apply Fin.ext
      have hh := congrArg Fin.val he
      change i+j.val=i+k.val at hh
      omega
    · intro j hj
      rw [mem_windowIndices] at hj
      refine ⟨⟨j.val-i,by omega⟩,mem_univ _,?_⟩
      apply Fin.ext
      change i+(j.val-i)=j.val
      omega
  exact he.symm.trans (by simp)

 theorem card_knotWindow {n : ℕ} (z : Fin n → ℝ) (hz : Function.Injective z)
    (i p : ℕ) (h : i+p≤n) : (knotWindow z i p).card=p := by
  rw [knotWindow,card_image_of_injective _ hz,card_windowIndices n i p h]

 theorem knotWindow_eq_image {n : ℕ} (z : Fin n → ℝ) (i p : ℕ) (h : i+p≤n) :
    knotWindow z i p=univ.image (fun j : Fin p => z ⟨i+j.val,by have := j.isLt; omega⟩) := by
  ext a
  simp only [knotWindow,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [mem_windowIndices] at hj
    refine ⟨⟨j.val-i,by omega⟩,?_⟩
    apply congrArg z
    apply Fin.ext
    change i+(j.val-i)=j.val
    omega
  · rintro ⟨j,rfl⟩
    refine ⟨⟨i+j.val,by have := j.isLt; omega⟩,?_,rfl⟩
    rw [mem_windowIndices]
    have := j.isLt
    change i ≤ i+j.val ∧ i+j.val < i+p
    constructor <;> omega

 theorem windowIndices_erase_first (n i p : ℕ) (h : i+(p+1)≤n) :
    (windowIndices n i (p+1)).erase ⟨i,by omega⟩=windowIndices n (i+1) p := by
  ext j
  simp only [mem_erase,mem_windowIndices,Fin.mk.injEq]
  constructor
  · rintro ⟨hne,hlo,hhi⟩
    have hv : j.val≠i := fun he => hne (Fin.ext he)
    constructor <;> omega
  · rintro ⟨hlo,hhi⟩
    refine ⟨?_,by omega,by omega⟩
    intro he
    have hh := congrArg Fin.val he
    change j.val=i at hh
    omega

 theorem windowIndices_erase_last (n i p : ℕ) (h : i+(p+1)≤n) :
    (windowIndices n i (p+1)).erase ⟨i+p,by omega⟩=windowIndices n i p := by
  ext j
  simp only [mem_erase,mem_windowIndices,Fin.mk.injEq]
  constructor
  · rintro ⟨hne,hlo,hhi⟩
    have hv : j.val≠i+p := fun he => hne (Fin.ext he)
    constructor <;> omega
  · rintro ⟨hlo,hhi⟩
    refine ⟨?_,hlo,by omega⟩
    intro he
    have hh := congrArg Fin.val he
    change j.val=i+p at hh
    omega

 theorem knotWindow_erase_first {n : ℕ} (z : Fin n → ℝ) (hz : Function.Injective z)
    (i p : ℕ) (h : i+(p+1)≤n) :
    (knotWindow z i (p+1)).erase (z ⟨i,by omega⟩)=knotWindow z (i+1) p := by
  unfold knotWindow
  rw [← image_erase hz,windowIndices_erase_first n i p h]

 theorem knotWindow_erase_last {n : ℕ} (z : Fin n → ℝ) (hz : Function.Injective z)
    (i p : ℕ) (h : i+(p+1)≤n) :
    (knotWindow z i (p+1)).erase (z ⟨i+p,by omega⟩)=knotWindow z i p := by
  unfold knotWindow
  rw [← image_erase hz,windowIndices_erase_last n i p h]

theorem knotWindow_two {q : ℕ} (z : Fin q → ℝ) (i : ℕ) (h : i+2≤q) :
    knotWindow z i 2={z ⟨i,by omega⟩,z ⟨i+1,by omega⟩} := by
  ext a
  simp only [knotWindow,mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [mem_windowIndices] at hj
    have he : j.val=i ∨ j.val=i+1 := by omega
    rcases he with he|he
    · exact Or.inl (congrArg z (Fin.ext he))
    · exact Or.inr (congrArg z (Fin.ext he))
  · intro ha
    rcases ha with ha|ha
    · exact ⟨⟨i,by omega⟩,(mem_windowIndices _).mpr ⟨le_refl _,by change i < i+2; omega⟩,ha.symm⟩
    · exact ⟨⟨i+1,by omega⟩,(mem_windowIndices _).mpr ⟨by change i ≤ i+1; omega,by change i+1< i+2; omega⟩,ha.symm⟩

/-- The exact cumulative-integral recurrence for consecutive normalized
B-splines, including its endpoint-width and degree factors. -/
theorem knotWindow_cdf_difference {n : ℕ} (z : Fin n → ℝ) (hz : StrictMono z)
    (i d : ℕ) (h : i+(d+3)≤n) (t : ℝ) :
    (∫ x : ℝ in Set.Iic t,splineOn d (knotWindow z i (d+2)) x) -
      (∫ x : ℝ in Set.Iic t,splineOn d (knotWindow z (i+1) (d+2)) x) =
      (z ⟨i+(d+2),by omega⟩-z ⟨i,by omega⟩)/(d+2:ℝ)*
        splineOn (d+1) (knotWindow z i (d+3)) t := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+(d+2),by omega⟩
  have ha : z a∈knotWindow z i (d+3) := by
    exact mem_image.mpr ⟨a, (mem_windowIndices a).mpr ⟨by rfl,by dsimp [a]; omega⟩,rfl⟩
  have hb : z b∈knotWindow z i (d+3) := by
    exact mem_image.mpr ⟨b, (mem_windowIndices b).mpr ⟨by dsimp [b]; omega,by dsimp [b]; omega⟩,rfl⟩
  have hab : z a≠z b := by
    apply hz.injective.ne
    intro he
    have hh := congrArg Fin.val he
    change i=i+(d+2) at hh
    omega
  have ht := tailOn_difference (d+1) (knotWindow z i (d+3)) ha hb hab t
  rw [knotWindow_erase_first z hz.injective i (d+2) h,
    knotWindow_erase_last z hz.injective i (d+2) h] at ht
  rw [integral_splineOn_Iic d _ (card_knotWindow z hz.injective i (d+2) (by omega)),
    integral_splineOn_Iic d _ (card_knotWindow z hz.injective (i+1) (d+2) (by omega))]
  dsimp [a,b] at ht
  push_cast at ht
  convert ht using 1 <;> ring

end
end Moments.Splines
