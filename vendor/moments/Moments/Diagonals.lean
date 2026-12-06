import Moments.LinearConstraints

namespace Moments
namespace Lattice
open Finset

/-- One-based square coordinates, retaining the paper's column/row convention. -/
abbrev Cell (m : ℤ) := ↥(Icc (1:ℤ) m) × ↥(Icc (1:ℤ) m)

/-- The k-1 distinct constrained diagonals, ordered from northwest to southeast.
The index `s : Fin (k-1)` represents the paper-independent integer j=s+1. -/
abbrev Diagonal (k : ℕ) := Fin (k-1)

def level (β : ℕ) {k : ℕ} (s : Diagonal k) : ℤ := 2*((s.val:ℤ)+1)*β

theorem diagonal_range {k : ℕ} (s : Diagonal k) : 1 ≤ s.val+1 ∧ s.val+1 < k := by
  have := s.isLt
  omega

 theorem level_injective {k β : ℕ} (hβ : 0 < β) :
    Function.Injective (@level β k) := by
  intro s t h
  apply Fin.ext
  have hb : (0:ℤ) < β := by exact_mod_cast hβ
  have he : (s.val:ℤ) = t.val := by dsimp [level] at h; nlinarith
  exact_mod_cast he

 theorem level_bounds {k β : ℕ} (hβ : 0 < β) (s : Diagonal k) :
    1 ≤ level β s ∧ level β s ≤ 2*((k:ℤ)*β)-1 := by
  have hs := diagonal_range s
  have hs' : (s.val:ℤ)+1 ≤ (k:ℤ)-1 := by
    have : (s.val:ℤ)+1 < (k:ℤ) := by exact_mod_cast hs.2
    omega
  have hb : (1:ℤ) ≤ β := by exact_mod_cast hβ
  have hz : (0:ℤ) ≤ s.val := by positivity
  dsimp [level]
  constructor <;> nlinarith

/-- Northwest endpoint of a diagonal; at the middle it is `(1,m)`. -/
def pivot (k β : ℕ) (hβ : 0 < β) (s : Diagonal k) : Cell ((k:ℤ)*β) := by
  let t := level β s
  have ht := level_bounds hβ s
  by_cases h : t ≤ (k:ℤ)*β
  · exact (⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨t, mem_Icc.mpr ⟨ht.1, h⟩⟩)
  · exact (⟨t-(k:ℤ)*β+1, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨(k:ℤ)*β, mem_Icc.mpr ⟨by omega, by omega⟩⟩)

@[simp] theorem pivot_degree (k β : ℕ) (hβ : 0 < β) (s : Diagonal k) :
    ((pivot k β hβ s).1:ℤ) + ((pivot k β hβ s).2:ℤ) = level β s+1 := by
  unfold pivot
  dsimp only
  split_ifs <;> dsimp <;> omega

noncomputable def label (k β : ℕ) (q : Cell ((k:ℤ)*β)) : Option (Diagonal k) := by
  classical
  exact if h : ∃ s : Diagonal k, (q.1:ℤ)+(q.2:ℤ) = level β s+1
    then some h.choose else none

 theorem label_eq_some {k β : ℕ} (hβ : 0 < β) (q : Cell ((k:ℤ)*β))
    (s : Diagonal k) : label k β q = some s ↔ (q.1:ℤ)+(q.2:ℤ) = level β s+1 := by
  classical
  unfold label
  split_ifs with h
  · constructor
    · intro he
      have hc := h.choose_spec
      simpa only [Option.some.inj he] using hc
    · intro he
      have hs : h.choose = s := level_injective hβ (by linarith [h.choose_spec])
      rw [hs]
  · constructor
    · simp
    · intro he; exact (h ⟨s, he⟩).elim

/-- One unit-coefficient equation per distinct diagonal. -/
noncomputable def paperSystem (k β : ℕ) (hβ : 0 < β) :
    Elimination.System (Cell ((k:ℤ)*β)) (Diagonal k) where
  label := label k β
  pivot := pivot k β hβ
  label_pivot s := (label_eq_some hβ _ s).mpr (pivot_degree k β hβ s)

/-- This is the paper's S_(k,β): the square with the designated diagonal endpoints removed. -/
abbrev Free (k β : ℕ) (hβ : 0 < β) := (paperSystem k β hβ).Free

 theorem card_cell (m : ℕ) : Fintype.card (Cell m) = m^2 := by
  simp [Cell, Fintype.card_prod, Int.card_Icc, pow_two]

 theorem dimension (k β : ℕ) (hβ : 0 < β) :
    Fintype.card (Free k β hβ) = (k*β)^2-(k-1) := by
  rw [Elimination.System.card_free]
  have hc : Fintype.card (Cell ((k:ℤ)*β)) = (k*β)^2 := by
    simpa only [Nat.cast_mul] using card_cell (k*β)
  rw [hc]
  simp [Diagonal]

 theorem fibre_northwest {k β : ℕ} (hβ : 0 < β) (x : Data) (s : Diagonal k)
    (ht : level β s ≤ (k:ℤ)*β) :
    (paperSystem k β hβ).fibreSum (fun q => x q.1 q.2) s = northwest x (level β s) := by
  classical
  let S := paperSystem k β hβ
  have hmem (q : Cell ((k:ℤ)*β)) : q ∈ S.fibre s ↔ (q.1:ℤ)+(q.2:ℤ) = level β s+1 :=
    (S.mem_fibre q s).trans (label_eq_some hβ q s)
  unfold Elimination.System.fibreSum northwest
  apply sum_bij (fun q _ => (q.1:ℤ))
  · intro q hq
    have he := (hmem q).mp hq
    have h1 := mem_Icc.mp q.1.property
    have h2 := mem_Icc.mp q.2.property
    exact mem_Icc.mpr ⟨h1.1, by omega⟩
  · intro q hq r hr he
    apply Prod.ext
    · exact Subtype.ext he
    · apply Subtype.ext
      have hq' := (hmem q).mp hq
      have hr' := (hmem r).mp hr
      omega
  · intro i hi
    have hi' := mem_Icc.mp hi
    let q : Cell ((k:ℤ)*β) := (⟨i, mem_Icc.mpr ⟨hi'.1, by omega⟩⟩,
      ⟨level β s-i+1, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    exact ⟨q, (hmem q).mpr (by dsimp [q]; omega), rfl⟩
  · intro q hq
    have he := (hmem q).mp hq
    congr 1
    omega

 theorem fibre_southeast {k β : ℕ} (hβ : 0 < β) (x : Data) (s : Diagonal k)
    (ht : (k:ℤ)*β ≤ level β s) :
    (paperSystem k β hβ).fibreSum (fun q => x q.1 q.2) s =
      southeast ((k:ℤ)*β) x (2*((k:ℤ)*β)-level β s) := by
  classical
  let S := paperSystem k β hβ
  have hmem (q : Cell ((k:ℤ)*β)) : q ∈ S.fibre s ↔ (q.1:ℤ)+(q.2:ℤ) = level β s+1 :=
    (S.mem_fibre q s).trans (label_eq_some hβ q s)
  unfold Elimination.System.fibreSum southeast
  apply sum_bij (fun q _ => (q.1:ℤ)-level β s+(k:ℤ)*β)
  · intro q hq
    have he := (hmem q).mp hq
    have h1 := mem_Icc.mp q.1.property
    have h2 := mem_Icc.mp q.2.property
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro q hq r hr he
    apply Prod.ext
    · apply Subtype.ext; omega
    · apply Subtype.ext
      have hq' := (hmem q).mp hq
      have hr' := (hmem r).mp hr
      omega
  · intro i hi
    have hi' := mem_Icc.mp hi
    let q : Cell ((k:ℤ)*β) :=
      (⟨level β s-(k:ℤ)*β+i, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
       ⟨(k:ℤ)*β-i+1, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    exact ⟨q, (hmem q).mpr (by dsimp [q]; omega), by dsimp [q]; omega⟩
  · intro q hq
    have he := (hmem q).mp hq
    congr 1 <;> omega

end Lattice
end Moments
