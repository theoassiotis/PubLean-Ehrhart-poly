import Moments.Diagonals

namespace Moments
namespace Lattice
open Finset

/-- The direct inequalities on a finite square, over an arbitrary ordered scalar type. -/
def Shape {R : Type*} [Zero R] [LE R] {m : ℤ} (N : R) (x : Cell m → R) : Prop :=
  (∀ q, 0 ≤ x q ∧ x q ≤ N) ∧
  (∀ q r, (q.2:ℤ) = (r.2:ℤ) → (q.1:ℤ)+1 = (r.1:ℤ) → x q ≤ x r) ∧
  (∀ q r, (q.1:ℤ) = (r.1:ℤ) → (q.2:ℤ)+1 = (r.2:ℤ) → x r ≤ x q)

/-- Zero outside the one-based square; this is the original storage convention. -/
def zeroExtend {R : Type*} [Zero R] {m : ℤ} (x : Cell m → R) (i j : ℤ) : R :=
  if h : Square m i j then
    x (⟨i, mem_Icc.mpr ⟨h.1,h.2.1⟩⟩, ⟨j, mem_Icc.mpr ⟨h.2.2.1,h.2.2.2⟩⟩)
  else 0

@[simp] theorem zeroExtend_cell {R : Type*} [Zero R] {m : ℤ} (x : Cell m → R) (q : Cell m) :
    zeroExtend x q.1 q.2 = x q := by
  have h1 := mem_Icc.mp q.1.property
  have h2 := mem_Icc.mp q.2.property
  simp only [zeroExtend, dif_pos (show Square m q.1 q.2 from ⟨h1.1,h1.2,h2.1,h2.2⟩)]

 theorem box_shape {m N : ℤ} (x : Box m N) : Shape N (fun q : Cell m => x.val q.1 q.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have h1 := mem_Icc.mp q.1.property
    have h2 := mem_Icc.mp q.2.property
    exact x.bounds _ _ ⟨h1.1,h1.2,h2.1,h2.2⟩
  · intro q r hj hi
    have h1 := mem_Icc.mp q.1.property
    have h2 := mem_Icc.mp q.2.property
    have hr := mem_Icc.mp r.1.property
    have h := x.rows q.1 q.2 h1.1 (by omega) h2.1 h2.2
    simpa only [hi, hj] using h
  · intro q r hi hj
    have h1 := mem_Icc.mp q.1.property
    have h2 := mem_Icc.mp q.2.property
    have hr := mem_Icc.mp r.2.property
    have h := x.cols q.1 q.2 h1.1 h1.2 h2.1 (by omega)
    simpa only [hi, hj] using h

 def shapeBox {m N : ℤ} (x : Cell m → ℤ) (h : Shape N x) : Box m N where
  val := zeroExtend x
  outside := by intro i j hn; exact dif_neg hn
  bounds := by
    intro i j hs
    let q : Cell m := (⟨i, mem_Icc.mpr ⟨hs.1,hs.2.1⟩⟩,
      ⟨j, mem_Icc.mpr ⟨hs.2.2.1,hs.2.2.2⟩⟩)
    exact (zeroExtend_cell x q) ▸ h.1 q
  rows := by
    intro i j hi him hj hjm
    let q : Cell m := (⟨i, mem_Icc.mpr ⟨hi, by omega⟩⟩, ⟨j, mem_Icc.mpr ⟨hj,hjm⟩⟩)
    let r : Cell m := (⟨i+1, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ⟨j, mem_Icc.mpr ⟨hj,hjm⟩⟩)
    have he := h.2.1 q r rfl rfl
    simpa only [← zeroExtend_cell x q, ← zeroExtend_cell x r] using he
  cols := by
    intro i j hi him hj hjm
    let q : Cell m := (⟨i, mem_Icc.mpr ⟨hi,him⟩⟩, ⟨j, mem_Icc.mpr ⟨hj, by omega⟩⟩)
    let r : Cell m := (⟨i, mem_Icc.mpr ⟨hi,him⟩⟩, ⟨j+1, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have he := h.2.2 q r rfl rfl
    simpa only [← zeroExtend_cell x q, ← zeroExtend_cell x r] using he

 theorem zeroExtend_box {m N : ℤ} (x : Box m N) :
    zeroExtend (fun q : Cell m => x.val q.1 q.2) = x.val := by
  funext i j
  by_cases h : Square m i j
  · simp [zeroExtend, h]
  · simp [zeroExtend, h, x.outside i j h]

/-- Required diagonal mass at N=1. -/
def weight (k β : ℕ) (s : Diagonal k) : ℤ := (min (s.val+1) (k-(s.val+1))*β : ℕ)

 theorem array_fibres {N k β : ℕ} (hβ : 0 < β) (x : Arrays N k β) (s : Diagonal k) :
    (paperSystem k β hβ).fibreSum (fun q => x.val.val q.1 q.2) s = weight k β s * N := by
  have hs := diagonal_range s
  have hb : (0:ℤ) ≤ β := by positivity
  by_cases h : 2*(s.val+1) ≤ k
  · have hh : s.val+1 ≤ k/2 := by omega
    have ht : level β s ≤ (k:ℤ)*β := by
      have hz : 2*((s.val:ℤ)+1) ≤ k := by exact_mod_cast h
      dsimp [level]; nlinarith
    rw [fibre_northwest hβ _ s ht]
    have hx := (x.property (s.val+1) hs.1 hh).1
    have hm : min (s.val+1) (k-(s.val+1)) = s.val+1 := by omega
    simpa [level, weight, hm, Nat.cast_mul, Nat.cast_add, mul_assoc] using hx
  · have hl : 1 ≤ k-(s.val+1) := by omega
    have hh : k-(s.val+1) ≤ k/2 := by omega
    have hjk : s.val+1 ≤ k := by omega
    have ht : (k:ℤ)*β ≤ level β s := by
      have hz : (k:ℤ) ≤ 2*((s.val:ℤ)+1) := by exact_mod_cast (show k ≤ 2*(s.val+1) by omega)
      dsimp [level]; nlinarith
    rw [fibre_southeast hβ _ s ht]
    have hx := (x.property (k-(s.val+1)) hl hh).2
    have hm : min (s.val+1) (k-(s.val+1)) = k-(s.val+1) := by omega
    have he : 2*((k:ℤ)*β)-level β s = 2*((k-(s.val+1):ℕ):ℤ)*β := by
      rw [Nat.cast_sub hjk]
      push_cast
      dsimp [level]
      ring
    rw [he]
    simpa [weight, hm, Nat.cast_mul, mul_assoc] using hx

 theorem fibres_array {N k β : ℕ} (hβ : 0 < β) (x : Box ((k:ℤ)*β) N)
    (hx : ∀ s, (paperSystem k β hβ).fibreSum (fun q => x.val q.1 q.2) s = weight k β s*N) :
    ∀ l : ℕ, 1 ≤ l → l ≤ k/2 →
      northwest x.val (2*l*β) = (l*β*N : ℕ) ∧
      southeast ((k:ℤ)*β) x.val (2*l*β) = (l*β*N : ℕ) := by
  intro l hl hlk
  have h2l : 2*l ≤ k := by omega
  have hlk' : l ≤ k := by omega
  let s : Diagonal k := ⟨l-1, by omega⟩
  let t : Diagonal k := ⟨k-l-1, by omega⟩
  have hs : s.val+1 = l := by dsimp [s]; omega
  have ht : t.val+1 = k-l := by dsimp [t]; omega
  have hsz : (s.val:ℤ)+1 = l := by exact_mod_cast hs
  have htz : (t.val:ℤ)+1 = (k-l:ℕ) := by exact_mod_cast ht
  have hls : level β s = 2*(l:ℤ)*β := by simp only [level, hsz]
  have hlt : level β t = 2*((k-l:ℕ):ℤ)*β := by simp only [level, htz]
  have hb : (0:ℤ) ≤ β := by positivity
  have hhalf : 2*(l:ℤ) ≤ k := by exact_mod_cast h2l
  have hbs : level β s ≤ (k:ℤ)*β := by rw [hls]; nlinarith
  have hbt : (k:ℤ)*β ≤ level β t := by rw [hlt, Nat.cast_sub hlk']; nlinarith
  have hxs := hx s
  have hxt := hx t
  rw [fibre_northwest hβ x.val s hbs, hls] at hxs
  rw [fibre_southeast hβ x.val t hbt, hlt, Nat.cast_sub hlk'] at hxt
  have he : 2*((k:ℤ)*β)-2*((k:ℤ)-l)*β = 2*l*β := by ring
  rw [he] at hxt
  have hms : min (s.val+1) (k-(s.val+1)) = l := by rw [hs]; omega
  have hmt : min (t.val+1) (k-(t.val+1)) = l := by rw [ht]; omega
  constructor
  · simpa only [weight, hms, Nat.cast_mul] using hxs
  · simpa only [weight, hmt, Nat.cast_mul] using hxt

/-- Reduced integer vectors with the paper's reconstructed bounds and inequalities. -/
def IntegerRegion (N k β : ℕ) (hβ : 0 < β) :=
  {v : Free k β hβ → ℤ // Shape (N:ℤ)
    ((paperSystem k β hβ).fill (fun s => weight k β s*N) v)}

/-- The exact integral coordinate-elimination step in equation (6). -/
noncomputable def arrayReducedEquiv (N k β : ℕ) (hβ : 0 < β) :
    Arrays N k β ≃ IntegerRegion N k β hβ where
  toFun x := ⟨fun i => x.val.val i.val.1 i.val.2, by
    have he := (paperSystem k β hβ).fill_restrict (fun s => weight k β s*N)
      (fun q => x.val.val q.1 q.2) (array_fibres hβ x)
    rw [he]
    exact box_shape x.val⟩
  invFun v := by
    let z := (paperSystem k β hβ).fill (fun s => weight k β s*N) v.val
    let b := shapeBox z v.property
    refine ⟨b, fibres_array hβ b ?_⟩
    intro s
    change (paperSystem k β hβ).fibreSum (fun q => zeroExtend z q.1 q.2) s = _
    simp only [zeroExtend_cell]
    exact (paperSystem k β hβ).fibreSum_fill _ _ s
  left_inv x := by
    apply Subtype.ext
    apply Box.ext
    change zeroExtend ((paperSystem k β hβ).fill _ _) = x.val.val
    rw [(paperSystem k β hβ).fill_restrict _ _ (array_fibres hβ x)]
    exact zeroExtend_box x.val
  right_inv v := by
    apply Subtype.ext
    funext i
    change zeroExtend ((paperSystem k β hβ).fill _ v.val) i.val.1 i.val.2 = v.val i
    rw [zeroExtend_cell]
    exact (paperSystem k β hβ).fill_free _ _ i

instance (N k β : ℕ) (hβ : 0 < β) : Finite (IntegerRegion N k β hβ) :=
  Finite.of_injective (arrayReducedEquiv N k β hβ).symm
    (arrayReducedEquiv N k β hβ).symm.injective

 theorem reduced_count (N k β : ℕ) (hβ : 0 < β) :
    Nat.card (GT N k β) = Nat.card (IntegerRegion N k β hβ) := by
  rw [natCard_eq]
  exact Nat.card_congr (arrayReducedEquiv N k β hβ)

end Lattice
end Moments
