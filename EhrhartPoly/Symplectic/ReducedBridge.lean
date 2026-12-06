import EhrhartPoly.Symplectic.PatternsAndShift
import EhrhartPoly.SpPort.ReducedPatterns

set_option autoImplicit false
namespace EhrhartPoly.Symplectic

/-- Paper cell (r+1,c+1) is precisely a reduced grid cell with doubled half-length. -/
theorem patternCell_freeCell_iff (m r c : ℕ) :
    PatternCell m ((r : ℤ)+1) ((c : ℤ)+1) ↔ BaileyKeating.FreeCell (2*m) r c := by
  unfold PatternCell rowWidth BaileyKeating.FreeCell
  by_cases h : 0 ≤ 2*(m : ℤ)-((r : ℤ)+1)
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega

/-- Zero-based natural encoding of integer data. -/
def encodeReduced (p : PatternData) : BaileyKeating.Grid :=
  fun r c => (p ((r : ℤ)+1) ((c : ℤ)+1)).toNat

/-- Decoding restores one-based coordinates and explicitly pads off-diamond entries. -/
def decodeReduced (m : ℕ) (y : BaileyKeating.Grid) : PatternData :=
  fun j i => if PatternCell m j i then (y (j-1).toNat (i-1).toNat : ℤ) else 0

theorem decodeReduced_outside (m : ℕ) (y : BaileyKeating.Grid) (j i : ℤ)
    (hc : ¬PatternCell m j i) : decodeReduced m y j i = 0 := by simp [decodeReduced, hc]

theorem decodeReduced_nat (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2*m) r c → y r c = 0) (r c : ℕ) :
    decodeReduced m y ((r : ℤ)+1) ((c : ℤ)+1) = (y r c : ℤ) := by
  by_cases hc : BaileyKeating.FreeCell (2*m) r c
  · simp [decodeReduced, (patternCell_freeCell_iff m r c).mpr hc]
  · simp [decodeReduced, (patternCell_freeCell_iff m r c).not.mpr hc, hp r c hc]

theorem encode_decodeReduced (m : ℕ) (y : BaileyKeating.Grid)
    (hp : ∀ r c, ¬BaileyKeating.FreeCell (2*m) r c → y r c = 0) :
    encodeReduced (decodeReduced m y) = y := by
  funext r c
  simp only [encodeReduced, decodeReduced_nat m y hp, Int.toNat_natCast]

theorem decode_encodeReduced (m : ℕ) (p : PatternData)
    (hp : ∀ j i, ¬PatternCell m j i → p j i = 0)
    (hn : ∀ j i, PatternCell m j i → 0 ≤ p j i) :
    decodeReduced m (encodeReduced p) = p := by
  funext j i
  by_cases hc : PatternCell m j i
  · have hj : (((j-1).toNat : ℕ) : ℤ)+1 = j := by have := hc.1; omega
    have hi : (((i-1).toNat : ℕ) : ℤ)+1 = i := by have := hc.2.2.1; omega
    simp only [decodeReduced, ite_eq_left hc, encodeReduced, hj, hi, Int.toNat_of_nonneg (hn j i hc)]
  · simp [decodeReduced, hc, hp j i hc]

private theorem native_nonneg (N k q : ℕ) (p : WeakPattern N k q) (j i : ℤ) : 0 ≤ p.val j i := by
  by_cases hc : PatternCell (k*q) j i
  · exact (p.bounds j i hc).1
  · rw [p.outside j i hc]

theorem encodeReduced_padding (N k q : ℕ) (p : WeakPattern N k q) (r c : ℕ)
    (hc : ¬BaileyKeating.FreeCell (2*(k*q)) r c) : encodeReduced p.val r c = 0 := by
  simp [encodeReduced, p.outside _ _ ((patternCell_freeCell_iff (k*q) r c).not.mpr hc)]

theorem encodeReduced_cast (N k q : ℕ) (p : WeakPattern N k q) (r c : ℕ) :
    (encodeReduced p.val r c : ℤ) = p.val ((r : ℤ)+1) ((c : ℤ)+1) :=
  Int.toNat_of_nonneg (native_nonneg N k q p _ _)

/-- Zero-based form of the two elementary half-pattern inequalities, on integer data. -/
def NatHalfInterlaces (m : ℕ) (p : PatternData) : Prop :=
  (∀ r c : ℕ, r+1 < 2*m → 2*c ≤ r →
    p ((r : ℤ)+1) ((c : ℤ)+1) ≤ p ((r : ℤ)+2) ((c : ℤ)+1)) ∧
  (∀ r c : ℕ, r+1 < 2*m → 2*(c+1) ≤ r+1 →
    p ((r : ℤ)+2) ((c : ℤ)+2) ≤ p ((r : ℤ)+1) ((c : ℤ)+1))

/-- The native four interlacings are exactly the port's alternating up/down edges. -/
theorem halfInterlaces_nat_iff (m : ℕ) (p : PatternData) :
    HalfInterlaces false m p ↔ NatHalfInterlaces m p := by
  constructor
  · intro h
    constructor
    · intro r c hr hc
      let t := r/2+1
      have ht : 1 ≤ t := by dsimp [t]; omega
      by_cases he : r%2=0
      · have htm : t ≤ m := by dsimp [t]; omega
        have hrow₁ : (r : ℤ)+1 = 2*t-1 := by dsimp [t]; omega
        have hrow₂ : (r : ℤ)+2 = 2*t := by dsimp [t]; omega
        rw [hrow₁,hrow₂]
        exact h.1 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)
      · have htm : t < m := by dsimp [t]; omega
        have hrow₁ : (r : ℤ)+1 = 2*t := by dsimp [t]; omega
        have hrow₂ : (r : ℤ)+2 = 2*t+1 := by dsimp [t]; omega
        rw [hrow₁,hrow₂]
        exact (h.2.2 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)).2
    · intro r c hr hc
      let t := r/2+1
      have ht : 1 ≤ t := by dsimp [t]; omega
      by_cases he : r%2=0
      · have htm : t ≤ m := by dsimp [t]; omega
        have hrow₁ : (r : ℤ)+1 = 2*t-1 := by dsimp [t]; omega
        have hrow₂ : (r : ℤ)+2 = 2*t := by dsimp [t]; omega
        rw [hrow₁,hrow₂]
        have hh : p (2*t) (((c : ℤ)+1)+1) ≤ p (2*t-1) ((c : ℤ)+1) :=
          h.2.1 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)
        convert hh using 1 <;> congr 1 <;> omega
      · have htm : t < m := by dsimp [t]; omega
        have hrow₁ : (r : ℤ)+1 = 2*t := by dsimp [t]; omega
        have hrow₂ : (r : ℤ)+2 = 2*t+1 := by dsimp [t]; omega
        rw [hrow₁,hrow₂]
        have hh : p (2*t+1) (((c : ℤ)+1)+1) ≤ p (2*t) ((c : ℤ)+1) :=
          (h.2.2 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)).1
        convert hh using 1 <;> congr 1 <;> omega
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t ht htm i hi hit
      have hh := h.1 (2*t-2) (i-1).toNat (by omega) (by omega)
      change p (2*t-1) i ≤ p (2*t) i
      convert hh using 1 <;> congr 1 <;> omega
    · intro t ht htm i hi hit
      have hh := h.2 (2*t-2) (i-1).toNat (by omega) (by omega)
      change p (2*t) (i+1) ≤ p (2*t-1) i
      convert hh using 1 <;> congr 1 <;> omega
    · intro t ht htm i hi hit
      constructor
      · have hh := h.2 (2*t-1) (i-1).toNat (by omega) (by omega)
        change p (2*t+1) (i+1) ≤ p (2*t) i
        convert hh using 1 <;> congr 1 <;> omega
      · have hh := h.1 (2*t-1) (i-1).toNat (by omega) (by omega)
        change p (2*t) i ≤ p (2*t+1) i
        convert hh using 1 <;> congr 1 <;> omega

theorem encodeReduced_valid (N k q : ℕ) (p : WeakPattern N k q) :
    BaileyKeating.ReducedPattern (2*(k*q)) N (encodeReduced p.val) := by
  have hf := (halfInterlaces_nat_iff (k*q) p.val).mp p.forward
  have hr := (halfInterlaces_nat_iff (k*q) (mirrorData (k*q) p.val)).mp p.reverse
  refine ⟨encodeReduced_padding N k q p, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    by_cases hc : BaileyKeating.FreeCell (2*(k*q)) r c
    · have hb := (p.bounds _ _ ((patternCell_freeCell_iff (k*q) r c).mpr hc)).2
      simp only [patternLE, Bool.false_eq_true, ite_false] at hb
      have he := encodeReduced_cast N k q p r c
      rw [← he] at hb
      exact_mod_cast hb
    · rw [encodeReduced_padding N k q p r c hc]
      exact Nat.zero_le _
  · intro r c hrow hcol
    have hh := hf.1 r c hrow hcol
    have he : (encodeReduced p.val r c : ℤ) ≤ (encodeReduced p.val (r+1) c : ℤ) := by
      rw [encodeReduced_cast, encodeReduced_cast]
      convert hh using 1 <;> congr 1 <;> omega
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hf.2 r c hrow hcol
    have he : (encodeReduced p.val (r+1) (c+1) : ℤ) ≤ (encodeReduced p.val r c : ℤ) := by
      rw [encodeReduced_cast, encodeReduced_cast]
      convert hh using 1 <;> congr 1 <;> omega
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hr.1 r c hrow hcol
    have he : (encodeReduced p.val (BaileyKeating.mirror (2*(k*q)) r) c : ℤ) ≤
        (encodeReduced p.val (BaileyKeating.mirror (2*(k*q)) (r+1)) c : ℤ) := by
      rw [encodeReduced_cast, encodeReduced_cast]
      dsimp [mirrorData] at hh
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hr.2 r c hrow hcol
    have he : (encodeReduced p.val (BaileyKeating.mirror (2*(k*q)) (r+1)) (c+1) : ℤ) ≤
        (encodeReduced p.val (BaileyKeating.mirror (2*(k*q)) r) c : ℤ) := by
      rw [encodeReduced_cast, encodeReduced_cast]
      dsimp [mirrorData] at hh
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    exact_mod_cast he

theorem decodeReduced_halves (m N : ℕ) (y : BaileyKeating.Grid)
    (h : BaileyKeating.ReducedPattern (2*m) N y) :
    HalfInterlaces false m (decodeReduced m y) ∧
      HalfInterlaces false m (mirrorData m (decodeReduced m y)) := by
  constructor
  · apply (halfInterlaces_nat_iff m _).mpr
    constructor
    · intro r c hrow hcol
      have hh : (y r c : ℤ) ≤ (y (r+1) c : ℤ) := by exact_mod_cast h.lower_up r c hrow hcol
      rw [← decodeReduced_nat m y h.padding r c, ← decodeReduced_nat m y h.padding (r+1) c] at hh
      convert hh using 1 <;> congr 1 <;> omega
    · intro r c hrow hcol
      have hh : (y (r+1) (c+1) : ℤ) ≤ (y r c : ℤ) := by exact_mod_cast h.lower_down r c hrow hcol
      rw [← decodeReduced_nat m y h.padding (r+1) (c+1), ← decodeReduced_nat m y h.padding r c] at hh
      convert hh using 1 <;> congr 1 <;> omega
  · apply (halfInterlaces_nat_iff m _).mpr
    constructor
    · intro r c hrow hcol
      have hh : (y (BaileyKeating.mirror (2*m) r) c : ℤ) ≤
          (y (BaileyKeating.mirror (2*m) (r+1)) c : ℤ) := by exact_mod_cast h.upper_up r c hrow hcol
      rw [← decodeReduced_nat m y h.padding (BaileyKeating.mirror (2*m) r) c,
        ← decodeReduced_nat m y h.padding (BaileyKeating.mirror (2*m) (r+1)) c] at hh
      dsimp [mirrorData]
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    · intro r c hrow hcol
      have hh : (y (BaileyKeating.mirror (2*m) (r+1)) (c+1) : ℤ) ≤
          (y (BaileyKeating.mirror (2*m) r) c : ℤ) := by exact_mod_cast h.upper_down r c hrow hcol
      rw [← decodeReduced_nat m y h.padding (BaileyKeating.mirror (2*m) (r+1)) (c+1),
        ← decodeReduced_nat m y h.padding (BaileyKeating.mirror (2*m) r) c] at hh
      dsimp [mirrorData]
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega

/-- Reconstructed grid data satisfies every native condition when native balance is retained. -/
def reducedToWeakPattern (N k q : ℕ) (y : BaileyKeating.Grid)
    (hy : BaileyKeating.ReducedPattern (2*(k*q)) N y)
    (hb : Balanced k q (decodeReduced (k*q) y)) : WeakPattern N k q where
  val := decodeReduced (k*q) y
  outside j i hc := decodeReduced_outside (k*q) y j i hc
  bounds j i hc := by
    change 0 ≤ decodeReduced (k*q) y j i ∧ decodeReduced (k*q) y j i ≤ (N : ℤ)
    simp only [decodeReduced, ite_eq_left hc]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hy.bound (j-1).toNat (i-1).toNat⟩
  forward := (decodeReduced_halves (k*q) N y hy).1
  reverse := (decodeReduced_halves (k*q) N y hy).2
  balance := hb

/-- Coordinate-only equivalence with the port's reduced shape and the new source balance.
No old PrintedConstraints identification is included in this statement. -/
def weakPatternReducedEquiv (N k q : ℕ) :
    WeakPattern N k q ≃ {y : BaileyKeating.Grid //
      BaileyKeating.ReducedPattern (2*(k*q)) N y ∧ Balanced k q (decodeReduced (k*q) y)} where
  toFun p := ⟨encodeReduced p.val, encodeReduced_valid N k q p, by
    rw [decode_encodeReduced (k*q) p.val p.outside (fun j i _ => native_nonneg N k q p j i)]
    exact p.balance⟩
  invFun y := reducedToWeakPattern N k q y.val y.property.1 y.property.2
  left_inv p := by
    apply SourcePattern.ext
    exact decode_encodeReduced (k*q) p.val p.outside (fun j i _ => native_nonneg N k q p j i)
  right_inv y := by
    apply Subtype.ext
    exact encode_decodeReduced (k*q) y.val y.property.1.padding

end EhrhartPoly.Symplectic
