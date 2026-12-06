import Moments.Basic

namespace Moments
open Finset

/-- Bounds and all forced entries follow from adjacent interlacing and the top row. -/
theorem Pattern.rigidity {m N : ℤ} (p : Pattern m N) (hN : 0 ≤ N)
    {r c : ℤ} (ht : Triangle m r c) :
    (0 ≤ p.val r c ∧ p.val r c ≤ N) ∧
    (c ≤ r-m → p.val r c = N) ∧ (m < c → p.val r c = 0) := by
  have aux : ∀ r, r ≤ 2*m → ∀ c, Triangle m r c →
      (0 ≤ p.val r c ∧ p.val r c ≤ N) ∧
      (c ≤ r-m → p.val r c = N) ∧ (m < c → p.val r c = 0) := by
    apply Int.leInductionDown
    · intro c hc
      rcases hc with ⟨hc, hcm, _⟩
      rw [p.top c hc hcm]
      split_ifs with h <;> constructor
      · exact ⟨hN, le_rfl⟩
      · constructor <;> intro hh <;> first | rfl | omega
      · exact ⟨le_rfl, hN⟩
      · constructor <;> intro hh <;> first | rfl | omega
    · intro r hr ih c hc
      rcases hc with ⟨hc, hcr, hrt⟩
      have h1 := ih c ⟨hc, by omega, hr⟩
      have h2 := ih (c+1) ⟨by omega, by omega, hr⟩
      have hi := p.interlace (r-1) c hc hcr (by omega)
      have he : r-1+1 = r := by omega
      rw [he] at hi
      refine ⟨⟨le_trans h2.1.1 hi.1, le_trans hi.2 h1.1.2⟩, ?_, ?_⟩
      · intro hh
        have hh2 := h2.2.1 (by omega)
        linarith
      · intro hh
        have hh1 := h1.2.2 hh
        linarith [h2.1.1]
  exact aux r ht.2.2 c ht

theorem restore_extract {m N : ℤ} (p : Pattern m N) (hN : 0 ≤ N) :
    restore m N (extract m p.val) = p.val := by
  funext r c
  by_cases ht : Triangle m r c
  · simp only [restore, if_pos ht]
    have hr := p.rigidity hN ht
    split_ifs with hn hz
    · exact (hr.2.1 hn).symm
    · exact (hr.2.2 hz).symm
    · rw [extract, if_pos (free_square ht hn hz)]
      congr 1 <;> omega
  · simp only [restore, if_neg ht, p.outside r c ht]

def Pattern.toBox {m N : ℤ} (p : Pattern m N) (hN : 0 ≤ N) : Box m N where
  val := extract m p.val
  outside := by intro i j h; exact if_neg h
  bounds := by
    intro i j h
    simpa only [extract, if_pos h] using (p.rigidity hN (free_triangle h)).1
  rows := by
    intro i j hi him hj hjm
    have hs : Square m i j := ⟨hi, by omega, hj, hjm⟩
    have hs' : Square m (i+1) j := ⟨by omega, by omega, hj, hjm⟩
    simp only [extract, if_pos hs, if_pos hs']
    have h := (p.interlace (2*m-i-j) (m-i) (by omega) (by omega) (by omega)).1
    convert h using 1; congr 1 <;> omega
  cols := by
    intro i j hi him hj hjm
    have hs : Square m i j := ⟨hi, him, hj, by omega⟩
    have hs' : Square m i (j+1) := ⟨hi, him, by omega, by omega⟩
    simp only [extract, if_pos hs, if_pos hs']
    have h := (p.interlace (2*m-i-j) (m-i+1) (by omega) (by omega) (by omega)).2
    convert h using 1; congr 1; omega

theorem restore_bounds {m N : ℤ} (x : Box m N) (hN : 0 ≤ N)
    {r c : ℤ} (ht : Triangle m r c) :
    0 ≤ restore m N x.val r c ∧ restore m N x.val r c ≤ N := by
  simp only [restore, if_pos ht]
  split_ifs with hn hz
  · exact ⟨hN, le_rfl⟩
  · exact ⟨le_rfl, hN⟩
  · exact x.bounds _ _ (free_square ht hn hz)

theorem restore_top {m N : ℤ} (x : Box m N)
    {c : ℤ} (hc : 1 ≤ c) (hcm : c ≤ 2*m) :
    restore m N x.val (2*m) c = if c ≤ m then N else 0 := by
  simp only [restore, if_pos (show Triangle m (2*m) c from ⟨hc, hcm, le_rfl⟩)]
  by_cases h : c ≤ m
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_pos (by omega), if_neg h]

theorem restore_interlace {m N : ℤ} (x : Box m N) (hN : 0 ≤ N)
    {r c : ℤ} (hc : 1 ≤ c) (hcr : c ≤ r) (hr : r < 2*m) :
    restore m N x.val (r+1) (c+1) ≤ restore m N x.val r c ∧
    restore m N x.val r c ≤ restore m N x.val (r+1) c := by
  have ht : Triangle m r c := ⟨hc, hcr, by omega⟩
  have ht1 : Triangle m (r+1) c := ⟨hc, by omega, by omega⟩
  have ht2 : Triangle m (r+1) (c+1) := ⟨by omega, by omega, by omega⟩
  have hb := restore_bounds x hN ht
  have hb1 := restore_bounds x hN ht1
  have hb2 := restore_bounds x hN ht2
  constructor
  · by_cases hn : c+1 ≤ r+1-m
    · have hn' : c ≤ r-m := by omega
      simp only [restore, if_pos ht2, if_pos ht, if_pos hn, if_pos hn']
      exact le_rfl
    · by_cases hz : m < c+1
      · simpa only [restore, if_pos ht2, if_neg hn, if_pos hz] using hb.1
      · by_cases hn' : c ≤ r-m
        · simpa only [restore, if_pos ht, if_pos hn'] using hb2.2
        · have hz' : ¬m < c := by omega
          simp only [restore, if_pos ht2, if_pos ht, if_neg hn, if_neg hn',
            if_neg hz, if_neg hz']
          have hs := free_square ht2 hn hz
          have h := x.rows (m-(c+1)+1) (m-(r+1)+(c+1)) hs.1 (by omega)
            hs.2.2.1 hs.2.2.2
          convert h using 1; congr 1 <;> omega
  · by_cases hn : c ≤ r-m
    · have hn' : c ≤ r+1-m := by omega
      simp only [restore, if_pos ht, if_pos ht1, if_pos hn, if_pos hn']
      exact le_rfl
    · by_cases hz : m < c
      · simpa only [restore, if_pos ht, if_neg hn, if_pos hz] using hb1.1
      · by_cases hn' : c ≤ r+1-m
        · simpa only [restore, if_pos ht1, if_pos hn'] using hb.2
        · simp only [restore, if_pos ht, if_pos ht1, if_neg hn, if_neg hn', if_neg hz]
          have hs := free_square ht1 hn' hz
          have h := x.cols (m-c+1) (m-(r+1)+c) hs.1 hs.2.1 hs.2.2.1 (by omega)
          convert h using 1; congr 1; omega

def Box.toPattern {m N : ℤ} (x : Box m N) (hN : 0 ≤ N) : Pattern m N where
  val := restore m N x.val
  outside := by intro r c h; exact if_neg h
  nonneg := by intro r c h; exact (restore_bounds x hN h).1
  interlace := by intro r c hc hcr hr; exact restore_interlace x hN hc hcr hr
  top := by intro c hc hcm; exact restore_top x hc hcm
  decreasing := by
    intro r c hc hcr hr
    by_cases he : r = 2*m
    · subst r
      rw [restore_top x (by omega) (by omega), restore_top x hc (by omega)]
      split_ifs <;> omega
    · have h1 := restore_interlace x hN hc (by omega : c ≤ r) (by omega : r < 2*m)
      have h2 := restore_interlace x hN (by omega : 1 ≤ c+1) (by omega : c+1 ≤ r)
        (by omega : r < 2*m)
      exact le_trans h2.2 h1.1

/-- Unconstrained rectangular-top patterns and monotone bounded squares. -/
def baseEquiv (m N : ℤ) (hN : 0 ≤ N) : Pattern m N ≃ Box m N where
  toFun p := p.toBox hN
  invFun x := x.toPattern hN
  left_inv p := Pattern.ext (restore_extract p hN)
  right_inv x := Box.ext (extract_restore x)

end Moments
