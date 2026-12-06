import EhrhartPoly.SpPolynomialPort.TentArrays

/-! # All individual weights of the symmetric linear profile vanish -/

noncomputable section
namespace BaileyKeating
open Finset

theorem sum_linear_profile (a : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (a-2*(j : ℝ))) = (n : ℝ)*a-(n : ℝ)*((n : ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem tentGrid_row_even (m j : ℕ) (hj : 2*j≤m) :
    realRowSum (tentGrid m) (2*j) = (j : ℝ)*((j : ℝ)+1) := by
  by_cases hz : j=0
  · subst j
    simp only [Nat.mul_zero, realRowSum_zero, Nat.cast_zero, zero_mul]
  · have hp : 0<j := by omega
    have he : (2*j+1)/2=j := by omega
    unfold realRowSum
    rw [he]
    have hs : (∑ l ∈ range j, tentGrid m (2*j-1) l) =
        ∑ l ∈ range j, (((2*j-1 : ℕ) : ℝ)+1-2*(l : ℝ)) := by
      apply Finset.sum_congr rfl
      intro l hl
      exact tentGrid_lower m (2*j-1) l (by omega) (by have := mem_range.mp hl; omega)
    rw [hs, sum_linear_profile]
    rw [Nat.cast_sub (by omega : 1≤2*j)]
    push_cast
    ring

theorem tentGrid_row_odd (m j : ℕ) (hj : 2*j≤m) (hp : 0<j) :
    realRowSum (tentGrid m) (2*j-1) = (j : ℝ)^2 := by
  have he : (2*j-1+1)/2=j := by omega
  have ht : 2*j-1-1=2*j-2 := by omega
  unfold realRowSum
  rw [he, ht]
  have hs : (∑ l ∈ range j, tentGrid m (2*j-2) l) =
      ∑ l ∈ range j, (((2*j-2 : ℕ) : ℝ)+1-2*(l : ℝ)) := by
    apply Finset.sum_congr rfl
    intro l hl
    exact tentGrid_lower m (2*j-2) l (by omega) (by have := mem_range.mp hl; omega)
  rw [hs, sum_linear_profile, Nat.cast_sub (by omega : 2≤2*j)]
  push_cast
  ring

theorem tentGrid_weight_lower (m j : ℕ) (hj : 2*j≤m) (hp : 0<j) :
    realWeight (tentGrid m) j = 0 := by
  rw [realWeight, tentGrid_row_even m j hj, tentGrid_row_odd m j hj hp,
    show 2*j-2=2*(j-1) by omega, tentGrid_row_even m (j-1) (by omega),
    Nat.cast_sub hp]
  push_cast
  ring

theorem tentGrid_reflect_lower (m r j : ℕ) (hr : r<m) :
    tentGrid m (mirror m r) j = tentGrid m r j := by
  by_cases hj : 2*j≤r
  · rw [tentGrid_upper m r j hr hj, tentGrid_lower m r j hr hj]
  · rw [tentGrid_padding, tentGrid_padding]
    · unfold FreeCell; omega
    · unfold FreeCell mirror; omega

theorem tentGrid_row_upperHalf (m t : ℕ) (ht : t≤m) :
    realRowSum (realUpperHalf m (tentGrid m)) t = realRowSum (tentGrid m) t := by
  by_cases hz : t=0
  · subst t
    simp only [realRowSum_zero]
  · have hr : t-1<m := by omega
    unfold realRowSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [realUpperHalf, if_pos hr, tentGrid_reflect_lower m (t-1) j hr]

theorem tentGrid_weight_upperHalf (m j : ℕ) (hj : 2*j≤m) :
    realWeight (realUpperHalf m (tentGrid m)) j = realWeight (tentGrid m) j := by
  unfold realWeight
  rw [tentGrid_row_upperHalf m (2*j) hj, tentGrid_row_upperHalf m (2*j-1) (by omega),
    tentGrid_row_upperHalf m (2*j-2) (by omega)]

theorem tentGrid_weight (q j : ℕ) (hp : 0<j) (hj : j≤2*q) :
    realWeight (tentGrid (2*q)) j = 0 := by
  by_cases hl : 2*j≤2*q
  · exact tentGrid_weight_lower (2*q) j hl hp
  · let n := 2*q+1-j
    have hn : 0<n := by dsimp [n]; omega
    have hb : 2*n≤2*q := by dsimp [n]; omega
    have he : 2*q+1-n=j := by dsimp [n]; omega
    have hu := realWeight_upper (tentGrid_pattern (2*q)) (j := n) hn hb
    rw [tentGrid_weight_upperHalf (2*q) n hb, he] at hu
    rw [← hu]
    exact tentGrid_weight_lower (2*q) n hb hn

theorem tentGrid_balanced (k β : ℕ) : RealBalanced k β (tentGrid (2*(k*β))) := by
  intro i hi
  have hb (a : ℕ) (ha : a+β≤2*(k*β)) : realBlock (tentGrid (2*(k*β))) a β = 0 := by
    unfold realBlock
    apply Finset.sum_eq_zero
    intro t ht
    exact tentGrid_weight (k*β) (a+t+1) (by omega) (by have := mem_range.mp ht; omega)
  rw [hb (2*i*β) (by nlinarith), hb ((2*i+1)*β) (by nlinarith)]

end BaileyKeating
