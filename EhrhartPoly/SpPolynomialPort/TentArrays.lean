import EhrhartPoly.SpPolynomialPort.RealPrintedConstraints

/-! # An explicit strictly interlacing symmetric array -/

noncomputable section
namespace BaileyKeating
open Finset

/-- A linear profile on each row, reflected about the middle row. -/
def tentGrid (m : ℕ) : RealGrid := fun r j =>
  if FreeCell m r j then ((min r (mirror m r) : ℕ) : ℝ)+1-2*(j : ℝ) else 0

@[simp] theorem tentGrid_padding (m r j : ℕ) (h : ¬ FreeCell m r j) :
    tentGrid m r j = 0 := if_neg h

theorem tentGrid_lower (m r j : ℕ) (hr : r<m) (hj : 2*j≤r) :
    tentGrid m r j = (r : ℝ)+1-2*(j : ℝ) := by
  have hf : FreeCell m r j := by unfold FreeCell; omega
  have hm : r ≤ mirror m r := by unfold mirror; omega
  simp only [tentGrid, if_pos hf, min_eq_left hm]

theorem tentGrid_upper (m r j : ℕ) (hr : r<m) (hj : 2*j≤r) :
    tentGrid m (mirror m r) j = (r : ℝ)+1-2*(j : ℝ) := by
  have hf : FreeCell m (mirror m r) j := by unfold FreeCell mirror; omega
  have hm : mirror m (mirror m r) = r := by unfold mirror; omega
  have hl : r ≤ mirror m r := by unfold mirror; omega
  simp only [tentGrid, if_pos hf, hm, min_eq_right hl]

theorem tentGrid_pos {m r j : ℕ} (hc : FreeCell m r j) : 0 < tentGrid m r j := by
  have hj : 2*j ≤ min r (mirror m r) := by unfold FreeCell mirror at *; omega
  have hh : (2 : ℝ)*(j : ℝ) ≤ (min r (mirror m r) : ℕ) := by exact_mod_cast hj
  rw [tentGrid, if_pos hc]
  linarith only [hh]

theorem tentGrid_lt {m r j : ℕ} (hc : FreeCell m r j) : tentGrid m r j < (m : ℝ)+1 := by
  have hm : min r (mirror m r) < m := by unfold FreeCell mirror at *; omega
  have hh : ((min r (mirror m r) : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [tentGrid, if_pos hc]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith only [hh, hj]

theorem tentGrid_lower_up (m r j : ℕ) (hr : r+1<m) (hj : 2*j≤r) :
    tentGrid m r j < tentGrid m (r+1) j := by
  rw [tentGrid_lower m r j (by omega) hj, tentGrid_lower m (r+1) j hr (by omega)]
  push_cast
  linarith

theorem tentGrid_lower_down (m r j : ℕ) (hr : r+1<m) (hj : 2*(j+1)≤r+1) :
    tentGrid m (r+1) (j+1) < tentGrid m r j := by
  rw [tentGrid_lower m (r+1) (j+1) hr hj, tentGrid_lower m r j (by omega) (by omega)]
  push_cast
  linarith

theorem tentGrid_upper_up (m r j : ℕ) (hr : r+1<m) (hj : 2*j≤r) :
    tentGrid m (mirror m r) j < tentGrid m (mirror m (r+1)) j := by
  rw [tentGrid_upper m r j (by omega) hj, tentGrid_upper m (r+1) j hr (by omega)]
  push_cast
  linarith

theorem tentGrid_upper_down (m r j : ℕ) (hr : r+1<m) (hj : 2*(j+1)≤r+1) :
    tentGrid m (mirror m (r+1)) (j+1) < tentGrid m (mirror m r) j := by
  rw [tentGrid_upper m (r+1) (j+1) hr hj, tentGrid_upper m r j (by omega) (by omega)]
  push_cast
  linarith

theorem tentGrid_pattern (m : ℕ) : RealReducedPattern m ((m : ℝ)+1) (tentGrid m) := by
  refine ⟨tentGrid_padding m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j
    by_cases hc : FreeCell m r j
    · exact (tentGrid_pos hc).le
    · rw [tentGrid_padding m r j hc]
  · intro r j
    by_cases hc : FreeCell m r j
    · exact (tentGrid_lt hc).le
    · rw [tentGrid_padding m r j hc]
      positivity
  · exact fun r j hr hj => (tentGrid_lower_up m r j hr hj).le
  · exact fun r j hr hj => (tentGrid_lower_down m r j hr hj).le
  · exact fun r j hr hj => (tentGrid_upper_up m r j hr hj).le
  · exact fun r j hr hj => (tentGrid_upper_down m r j hr hj).le

end BaileyKeating
