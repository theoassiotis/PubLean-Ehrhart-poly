import EhrhartPoly.Unitary.StrictPoint
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Int

/-! Row-signature inequalities follow from the continuous diamond interlacing.
This makes the redundant signature condition of Definitions2.12/2.15 explicit. -/
namespace EhrhartPoly.Unitary

theorem realInterlaces_row_decreasing {m : ℤ} {p : RealData}
    (hI : RealInterlaces m p (fun a b => a ≤ b)) {j i : ℤ}
    (hc : Cell m j i) (hi : i < width m j) : p j (i+1) ≤ p j i := by
  rcases hc with ⟨hj,hjm,hi0,hiw⟩
  by_cases hleft : j ≤ m
  · rw [width_left hleft] at hi
    have h := hI.1 (j-1) i (by omega) (by omega) hi0 (by omega)
    have he : j-1+1=j := by omega
    rw [he] at h
    exact h.1.trans h.2
  · rw [width_right (by omega : m ≤ j)] at hi
    have h := hI.2 (2*m-j-1) i (by omega) (by omega) hi0 (by omega)
    have he : 2*m-(2*m-j-1)-1=j := by omega
    rw [he] at h
    exact h.1.trans h.2

def RealSignatures (m : ℤ) (p : RealData) : Prop :=
  ∀ j i, Cell m j i → i < width m j → p j (i+1) ≤ p j i

theorem realShape_signatures {m : ℤ} {N : ℝ} {p : RealData} (h : RealShape m N p) :
    RealSignatures m p := by
  intro j i hc hi
  exact realInterlaces_row_decreasing h.2 hc hi

theorem realStrictShape_signatures {m : ℤ} {N : ℝ} {p : RealData}
    (h : RealStrictShape m N p) : RealSignatures m p :=
  realShape_signatures (realStrictShape_le h)

theorem realShape_iff_with_signatures (m : ℤ) (N : ℝ) (p : RealData) :
    RealShape m N p ↔ RealShape m N p ∧ RealSignatures m p :=
  ⟨fun h => ⟨h,realShape_signatures h⟩,And.left⟩

theorem realStrictShape_iff_with_signatures (m : ℤ) (N : ℝ) (p : RealData) :
    RealStrictShape m N p ↔ RealStrictShape m N p ∧ RealSignatures m p :=
  ⟨fun h => ⟨h,realStrictShape_signatures h⟩,And.left⟩

end EhrhartPoly.Unitary
