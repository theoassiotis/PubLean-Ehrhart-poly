import EhrhartPoly.Unitary.Schur.AlternantBranching
import EhrhartPoly.Unitary.Schur.TableauBridge

/-! # The ordinary bialternant identity for the actual tableau sum

Both sides have been reduced to the same horizontal-strip branching recurrence.
The identity is cleared of division and therefore includes colliding unit nodes.
-/
set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Schur
open Matrix Finset
variable {K : Type*} [Field K]

/-- Empty signature, padded to the full rank. -/
def zeroSignature (n N : ℕ) : Signature n N :=
  ⟨fun _ => ⟨0, by omega⟩, fun _ _ _ => le_rfl⟩

@[simp] theorem size_zeroSignature (n N : ℕ) : size (zeroSignature n N) = 0 := by
  simp only [size, zeroSignature, sum_const_zero]

def zeroBranch (n N : ℕ) : Branch (zeroSignature (n + 1) N) :=
  ⟨zeroSignature n N, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem branch_zero_eq (n N : ℕ) (b : Branch (zeroSignature (n + 1) N)) :
    b = zeroBranch n N := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  apply Fin.ext
  have h := (b.property j).1
  change (b.val.val j).val ≤ 0 at h
  change (b.val.val j).val = 0
  omega

theorem alternant_zeroSignature (n N : ℕ) (x : Fin n → Kˣ) :
    alternant (zeroSignature n N) x = denominator x := by
  unfold alternant denominator degree zeroSignature
  simp only [zero_add]

theorem denominator_snoc {n : ℕ} (x : Fin n → Kˣ) (z : Kˣ) :
    denominator (Fin.snoc x z) = (∏ j, ((x j : K) - (z : K))) * denominator x := by
  rw [← alternant_zeroSignature (n + 1) 0, alternant_branching]
  congr 1
  rw [sum_eq_single (zeroBranch n 0)]
  · simp only [zeroBranch, size_zeroSignature, sub_self, zpow_zero, one_mul,
      alternant_zeroSignature]
  · intro b _ hb
    exact (hb (branch_zero_eq n 0 b)).elim
  · exact fun hn => (hn (mem_univ _)).elim

/-- Ordinary Weyl identity, for the genuine finite GT weight sum. -/
theorem gtSchur_alternant {n N : ℕ} (lam : Signature n N) (x : Fin n → Kˣ) :
    denominator x * gtSchur lam x = alternant lam x := by
  induction n with
  | zero =>
    rw [gtSchur_zero]
    simp only [denominator, alternant, Matrix.det_isEmpty, mul_one]
  | succ n ih =>
    let y : Fin n → Kˣ := fun i => x i.castSucc
    let z := x (Fin.last n)
    have hx : x = Fin.snoc y z := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        rfl
      · simp only [Fin.snoc_castSucc]
        rfl
    rw [hx, gtSchur_branching, denominator_snoc, alternant_branching]
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← mul_assoc, ih b.val y]
    ring

/-- Division-free rectangular bialternant formula for the paper's actual tableaux. -/
theorem tableau_sum_bialternant (m N : ℕ) (x : Fin (2 * m) → Kˣ) :
    (Matrix.of (fun i j : Fin (2 * m) => (x j : K) ^ (2 * m - 1 - i.val))).det *
        (∑ T : Moments.Tableaux.Rect m N,
          ∏ q : Fin m × Fin N, (x (T.entry q.1 q.2) : K)) =
      (Matrix.of (fun i j : Fin (2 * m) =>
        (x j : K) ^ ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  rw [← gtSchur_eq_tableau_sum]
  exact gtSchur_alternant (rectSignature m N) x

theorem rectSchur_bialternant (m N : ℕ) (x : Fin (2 * m) → ℂˣ) :
    (Matrix.of (fun i j : Fin (2 * m) => (x j : ℂ) ^ (2 * m - 1 - i.val))).det *
        Moments.Tableaux.rectSchur m N (fun j => (x j : ℂ)) =
      (Matrix.of (fun i j : Fin (2 * m) =>
        (x j : ℂ) ^ ((if i.val < m then N else 0) + (2 * m - 1 - i.val)))).det := by
  exact tableau_sum_bialternant m N x

end EhrhartPoly.Unitary.Schur
