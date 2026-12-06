import Moments.HankelBoundaryMoments
import Mathlib.Analysis.Complex.Norm

namespace Moments.Hankel
noncomputable section

/-- An elementary finite bound for repeated integration by parts. -/
def decayConstant : ℕ → ℕ
  | 0 => 2
  | p+1 => (p+1)*decayConstant p+1

 theorem decayConstant_monotone : Monotone decayConstant := by
  apply monotone_nat_of_le_succ
  intro p
  change decayConstant p≤(p+1)*decayConstant p+1
  have h := Nat.mul_le_mul_right (decayConstant p) (show 1≤p+1 by omega)
  omega

/-- Every exponential moment is O(1/|t|) on the imaginary axis; the stronger
hypotheses here allow any t with |exp(-t)|≤1 and |t|≥1. -/
theorem laplaceMoment_decay (p : ℕ) (t : ℂ) (ht : 1≤‖t‖) (he : ‖Complex.exp (-t)‖≤1) :
    ‖laplaceMoment p t‖≤(decayConstant p:ℝ)/‖t‖ := by
  have htpos : 0<‖t‖ := lt_of_lt_of_le zero_lt_one ht
  induction p with
  | zero =>
    apply (le_div_iff₀ htpos).mpr
    have h : ‖t‖*‖laplaceMoment 0 t‖≤2 := by
      calc
        _ = ‖t*laplaceMoment 0 t‖ := (norm_mul _ _).symm
        _ = ‖1-Complex.exp (-t)‖ := by rw [parameter_mul_moment_zero]
        _ ≤ ‖(1:ℂ)‖+‖Complex.exp (-t)‖ := norm_sub_le _ _
        _ ≤ 2 := by norm_num; linarith
    simpa only [decayConstant,Nat.cast_ofNat,mul_comm] using h
  | succ p ih =>
    have hprev : ‖laplaceMoment p t‖≤(decayConstant p:ℝ) :=
      ih.trans (div_le_self (Nat.cast_nonneg _) ht)
    have hrec : t*laplaceMoment (p+1) t=
        -(((p:ℂ)+1)*laplaceMoment p t+(-1:ℂ)^(p+1)*Complex.exp (-t)) := by
      linear_combination parameter_mul_moment_succ p t
    have hb : ‖t‖*‖laplaceMoment (p+1) t‖≤((p:ℝ)+1)*(decayConstant p:ℝ)+1 := by
      calc
        _ = ‖t*laplaceMoment (p+1) t‖ := (norm_mul _ _).symm
        _ = ‖((p:ℂ)+1)*laplaceMoment p t+(-1:ℂ)^(p+1)*Complex.exp (-t)‖ := by rw [hrec,norm_neg]
        _ ≤ ‖((p:ℂ)+1)*laplaceMoment p t‖+‖(-1:ℂ)^(p+1)*Complex.exp (-t)‖ := norm_add_le _ _
        _ = ((p:ℝ)+1)*‖laplaceMoment p t‖+‖Complex.exp (-t)‖ := by
          have hp : ‖(p:ℂ)+1‖=(p:ℝ)+1 := by
            simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (p+1)
          simp only [norm_mul,hp,norm_pow,norm_neg,norm_one,one_pow,one_mul]

        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity)) he
    apply (le_div_iff₀ htpos).mpr
    simpa only [decayConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm] using hb

end
end Moments.Hankel
