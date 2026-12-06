import Moments.PyramidLeftTrapezoid
import Moments.Section4PaperFormulas
import Moments.GTVandermonde

namespace Moments.Splines
open ContinuousGT
noncomputable section

/-- Equation (9) for any positive number of internal rows, avoiding the
successor-index syntactic form in downstream coordinate substitutions. -/
theorem trapezoidVolume_bSpline_pos {m d : ℕ} (hm : 0<m) (hd : 0<d)
    (z : Row (m+d+1)) (hz : StrictMono z) (a : Row m) (ha : Chamber a) :
    trapezoidVolume z a=trapezoidSplineExpression m d z a := by
  cases d with
  | zero => omega
  | succ d => exact trapezoidVolume_bSpline hm z hz a ha

end
end Moments.Splines

namespace Moments.ContinuousGT
noncomputable section

 theorem castRow_chamber {n p : ℕ} (h : n=p) (x : Row n) (hx : Chamber x) :
    Chamber (castRow h x) := by
  cases h
  have he : castRow rfl x=x := by funext i; rfl
  rw [he]
  exact hx

 theorem trapezoidVolume_empty_bottom {m d : ℕ} (hm : m=0)
    (z : Row (m+d+1)) (a : Row m) :
    trapezoidVolume z a=gtVolume (castRow (by omega : m+d+1=d+1) z) := by
  subst m
  have ha : a=Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [ha,gtVolume_cast_zero]

end
end Moments.ContinuousGT

namespace Moments.Pyramid
open ContinuousGT Splines
noncomputable section

/-- Substitute the proved B-spline formula into every noninitial increasing
block of the coefficient disintegration. -/
theorem blockVolume_left_bSpline (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) (hb : 0<b.val)
    (hbound : ∀ i,0≤leftTop k β hβ a b hl i ∧ leftTop k β hβ a b hl i≤1)
    (hz : StrictMono (leftTop k β hβ a b hl))
    (ha : Chamber (leftBottom k β hβ a b hl)) :
    blockVolume k β hβ a b=
      trapezoidSplineExpression (b.val*(2*β)) (2*β-1)
        (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl) := by
  rw [blockVolume_left k β hβ a b hl hbound]
  exact trapezoidVolume_bSpline_pos (Nat.mul_pos hb (by omega)) (by omega) _ hz _ ha

/-- Equation (8) supplies the initial block, whose bottom row is empty. -/
theorem blockVolume_initial_vandermonde (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k)
    (hl : (b.val+1)*(2*β)≤k*β) (hb : b.val=0)
    (hbound : ∀ i,0≤leftTop k β hβ a b hl i ∧ leftTop k β hβ a b hl i≤1)
    (hz : Chamber (leftTop k β hβ a b hl)) :
    blockVolume k β hβ a b=
      Matrix.det (Matrix.vandermonde
        (castRow (by rw [hb,Nat.zero_mul,Nat.zero_add] :
          b.val*(2*β)+(2*β-1)+1=(2*β-1)+1) (leftTop k β hβ a b hl))) /
        gtNormalizer ((2*β-1)+1) := by
  rw [blockVolume_left k β hβ a b hl hbound,
    trapezoidVolume_empty_bottom (by rw [hb,Nat.zero_mul])]
  exact gtVolume_vandermonde _ (castRow_chamber _ _ hz)

end
end Moments.Pyramid
