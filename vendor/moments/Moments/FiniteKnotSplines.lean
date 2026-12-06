import Moments.BSplinePrimitive

namespace Moments.Splines
open Finset MeasureTheory Set
noncomputable section
open scoped Classical

/-- Splines on a finite set of distinct real knots. The degree is kept explicit
so that recursions over deleting endpoint knots have simple statements. -/
def splineOn (d : ℕ) (s : Finset ℝ) (a : ℝ) : ℝ :=
  (d+1:ℝ)*∑ y∈s, if a<y then (y-a)^d/denominatorOn s id y else 0

def tailOn (p : ℕ) (s : Finset ℝ) (a : ℝ) : ℝ :=
  dividedSum s id (fun y => if a<y then (y-a)^p else 0)

 theorem denominatorOn_image {r : ℕ} (y : Fin r → ℝ) (hy : Function.Injective y) (i : Fin r) :
    denominatorOn (Finset.univ.image y) id (y i)=denominator y i := by
  unfold denominatorOn denominator
  rw [← Finset.image_erase hy,Finset.prod_image hy.injOn]
  simp only [id_eq]

 theorem splineOn_image {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Function.Injective y) :
    splineOn d (Finset.univ.image y)=bSpline y := by
  funext a
  unfold splineOn bSpline
  rw [Finset.sum_image hy.injOn]
  simp only [denominatorOn_image y hy]

 theorem tailOn_image {d : ℕ} (y : Fin (d+2) → ℝ) (hy : Function.Injective y) (a : ℝ) :
    tailOn (d+1) (Finset.univ.image y) a=tailSpline y a := by
  unfold tailOn dividedSum tailSpline
  rw [Finset.sum_image hy.injOn]
  simp only [denominatorOn_image y hy]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp_all

 theorem image_orderEmb (s : Finset ℝ) {r : ℕ} (hs : s.card=r) :
    Finset.univ.image (s.orderEmbOfFin hs)=s := by
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  change a∈Set.range (s.orderEmbOfFin hs) ↔ a∈s
  rw [Finset.range_orderEmbOfFin]
  rfl

 theorem splineOn_integrable (d : ℕ) (s : Finset ℝ) (hs : s.card=d+2) :
    Integrable (splineOn d s) volume := by
  rw [← image_orderEmb s hs,splineOn_image _ (s.orderEmbOfFin hs).injective]
  exact bSpline_integrable _ (s.orderEmbOfFin hs).strictMono

 theorem integral_splineOn (d : ℕ) (s : Finset ℝ) (hs : s.card=d+2) :
    (∫ t : ℝ,splineOn d s t)=1 := by
  rw [← image_orderEmb s hs,splineOn_image _ (s.orderEmbOfFin hs).injective]
  exact integral_bSpline _ (s.orderEmbOfFin hs).strictMono

 theorem integral_splineOn_Ici (d : ℕ) (s : Finset ℝ) (hs : s.card=d+2) (a : ℝ) :
    (∫ t : ℝ in Set.Ici a,splineOn d s t)=tailOn (d+1) s a := by
  rw [← image_orderEmb s hs,splineOn_image _ (s.orderEmbOfFin hs).injective,
    tailOn_image _ (s.orderEmbOfFin hs).injective]
  exact integral_bSpline_Ici _ a

theorem integral_splineOn_Iic (d : ℕ) (s : Finset ℝ) (hs : s.card=d+2) (a : ℝ) :
    (∫ t : ℝ in Set.Iic a,splineOn d s t)=1-tailOn (d+1) s a := by
  have h := integral_add_compl (s := Set.Iic a) measurableSet_Iic (splineOn_integrable d s hs)
  rw [integral_splineOn d s hs,Set.compl_Iic,← integral_Ici_eq_integral_Ioi,
    integral_splineOn_Ici d s hs] at h
  linarith

 theorem integral_splineOn_Icc (d : ℕ) (s : Finset ℝ) (hs : s.card=d+2) (a b : ℝ) (hab : a≤b) :
    (∫ t : ℝ in Set.Icc a b,splineOn d s t)=tailOn (d+1) s a-tailOn (d+1) s b := by
  have hf := splineOn_integrable d s hs
  have h := intervalIntegral.integral_Iic_sub_Iic (hf.integrableOn : IntegrableOn (splineOn d s) (Set.Iic a))
    (hf.integrableOn : IntegrableOn (splineOn d s) (Set.Iic b))
  rw [integral_splineOn_Iic d s hs,integral_splineOn_Iic d s hs,
    intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h
  linarith

/-- The endpoint-deletion identity giving the difference of consecutive spline tails. -/
theorem tailOn_difference (p : ℕ) (s : Finset ℝ) {a b : ℝ} (ha : a∈s) (hb : b∈s) (hab : a≠b)
    (t : ℝ) :
    tailOn p (s.erase a) t-tailOn p (s.erase b) t =
      (b-a)/(p+1:ℝ)*splineOn p s t := by
  have h := dividedSum_erase_difference s id (fun y => if t<y then (y-t)^p else 0)
    (fun x hx y hy he => he) ha hb hab
  have hn : (p+1:ℝ)≠0 := by positivity
  unfold tailOn splineOn
  rw [h]
  unfold dividedSum
  simp only [id_eq,ite_div,zero_div]
  field_simp

end
end Moments.Splines
