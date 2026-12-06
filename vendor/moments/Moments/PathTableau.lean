import Moments.VerticalPaths
import Moments.SchurExpansion

namespace Moments.PolynomialCharacters
open Finset
noncomputable section

/-- Cumulative counts in a sorted finite sequence determine its entries. -/
theorem lt_count_iff {d L : ℕ} (f : Fin d → Fin L) (hf : Monotone f) (r : ℕ) (b : Fin d) :
    b.val < (univ.filter (fun i => (f i).val<r)).card ↔ (f b).val<r := by
  constructor
  · intro hb
    by_contra h
    have hs : (univ.filter (fun i => (f i).val<r)) ⊆ Iio b := by
      intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi
      have : i<b := by
        by_contra hn
        have hm := hf (le_of_not_gt hn)
        change (f b).val≤(f i).val at hm
        omega
      simpa using this
    have hc := card_le_card hs
    rw [Fin.card_Iio] at hc
    omega
  · intro hb
    have hs : Iic b ⊆ (univ.filter (fun i => (f i).val<r)) := by
      intro i hi
      simp only [mem_Iic] at hi
      simp only [mem_filter,mem_univ,true_and]
      exact lt_of_le_of_lt (hf hi) hb
    have hc := card_le_card hs
    rw [Fin.card_Iic] at hc
    omega

variable {q L m : ℕ}

/-- Labels appearing in a fixed column of a vertical-strip path. -/
def columnLabels (s : Fin L → Finset (Fin q)) (a : Fin q) : Finset (Fin L) :=
  univ.filter (fun j => a∈s j)

 theorem prefixShape_count (s : Fin L → Finset (Fin q)) (r : ℕ) (a : Fin q) :
    prefixShape s r a = ((columnLabels s a).filter (fun j => j.val<r)).card := by
  simp only [prefixShape,columnLabels,filter_filter,card_filter,Partition.indic]
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp_all

 theorem columnLabels_card (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) L) (a : Fin q) :
    (columnLabels s.val a).card=m := by
  have h := congrFun s.property.2 a
  have hc := prefixShape_count s.val L a
  have he : (columnLabels s.val a).filter (fun j => j.val<L)=columnLabels s.val a := by
    apply filter_true_of_mem
    intro j hj
    exact j.isLt
  rw [he] at hc
  simpa only [Pi.add_apply,Pi.zero_apply,zero_add,hc] using h

 theorem count_orderEmb {s : Finset (Fin L)} (h : s.card=m) (r : ℕ) :
    (univ.filter (fun b : Fin m => ((s.orderEmbOfFin h) b).val<r)).card =
      (s.filter (fun j => j.val<r)).card := by
  apply card_bij (fun b _ => s.orderEmbOfFin h b)
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb
    exact mem_filter.mpr ⟨s.orderEmbOfFin_mem h b,hb⟩
  · intro b hb c hc he
    exact (s.orderEmbOfFin h).injective he
  · intro j hj
    obtain ⟨b,hb⟩ := (s.orderIsoOfFin h).surjective ⟨j,(mem_filter.mp hj).1⟩
    refine ⟨b,?_,?_⟩
    · simp only [mem_filter,mem_univ,true_and]
      have he : s.orderEmbOfFin h b=j := congrArg Subtype.val hb
      rw [he]
      exact (mem_filter.mp hj).2
    · exact congrArg Subtype.val hb

/-- Transposition of the vertical strips into the paper's rectangular tableau. -/
def pathToTableau (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m)) : Tableaux.Rect m q where
  entry b a := (columnLabels s.val a).orderEmbOfFin (columnLabels_card s a) b
  rowWeak b a d had := by
    let f (a : Fin q) := (columnLabels s.val a).orderEmbOfFin (columnLabels_card s a)
    have hc (r : ℕ) (a : Fin q) :
        (univ.filter (fun b : Fin m => (f a b).val<r)).card=prefixShape s.val r a := by
      rw [count_orderEmb,prefixShape_count]
    have hm : Antitone (prefixShape s.val ((f d b).val+1)) := by
      simpa using s.property.1 ((f d b).val+1) (by have := (f d b).isLt; omega)
    have hb : b.val < (univ.filter (fun i : Fin m => (f d i).val<(f d b).val+1)).card :=
      (lt_count_iff _ (f d).monotone _ b).mpr (by omega)
    rw [hc] at hb
    have ha : b.val < prefixShape s.val ((f d b).val+1) a := lt_of_lt_of_le hb (hm had)
    rw [← hc] at ha
    have he := (lt_count_iff _ (f a).monotone _ b).mp ha
    change (f a b).val≤(f d b).val
    omega
  colStrict b c hbc a := by
    apply (columnLabels s.val a).orderEmbOfFin (columnLabels_card s a) |>.strictMono
    change b.val<c.val
    omega

 theorem columnLabels_pathToTableau (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m))
    (a : Fin q) (j : Fin (2*m)) :
    (∃ b, (pathToTableau s).entry b a=j) ↔ a∈s.val j := by
  change (∃ b, (columnLabels s.val a).orderEmbOfFin (columnLabels_card s a) b=j) ↔ _
  rw [← Set.mem_range,Finset.range_orderEmbOfFin]
  simp [columnLabels]

 theorem tableau_column_strict (T : Tableaux.Rect m q) (a : Fin q) :
    StrictMono (fun b => T.entry b a) := by
  cases m with
  | zero => intro b; exact Fin.elim0 b
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro b
    exact T.colStrict b.castSucc b.succ rfl a

/-- A tableau label specifies the columns of one vertical strip. -/
def tableauStrips (T : Tableaux.Rect m q) (j : Fin (2*m)) : Finset (Fin q) :=
  univ.filter (fun a => ∃ b, T.entry b a=j)

 theorem tableau_prefix (T : Tableaux.Rect m q) (r : ℕ) (a : Fin q) :
    prefixShape (tableauStrips T) r a =
      (univ.filter (fun b : Fin m => (T.entry b a).val<r)).card := by
  rw [prefixShape_count]
  symm
  apply card_bij (fun b _ => T.entry b a)
  · intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb
    simp only [mem_filter,columnLabels,mem_univ,true_and,tableauStrips]
    exact ⟨⟨b,rfl⟩,hb⟩
  · intro b hb c hc he
    exact (tableau_column_strict T a).injective he
  · intro j hj
    simp only [mem_filter,columnLabels,mem_univ,true_and,tableauStrips] at hj
    obtain ⟨b,hb⟩ := hj.1
    refine ⟨b,?_,hb⟩
    simp only [mem_filter,mem_univ,true_and]
    rw [hb]
    exact hj.2

/-- Every tableau gives a valid path; row growth is exactly prefix antitonicity. -/
def tableauToPath (T : Tableaux.Rect m q) :
    VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m) := by
  refine ⟨tableauStrips T,?_,?_⟩
  · intro r hr a d had
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,tableau_prefix]
    apply card_le_card
    intro b hb
    simp only [mem_filter,mem_univ,true_and] at hb ⊢
    exact lt_of_le_of_lt (T.rowWeak b a d had) hb
  · funext a
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,tableau_prefix]
    have he : (univ.filter (fun b : Fin m => (T.entry b a).val<2*m))=univ := by
      apply filter_true_of_mem
      intro b hb
      exact (T.entry b a).isLt
    rw [he]
    simp

 theorem tableauToPath_pathToTableau
    (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m)) :
    tableauToPath (pathToTableau s)=s := by
  apply Subtype.ext
  funext j
  apply Finset.ext
  intro a
  simp only [tableauToPath,tableauStrips,mem_filter,mem_univ,true_and]
  exact columnLabels_pathToTableau s a j

 theorem pathToTableau_tableauToPath (T : Tableaux.Rect m q) :
    pathToTableau (tableauToPath T)=T := by
  apply Tableaux.Rect.ext
  funext b a
  have he : ∀ j, (∃ i, (pathToTableau (tableauToPath T)).entry i a=j) ↔
      ∃ i, T.entry i a=j := by
    intro j
    rw [columnLabels_pathToTableau]
    simp [tableauToPath,tableauStrips]
  have hr : Set.range (fun i => (pathToTableau (tableauToPath T)).entry i a)=
      Set.range (fun i => T.entry i a) := Set.ext he
  exact congrFun (((tableau_column_strict (pathToTableau (tableauToPath T)) a).range_inj
    (tableau_column_strict T a)).mp hr) b

/-- The path/tableau correspondence is an equivalence, with no choices in its inverse. -/
def pathTableauEquiv (m q : ℕ) :
    VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m) ≃ Tableaux.Rect m q where
  toFun := pathToTableau
  invFun := tableauToPath
  left_inv := tableauToPath_pathToTableau
  right_inv := pathToTableau_tableauToPath

 theorem strip_card_eq_content
    (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m)) (j : Fin (2*m)) :
    (univ.filter (fun c : Fin m × Fin q => (pathToTableau s).entry c.1 c.2=j)).card =
      (s.val j).card := by
  apply card_bij (fun c _ => c.2)
  · intro c hc
    apply (columnLabels_pathToTableau s c.2 j).mp
    exact ⟨c.1,(mem_filter.mp hc).2⟩
  · intro c hc d hd he
    apply Prod.ext _ he
    have hf : (pathToTableau s).entry c.1 c.2=(pathToTableau s).entry d.1 c.2 := by
      rw [(mem_filter.mp hc).2,he,(mem_filter.mp hd).2]
    exact (tableau_column_strict (pathToTableau s) c.2).injective hf
  · intro a ha
    obtain ⟨b,hb⟩ := (columnLabels_pathToTableau s a j).mpr ha
    exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

 theorem path_monomial_eq (x : Fin (2*m) → ℂ)
    (s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m)) :
    (∏ j, x j^(s.val j).card) =
      ∏ c : Fin m × Fin q, x ((pathToTableau s).entry c.1 c.2) := by
  rw [← prod_fiberwise' univ (fun c : Fin m × Fin q => (pathToTableau s).entry c.1 c.2) x]
  apply prod_congr rfl
  intro j hj
  rw [prod_const,strip_card_eq_content]

/-- Weighted paths are exactly the tableau expansion in §2.2 of the paper. -/
theorem sum_path_monomial_eq_rectSchur (x : Fin (2*m) → ℂ) :
    (∑ s : VerticalPath (0 : Fin q → ℕ) (fun _ => m) (2*m), ∏ j, x j^(s.val j).card) =
      Tableaux.rectSchur m q x := by
  simp_rw [path_monomial_eq]
  exact (pathTableauEquiv m q).sum_comp (fun T => ∏ c : Fin m × Fin q, x (T.entry c.1 c.2))

theorem sum_path_monomial_cast {L H : ℕ} (h : L=H) (p t : Fin q → ℕ) (x : Fin H → ℂ) :
    (∑ s : VerticalPath p t L, ∏ j, x (Fin.cast h j)^(s.val j).card) =
      ∑ s : VerticalPath p t H, ∏ j, x j^(s.val j).card := by
  subst H
  rfl

/-- The genuine Haar determinant integral equals the paper's rectangular Schur sum. -/
theorem integral_det_secular_eq_rectSchur (x : Fin (2*m) → ℂ) :
    (∫ U : Analytic.Unitary q, U.val.det^m*secularProduct (List.ofFn x) (U⁻¹).val
      ∂Analytic.unitaryHaar q) = Tableaux.rectSchur m q x := by
  rw [integral_det_secularProduct,verticalCoefficient_eq_paths]
  simp only [pathWeight,List.get_ofFn]
  exact (sum_path_monomial_cast (List.length_ofFn (f := x)) _ _ x).trans
    (sum_path_monomial_eq_rectSchur x)

end
end Moments.PolynomialCharacters
