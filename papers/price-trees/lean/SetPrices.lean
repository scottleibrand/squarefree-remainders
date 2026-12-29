import Reprice

/-! Equal-price-level extension and submodularity local to an arbitrary
root. The root may carry a bonus from its parent. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U V : Finset Word} {r w i : Word} {b : Bool}

theorem set_price (H : Growth p) (m : i ∈ S) (u : ∀ j ∈ S, ¬ (i++[b]) <+: j) :
    ∃ q, Growth q ∧ cost q (insert (i++[b]) S) = cost p S ∧
      ∀ a ∈ S, p a = q a ∧ bonus p a = bonus q a := by
  let w := i++[b]
  let P := reprice p i b
  have h : (5/2:ℝ) ≤ 5 := by norm_num
  have e (t) : cost p S = cost (P t) S := cost_congr_price H
    (fun _ ha => reprice_fixed _ _ _ _ (u _ ha))
  have root (t) : P t w = t*P t i := by
    have f : ¬ w <+: i := by intro y; exact ((child_before i b).2.not_ge y.length_le)
    unfold P
    rw [←(reprice_fixed p i b t f).1]
    exact reprice_edge H i b t
  have x := lower_ratio (grow_reprice H i b (Set.left_mem_Icc.mpr h)) m u (root _)
  have y := upper_ratio (grow_reprice H i b (Set.right_mem_Icc.mpr h)) u (root _)
  have cont := (varying_edge H i b).optimal (insert w S) ⟨_,Set.left_mem_Icc.mpr h⟩
  obtain ⟨t,ht,z⟩ := intermediate_value_Icc h cont
    (show cost p S ∈ Set.Icc _ _ from ⟨x.trans_eq (e _).symm,(e _).le.trans y⟩)
  exact ⟨P t,grow_reprice H _ _ ht,z,fun _ ha => reprice_fixed _ _ _ _ (u _ ha)⟩

lemma Rooted.desc (a : Rooted r S) (h : r <+: w) : Rooted w (cut w S) := by
  intro i hi
  obtain ⟨m,n⟩ := mem_cut.mp hi
  exact ⟨n,fun j e g => mem_cut.mpr ⟨(a _ m).2 _ (h.trans e) g,e⟩⟩

lemma rooted_invoice (H : Growth p) (a : Rooted r S) (b : Rooted r U) (h : r <+: w)
    (V : Finset Word) (e : S ⊆ V) (f : U ⊆ V) :
    debt p w (S ∩ cut w V) + debt p w (U ∩ cut w V) ≤
      debt p w ((S ∩ U) ∩ cut w V) + debt p w ((S ∪ U) ∩ cut w V) := by
  rw [cut_inter e,cut_inter f,cut_inter (inter_subset_left.trans e),cut_inter (union_subset e f)]
  have x := a.desc h
  have y := b.desc h
  have z : Cross (cut w S) (cut w U) → (cut w S ∩ cut w U).Nonempty := by
    intro c
    have l : (cut w S).Nonempty := by by_contra! n; exact c.1 (by simp [n])
    have t : (cut w U).Nonempty := by by_contra! n; exact c.2 (by simp [n])
    exact ⟨w,mem_inter.mpr ⟨x.here l,y.here t⟩⟩
  have g := ((losses H w).pay x y (x.inf y) (x.sup y) z).1
  have i : cut w (S ∩ U) = cut w S ∩ cut w U := by ext; simp; tauto
  have j : cut w (S ∪ U) = cut w S ∪ cut w U := by ext; simp; tauto
  rw [i,j]
  simp only [Residual.bill,losses] at g
  linarith

theorem submodular (H : Growth p) (a : Rooted r S) (b : Rooted r U) :
    cost p (S ∩ U) + cost p (S ∪ U) ≤ cost p S + cost p U := by
  let V := S ∪ U
  have e : S ⊆ V := subset_union_left
  have f : U ⊆ V := subset_union_right
  have g := sum_le_sum (s:=(univ : Finset ↥V)) (fun v _ =>
    rooted_invoice H a b ((a.sup b) _ v.property).1 V e f)
  have h : linear p S + linear p U = linear p (S ∩ U) + linear p (S ∪ U) := by
    unfold linear
    rw [add_comm (∑ _ ∈ S ∩ U, _),sum_union_inter]
  simp only [sum_add_distrib] at g
  rw [cost_identity p (inter_subset_left.trans e),cost_identity p (union_subset e f),
    cost_identity p e,cost_identity p f]
  linarith

#print axioms set_price
#print axioms submodular
end
end Ties
