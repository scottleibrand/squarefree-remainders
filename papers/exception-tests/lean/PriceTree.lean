import PriceMin

/-! Stop at the cheapest complete certificate. A full input period absorbs all rounding, irrespective of the last prime. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open Rankin

lemma leaf (ep : ε ≤ 1) (tp : 0 < T) (dp : T ≤ d) (dx : d^2 ≤ X) :
    (X:ℝ)/(d:ℝ)^2 + 1 ≤ (2*X/(T:ℝ)^(1-ε))*w (1+ε) d := by
  have h := tp.trans_le dp
  have dt : 0 < (d:ℝ) := by positivity
  have div : (1:ℝ) ≤ (X:ℝ)/(d:ℝ)^2 :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast dx)
  have r := Real.rpow_le_rpow (show (0:ℝ) ≤ T by positivity)
    (Nat.cast_le.mpr dp) (sub_nonneg.mpr ep)
  have e : (d:ℝ)^(1-ε)*(d:ℝ)^(1+ε) = (d:ℝ)^2 := by
    rw [← rpow_add dt,show 1-ε+(1+ε)=2 by ring,rpow_two]
  calc
    _ ≤ (2*X:ℝ)/(d:ℝ)^2 := by rw [mul_div_assoc];linarith
    _ = 2*(X:ℝ)/((d:ℝ)^(1-ε)*(d:ℝ)^(1+ε)) := by rw [e]
    _ ≤ 2*(X:ℝ)/((T:ℝ)^(1-ε)*(d:ℝ)^(1+ε)) := by gcongr
    _ = _ := by rw [div_mul_eq_div_div,Rankin.w,one_div,← div_eq_mul_inv]

lemma sparse_tree (tp : 0 < T) (ep : ε ≤ 1) (ok : good F (1+ε)) (pr : Envelope.Good Q) (L : ℕ)
    (s A : Finset ℕ) (sub : s ⊆ Q) (pat : Pattern s A)
    (mem : A ⊆ sample L Q)
    (high : ∀ n ∈ A, ∀ u ⊆ Q, P u < T → ¬∀ i < L, Blocks u n (1+i)) :
    (A.card:ℝ) ≤ (2*D Q/(T:ℝ)^(1-ε))*bill F (1+ε) s := by
  have p0 : 0 ≤ 2*(D Q:ℝ)/(T:ℝ)^(1-ε) := by positivity
  have ps : Envelope.Good s := fun q hq => pr q (sub hq)
  by_cases lo : T ≤ P s
  · have dx : (P s)^2 ≤ D Q := by
      have pq : P s ≤ P Q :=
        prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (pr q hq).1.pos)
      rw [D,mod_eq]
      exact (Nat.pow_le_pow_left pq _).trans (Nat.le_mul_of_pos_left _ (by decide))
    have hx : ∀ n ∈ A, n ≤ D Q := fun n hn => (mem_Ioc.mp (mem_filter.mp (mem hn)).1).2
    apply (one_class ps pat hx).trans
    apply (leaf ep tp lo dx).trans
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by unfold Rankin.w;positivity) (fund_one ..)) p0
  by_cases ha : A.Nonempty
  · have hs : valid (s.sup id) s := fun p hp => ⟨ps p hp,le_sup (f:=id) hp⟩
    obtain ⟨i,hi,miss⟩ : ∃ i < L, ∀ n ∈ A, ∀ p ∈ s, ¬Hit p n (1+i) := by
      obtain ⟨m,hm⟩ := ha
      by_contra! bad
      apply high m hm s sub (lt_of_not_ge lo)
      intro i hi
      obtain ⟨n,hn,q,hq,hit⟩ := bad i hi
      exact ⟨q,hq,Nat.ModEq.trans hit (pat n hn m hm q hq)⟩
    let V := fun q => A.filter (fun n => Hit q n (1+i))
    have cov : ∀ n ∈ A, ∃ q ∈ Q \ s, n ∈ V q := by
      intro n hn
      obtain ⟨q,hq,hit⟩ := (mem_filter.mp (mem hn)).2.2 i hi
      exact ⟨q,mem_sdiff.mpr ⟨hq,fun h => miss n hn q h hit⟩,mem_filter.mpr ⟨hn,hit⟩⟩
    have child (q : ℕ) (hq : q ∈ Q \ s) :
        ((V q).card:ℝ) ≤ (2*D Q/(T:ℝ)^(1-ε))*bill F (1+ε) (insert q s) := by
      obtain ⟨hq,fresh⟩ := mem_sdiff.mp hq
      have gr : P s < P (insert q s) := by
        rw [show P (insert q s) = q * P s from prod_insert fresh]
        exact lt_mul_of_one_lt_left (Branch.pos hs) (pr q hq).1.one_lt
      have top : V q ⊆ A := filter_subset ..
      have ch : Pattern (insert q s) (V q) := by
        intro n hn m hm p hp
        rcases mem_insert.mp hp with rfl|old
        · exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hn).2) (mem_filter.mp hm).2
        exact pat n (top hn) m (top hm) p old
      exact sparse_tree tp ep ok pr L _ _ (insert_subset_iff.mpr ⟨hq,sub⟩) ch (top.trans mem)
        (fun n hn => high n (top hn))
    calc
      _ ≤ ∑ q ∈ Q \ s, ((V q).card:ℝ) := coverCard V cov
      _ ≤ ∑ q ∈ Q \ s, (2*D Q/(T:ℝ)^(1-ε))*bill F (1+ε) (insert q s) :=
        sum_le_sum child
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left (conservation ok _) p0
        intro q hq
        exact ⟨(pr q (mem_sdiff.mp hq).1).1.pos,(mem_sdiff.mp hq).2⟩
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  exact mul_nonneg p0 (bill_nn ..)
termination_by T - P s
decreasing_by omega

lemma tree (ep : ε ≤ 1) (ok : good F (1+ε)) (pr : Envelope.Good Q) (L : ℕ)
    (s A : Finset ℕ) (sub : s ⊆ Q) (pat : Pattern s A)
    (mem : A ⊆ sample L Q) :
    (A.card:ℝ) ≤ (2*D Q/(least L:ℝ)^(1-ε))*bill F (1+ε) s := by
  apply sparse_tree (Price.pos L) ep ok pr L s A sub pat mem
  intro n _ u su lt blocks
  exact lt.not_ge (bound ⟨fun q hq => pr q (su hq),n,blocks⟩)

theorem upper (ep : 0 < ε) (small : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L, α L ≤ C/(least L:ℝ)^(1-ε) := by
  obtain ⟨F,ok⟩ := exists_good (show 1 < 1+ε by linarith)
  have cp := cost_pos F
  refine ⟨2*Rankin.cost F^F.card,by positivity,fun L => csSup_le (some_rate L) ?_⟩
  rintro _ ⟨Q,pr,rfl⟩
  have h := tree small ok pr L ∅ (sample L Q) (empty_subset _) (by simp [Pattern]) (Subset.refl _)
  rw [empty] at h
  have p := D_pos pr
  apply (div_le_iff₀ (by positivity : 0 < (D Q:ℝ))).mpr
  apply h.trans_eq
  ring

end
end ShiftGap.Price
