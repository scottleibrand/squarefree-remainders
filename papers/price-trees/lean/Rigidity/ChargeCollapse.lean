import Rigidity.ChargeLimit

namespace Rigidity
open Finset Module
open scoped Classical
noncomputable section

variable {k r m : ℕ} (F : LooseFlag k r) {b : ℝ}

def looseTail (b : ℝ) (i : Fin (r+1)) :=
  if h : i.val < r then F.time ⟨i.val+1,by omega⟩ else b

private theorem terminal_live (hb : 0 < b) (ha : approximateCharge F b 0) :
    b < F.time (Fin.last r) := by
  by_contra! he
  let V := diagonalLine k ⊔ ⨆ i : Fin (r+1), ⨆ _ : i < Fin.last r, F.V i
  have hv : V < F.V (Fin.last r) := by
    cases r with
    | zero =>
      have h : V ≤ diagonalLine k := sup_le le_rfl
        (iSup₂_le fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim)
      exact h.trans_lt (F.aboveDiagonal _)
    | succ n =>
      let t : Fin (n+2) := ⟨n,by omega⟩
      have h : V ≤ F.V t := sup_le (F.aboveDiagonal _).le
        (iSup₂_le fun i hi => F.growing.monotone (show i ≤ t by change i.val ≤ n; change i.val < n+1 at hi; omega))
      exact h.trans_lt (F.growing (show t < Fin.last (n+1) from Nat.lt_succ_self _))
  let W i := F.V i ⊓ V
  have wm : Monotone W := fun _ _ h => inf_le_inf_right _ (F.growing.monotone h)
  have ws (i) : diagonalLine k ≤ W i ∧ W i ≤ F.V i :=
    ⟨le_inf (F.aboveDiagonal i).le le_sup_left,inf_le_left⟩
  have ht : W (Fin.last r) = V := inf_eq_right.mpr hv.le
  have hp : 0 < ((finrank ℚ (F.V (Fin.last r)) - finrank ℚ (W (Fin.last r)) : ℕ):ℝ) := by
    rw [ht]
    exact_mod_cast Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt hv)
  have e := ha.2.2 W wm ws
  rw [add_zero] at e
  apply (mul_pos hb hp).not_ge
  refine e.trans (sum_nonpos fun i _ => ?_)
  by_cases hi : i = Fin.last r
  · subst i
    simp [le_antisymm he ha.1]
  have hl := (Fin.le_last i).lt_of_ne hi
  have heq : W i = F.V i := inf_eq_left.mpr (le_sup_of_le_right (le_iSup₂_of_le i hl le_rfl))
  rw [heq,Nat.sub_self,Nat.cast_zero,sub_zero]
  have hz : partitionEntropy (F.law i) (fun x y => liftBits x - liftBits y ∈ F.V i) = 0 := by
    unfold partitionEntropy
    rw [neg_eq_zero]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : liftBits x ∈ F.V i
    · have h : blockMass (F.law i) (fun x y => liftBits x - liftBits y ∈ F.V i) x = 1 := by
        refine (sum_congr rfl (fun y _ => ?_)).trans (F.total i)
        by_cases hy : liftBits y ∈ F.V i
        · simp [Submodule.sub_mem _ hx hy]
        simp [F.supported i y hy]
      rw [h,Real.log_one,mul_zero]
    rw [F.supported i x hx,zero_mul]
  simp [hz]

private def live (b : ℝ) := univ.filter fun i => looseTail F b i < F.time i

private theorem live_strict (i j : Fin (r+1)) (hi : i ∈ live F b) (hij : i < j) :
    F.time j < F.time i := by
  have lt := (mem_filter.mp hi).2
  unfold looseTail at lt
  rw [dite_eq_left (show i.val < r by omega)] at lt
  exact (F.descending (show (⟨i.val+1,by omega⟩ : Fin (r+1)) ≤ j from hij)).trans_lt lt


private theorem live_rep (hl : b < F.time (Fin.last r)) (i : Fin (r+1)) :
    ∃ j ∈ live F b, i ≤ j ∧ F.time j = F.time i := by
  let S := univ.filter fun j => F.time j = F.time i
  have hi : i ∈ S := by simp [S]
  let j := S.max' ⟨i,hi⟩
  have hj : j ∈ S := max'_mem _ _
  have eq := (mem_filter.mp hj).2
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,le_max' S i hi,eq⟩
  unfold looseTail
  split
  · rename_i h
    let z : Fin (r+1) := ⟨j.val+1,by omega⟩
    have lt : j < z := Nat.lt_succ_self _
    refine (F.descending lt.le).lt_of_ne ?_
    intro e
    exact lt.not_ge (le_max' S z (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  · exact hl.trans_le (F.descending (Fin.le_last j))

private theorem live_gap (hl : b < F.time (Fin.last r)) (e : Fin (m+1) ↪o Fin (r+1))
    (he : Set.range e = ↑(live F b)) (i : Fin (m+1)) (hi : i.val < m) :
    looseTail F b (e i) = F.time (e ⟨i.val+1,by omega⟩) := by
  let j : Fin (m+1) := ⟨i.val+1,by omega⟩
  have lt : e i < e j := e.strictMono (Nat.lt_succ_self _)
  have lr : (e i).val < r := by omega
  let z : Fin (r+1) := ⟨(e i).val+1,by omega⟩
  obtain ⟨a,ha,hza,heq⟩ := live_rep F hl z
  obtain ⟨l,rfl⟩ : a ∈ Set.range e := he.symm ▸ (show a ∈ (↑(live F b) : Set _) from ha)
  have hil : i < l := e.lt_iff_lt.mp ((show e i < z from Nat.lt_succ_self _).trans_le hza)
  have hjl : j ≤ l := hil
  have hzj : z ≤ e j := lt
  rw [looseTail,dite_eq_left lr]
  exact le_antisymm (heq.symm.trans_le (F.descending (e.monotone hjl))) (F.descending hzj)

private theorem compress_live (hb : 0 < b) (ha : approximateCharge F b 0)
    (e : Fin (m+1) ↪o Fin (r+1)) (he : Set.range e = ↑(live F b)) :
    ∃ G : EntropyFlag k m, chargedEntropy G b := by
  have hl := terminal_live F hb ha
  have hm (i) : e i ∈ live F b := by
    change e i ∈ (↑(live F b) : Set _)
    rw [← he]
    exact Set.mem_range_self _
  have last : e (Fin.last m) = Fin.last r := by
    have h : Fin.last r ∈ Set.range e := by
      rw [he]
      exact mem_filter.mpr ⟨mem_univ _,by simpa [looseTail] using hl⟩
    obtain ⟨i,hi⟩ := h
    exact Fin.last_le_iff.mp (hi ▸ e.monotone (Fin.le_last i))
  let G : EntropyFlag k m := {
    V := fun i => F.V (e i)
    aboveDiagonal := fun i => F.aboveDiagonal _
    growing := F.growing.comp e.strictMono
    generated := fun i => F.generated _
    time := fun i => F.time (e i)
    timeRange := fun i => F.timeRange _
    descending := fun i j hij => live_strict F _ _ (hm i) (e.strictMono hij)
    law := fun i => F.law (e i)
    nonneg := fun i => F.nonneg _
    total := fun i => F.total _
    supported := fun i => F.supported _ }
  have gl (i) : stageLength G b i = F.time (e i) - looseTail F b (e i) := by
    unfold stageLength
    by_cases hi : i.val < m
    · rw [dite_eq_left hi,live_gap F hl e he i hi]
    have hi' : i = Fin.last m := Fin.ext (by change i.val = m; omega)
    rw [dite_eq_right hi,hi']
    simp [G,last,looseTail]
  refine ⟨G,hb.le,by simpa [G,last] using hl,by simpa [G,last] using ha.2.1,?_⟩
  intro W hW
  let U j := diagonalLine k ⊔ ⨆ i, ⨆ _ : e i ≤ j, W i
  have um : Monotone U := by
    intro j l h
    unfold U
    apply sup_le_sup le_rfl
    refine iSup₂_le fun i hi => ?_
    exact le_iSup₂_of_le i (le_trans hi h) le_rfl
  have us (j) : diagonalLine k ≤ U j ∧ U j ≤ F.V j :=
    ⟨le_sup_left,sup_le (F.aboveDiagonal _).le
      (iSup₂_le fun i hi => (hW.2 i).2.trans (F.growing.monotone hi))⟩
  have uw (i) : U (e i) = W i := le_antisymm
    (sup_le (hW.2 i).1 (iSup₂_le fun j hj => hW.1 (e.le_iff_le.mp hj)))
    (le_sup_of_le_right (le_iSup₂_of_le i le_rfl le_rfl))
  have h := ha.2.2 U um us
  rw [add_zero,← last,uw] at h
  refine h.trans_eq (Eq.symm ?_)
  unfold entropySurplus
  refine sum_of_injOn e e.injective.injOn (fun _ _ => mem_univ _) ?_ ?_
  · intro j _ hj
    have hj' : j ∉ live F b := by simpa [he] using hj
    have ht : looseTail F b j = F.time j := by
      refine le_antisymm ?_ (le_of_not_gt fun g => hj' (mem_filter.mpr ⟨mem_univ _,g⟩))
      unfold looseTail
      split
      · exact F.descending (Nat.le_succ _)
      · exact ha.1.trans (F.descending (Fin.le_last _))
    rw [show (if h : j.val < r then F.time ⟨j.val+1,by omega⟩ else b) = F.time j from ht,
      sub_self,zero_mul]
  · intro i _
    rw [gl,uw]
    rfl

theorem entropyNecessity_of_loose (h : looseNecessity k) : entropyNecessity k := by
  intro b c hb hbc hc
  obtain ⟨r,F,hF⟩ := charge_limit h hb hbc hc
  have hpos : 0 < (live F b).card := card_pos.mpr ⟨Fin.last r,by
    exact mem_filter.mpr ⟨mem_univ _,by simpa [looseTail] using terminal_live F hb hF⟩⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨m,compress_live F hb hF _ ((live F b).range_orderEmbOfFin hm)⟩

end
end Rigidity
