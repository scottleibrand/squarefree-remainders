import Rigidity.MarginalStep

namespace Rigidity
open Finset Real
noncomputable section

theorem capMultiple {rs : BlockRows} (h : rs.length ≤ 31) (q : ℕ) :
    treeDen^(31-rs.length) ∣ capacities rs q := by
  induction rs generalizing q with
  | nil =>
    rw [capacities]
    split
    · exact dvd_zero _
    · exact dvd_refl _
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    rw [List.length_cons] at h ⊢
    rw [capacities,capUpdate]
    have ht : treeDen^(31-(rs.length+1)) * treeDen = treeDen^(31-rs.length) := by
      rw [← pow_succ,show 31-(rs.length+1)+1 = 31-rs.length by omega]
    split
    · apply Nat.dvd_div_of_mul_dvd
      rw [mul_comm,ht]
      clear * - ih h
      generalize (fun u p => if treeBelow u q then p else 0) = pay
      induction ps generalizing w with
      | nil => exact dvd_zero _
      | cons x xs hx =>
        rw [mergeSum]
        exact dvd_add (dvd_mul_of_dvd_left (Nat.dvd_sub (ih (by omega) _) (ih (by omega) _)) _) (hx _)
    · exact dvd_trans (pow_dvd_pow _ (by omega)) (ih (by omega) _)

theorem merge_multiple {rs : BlockRows} (h : rs.length < 31) (pay : ℕ → ℕ → ℕ)
    (w : ℕ) (ps : List ℕ) : treeDen ∣ mergeSum (capacities rs) pay w ps := by
  have hi (u) : treeDen ∣ capacities rs u :=
    dvd_trans (dvd_pow_self _ (by omega : 31-rs.length ≠ 0)) (capMultiple h.le u)
  induction ps generalizing w with
  | nil => exact dvd_zero _
  | cons p ps ih =>
    rw [mergeSum]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.dvd_sub (hi w) (hi _)) _) (ih _)

variable {rs : BlockRows}
def trieMean (r : ReverseProcess TrieState) (f : TrieState → ℝ) : ℝ :=
  ∑ x, r.p x * f (r.state x)

def meansMatch (rs : BlockRows) : Prop :=
  ∀ q, (capacities rs q:ℝ) = massDen *
    trieMean (trieRun rs) (fun s => (vacancy s q:ℝ))

private theorem cap_order (hc : cleanRows rs) (hm : meansMatch rs) (q : ℕ) :
    capacities rs (q/2) ≤ capacities rs q := by
  suffices hh : (capacities rs (q/2):ℝ) ≤ capacities rs q from by exact_mod_cast hh
  rw [hm,hm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (trieVacancy_mono hc x q))
    ((trieRun rs).nonneg x)

theorem merge_mean (hc : cleanRows rs) (hm : meansMatch rs)
    (pay : ℕ → ℕ → ℕ) (w : ℕ) (ps : List ℕ) :
    (mergeSum (capacities rs) pay w ps:ℝ) = massDen *
      trieMean (trieRun rs) (fun s => (mergeSum (vacancy s) pay w ps:ℝ)) := by
  induction ps generalizing w with
  | nil => simp [mergeSum,trieMean]
  | cons p ps ih =>
    rw [mergeSum,Nat.cast_add,Nat.cast_mul,clearPart,Nat.cast_sub (cap_order hc hm _),hm,hm,ih]
    unfold trieMean
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [mergeSum,Nat.cast_add,Nat.cast_mul,clearPart,Nat.cast_sub (trieVacancy_mono hc _ _)]
    ring


theorem trie_capacities (hc : cleanRows rs) (hl : rs.length ≤ 31) : meansMatch rs := by
  induction rs with
  | nil =>
    intro q
    rw [capacities,trieRun,trieMean]
    change _ = _ * ∑ _x : Unit, (1:ℝ) * vacancy (fun _ => none) q
    by_cases h : q = 0 <;> simp [h,vacancy,Nat.pos_of_ne_zero]
  | cons e rs ih =>
    obtain ⟨w,ps⟩ := e
    intro q
    have hc' := cleanRows_tail hc
    rw [List.length_cons] at hl
    have hm := ih hc' (by omega)
    have h0 := hc.2 (w,ps) List.mem_cons_self
    have hw : 0 < w := h0.1
    have hh : w < 32 := h0.2.1
    have hu : w ∉ rs.map Prod.fst := (List.nodup_cons.mp hc.1).1
    rw [capacities,capUpdate,trieRun]
    unfold trieMean
    rw [reverse_fixed_update (trieRun rs) (trieAction w ps) (fun s => (vacancy s q:ℝ)) (fun s b =>
        if treeBelow q w ∧ b then (0:ℝ) else vacancy s q)
      (by intro s b; simp only [trieAction,vacancy_update]; split <;> simp)]
    split
    next h =>
      have ha := merge_multiple (rs:=rs) (by omega)
        (fun u p => if treeBelow u q then p else 0) w ps
      rw [Nat.cast_div ha (by norm_num [treeDen]),merge_mean hc' hm,mul_div_assoc]
      congr 1
      unfold trieMean
      rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro x _
      have hv := trieVacancy_mono hc' x
      have hx := trie_unseen hc' x w hw hu
      dsimp only [trieAction]
      rw [ancestor_payment hv h.1 hh h.2,trie_prob hv hw hx h0.2.2]
      simp only [h.2, Bool.false_eq_true, and_false, ite_false, and_self, ite_true,
        Nat.cast_mul]
      ring
    next h =>
      rw [hm]
      congr 1
      unfold trieMean
      apply sum_congr rfl
      intro x _
      by_cases hq : q = 0
      · simp [hq,vacancy]
      have hu' : treeBelow q w ≠ true := fun e => h ⟨Nat.pos_of_ne_zero hq,e⟩
      simp only [hu',Bool.false_eq_true,false_and,ite_false]
      ring

end
end Rigidity
