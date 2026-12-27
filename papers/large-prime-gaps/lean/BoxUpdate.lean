import BoxState

namespace Protected
open Finset
open scoped Classical
noncomputable section
variable {A : ℕ → Axis} {n q : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {D : Law ℕ}
  {V : ℕ → ℝ} {L : Law Point}

lemma fiber_hit (rd : Reads (A q) q n D) {d e : ℕ}
    (sd : d.factorization q ≤ n) (se : e.factorization q ≤ n) (x : Point) :
    (change A n a F q D x).prob (both a (insert q (past q)) d e) ≤
      prior q (A q) (d.factorization q) (e.factorization q) *
        flag (both a (past q) d e x) := by
  let P := permitted A n a F q x
  let hit (r : ℕ) := both a (insert q (past q)) d e (Function.update x q r)
  change (D.boost P).prob hit ≤ _
  by_cases g : both a (past q) d e x
  · rw [flag_yes g,mul_one,prior]
    split
    · exact D.boost_max P _
    refine (D.boost_upper P hit).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rcases le_total (d.factorization q) (e.factorization q) with h|h
    · rw [max_eq_right h]
      exact (D.prob_mono (fun r (hr : hit r) => ((seen_iff ..).mp hr.2).2)).trans
        (rd.2.2 _ se (a e))
    rw [max_eq_left h]
    exact (D.prob_mono (fun r (hr : hit r) => ((seen_iff ..).mp hr.1).2)).trans
      (rd.2.2 _ sd (a d))
  have z (r) : ¬ hit r := fun hr => g ⟨((seen_iff ..).mp hr.1).1,((seen_iff ..).mp hr.2).1⟩
  rw [flag_no g,mul_zero]
  simp only [Law.prob,flag_no (z _),Law.zero,le_refl]

lemma grow_hit (st : State A n a F (past q) V L) (rd : Reads (A q) q n D)
    {d e : ℕ} (hd : d ∈ F) (he : e ∈ F)
    (sd : d.factorization q ≤ n) (se : e.factorization q ≤ n) :
    (L.bind (change A n a F q D)).prob (both a (insert q (past q)) d e) ≤
      joint A (insert q (past q)) d e := by
  have t := L.mono (fun x => fiber_hit (a := a) (F := F) rd sd se x)
  rw [L.scale] at t
  rw [joint,prod_insert (by simp : q ∉ past q)]
  exact t.trans (mul_le_mul_of_nonneg_left (st.hits d hd e he) (prior_pos ..))

lemma fiber_keep (size : ∀ d ∈ F, d < n) (rd : Reads (A q) q n D) (x : Point) :
    flag (good A n a F (past q) x) - 4 * demand A a F q x ^ 2 ≤
      (change A n a F q D x).prob (good A n a F (insert q (past q))) := by
  by_cases g : good A n a F (past q) x
  · rw [flag_yes g]
    have p := D.boost_save (permitted A n a F q x) (permit_lower size rd x)
    exact p.trans ((D.boost _).prob_mono
      (Q := fun r => good A n a F (insert q (past q)) (Function.update x q r))
      (fun _ h => extend_good g h))
  rw [flag_no g]
  exact (show 0 - 4 * demand A a F q x ^ 2 ≤ 0 by nlinarith).trans (Law.prob_nn ..)

theorem demand_sq (st : State A n a F (past q) V L) :
    L.E (fun x => demand A a F q x ^ 2) ≤ ∑ d ∈ active F q, ∑ e ∈ active F q, risk A q d e := by
  have eq (x : Point) :
      demand A a F q x ^ 2 = ∑ d ∈ active F q, ∑ e ∈ active F q,
        w A q d * w A q e * flag (both a (past q) d e x) := by
    rw [demand,sq,sum_mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
    rw [mul_mul_mul_comm,flag_mul,both]
  simp_rw [eq,L.sum,L.scale]
  refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  exact mul_le_mul_of_nonneg_left (st.hits d (mem_filter.mp hd).1 e (mem_filter.mp he).1)
    (mul_nonneg (w_nn ..) (w_nn ..))

#print axioms demand_sq
end
end Protected
