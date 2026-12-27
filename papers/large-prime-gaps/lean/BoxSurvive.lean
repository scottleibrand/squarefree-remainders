import BoxUpdate

namespace Protected
open Finset Real
open scoped Classical
noncomputable section
variable {A : ℕ → Axis} {n q : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {D : Law ℕ}
  {V : ℕ → ℝ} {L : Law Point}

theorem advance (st : State A n a F (past q) V L)
    (nz : ∀ d ∈ F, 1 < d) (size : ∀ d ∈ F, d < n) (rd : Reads (A q) q n D)
    (limit : 4 * (∑ d ∈ active F q, ∑ e ∈ active F q, risk A q d e) ≤ V q) :
    State A n a F (insert q (past q)) V (L.bind (change A n a F q D)) := by
  constructor
  · have small (d) (hd : d ∈ F) : d.factorization q ≤ n :=
      ((Nat.factorization_lt q (by have := nz d hd; omega : d ≠ 0)).trans (size d hd)).le
    exact fun d hd e he => grow_hit st rd hd he (small d hd) (small e he)
  have h := L.mono (fun x => fiber_keep (a := a) size rd x)
  rw [L.sub,L.scale] at h
  rw [sum_insert (by simp : q ∉ past q)]
  refine le_trans ?_ h
  have s := st.survives
  unfold Law.prob at s
  linarith only [demand_sq st,s,limit]

lemma start_state (nz : ∀ d ∈ F, 1 < d) :
    State A n a F (past 0) V (Law.point (fun _ => 0)) := by
  have z : past 0 = ∅ := by simp [past]
  rw [z]
  constructor
  · intro d _ e _
    rw [joint,prod_empty]
    exact flag_le _
  have g : good A n a F ∅ (fun _ => 0) := by
    refine ⟨by simp,fun d hd sub => ?_⟩
    have h := nz d hd
    have f : d.minFac ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h.ne',Nat.minFac_dvd d,by omega⟩
    exact (notMem_empty _ (sub f)).elim
  rw [sum_empty,sub_zero]
  exact (flag_yes g).symm.le

theorem traverse (nz : ∀ d ∈ F, 1 < d) (size : ∀ d ∈ F, d < n)
    {b K X : ℝ} (hb : Budget b) (hk : 0 < K) (m : ℕ)
    (valid : ∀ p ∈ past m, Legal (A p) p)
    (big : ∀ d ∈ F, X + charge A b (past m) ≤ log d) :
    ∃ L, State A n a F (past m) (quota b K X) L := by
  induction m with
  | zero => exact ⟨_,start_state nz⟩
  | succ q ih =>
    by_cases pr : q.Prime
    · rw [past_new pr] at valid big ⊢
      have big' (d) (hd : d ∈ F) : X + charge A b (past q) ≤ log d :=
        (add_le_add_right (charge_mono A hb (subset_insert ..)) X).trans (big d hd)
      obtain ⟨L,st⟩ := ih (fun p h => valid p (mem_insert_of_mem h)) big'
      obtain ⟨D,rd⟩ := axis_law (valid q (mem_insert_self ..)) n
      refine ⟨_,advance st nz size rd ?_⟩
      exact grid pr valid hb hk (active F q) (fun _ h => (mem_filter.mp h).2)
        (fun d h => big d (mem_filter.mp h).1)
    rw [past_same pr] at valid big ⊢
    exact ih valid big

/-- A survivor for every finite product, represented using its prime coordinates. -/
theorem protected_product {b : ℝ} (hb : Budget b) :
    ∃ X : ℝ, 0 < X ∧ ∀ (n : ℕ) (A : ℕ → Axis) (a : ℕ → ℕ) (F : Finset ℕ),
    (∀ p ∈ past n, Legal (A p) p) →
    (∀ d ∈ F, 1 < d) → (∀ d ∈ F, d < n) →
    (∀ d ∈ F, X + charge A b (past n) ≤ log d) →
    ∃ x, good A n a F (past n) x := by
  obtain ⟨K,X,hk,hX,v⟩ := small_quota hb
  refine ⟨X,hX,fun n A a F valid nz size big => ?_⟩
  obtain ⟨L,h⟩ := traverse (a := a) nz size hb hk n valid big
  exact L.witness ((sub_pos.mpr (v _)).trans_le h.survives)

#print axioms protected_product
end
end Protected
