import SmoothKeep

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section
variable {d a : ℕ → ℕ} {F : Finset ℕ} {p n y k : ℕ} {D : Law ℕ}
  {L : Law Point} {M : ℝ}

def fee (n y k p : ℕ) (M : ℝ) :=
  (2*M)^k * ∏ r ∈ past p, cost (rate y r) k n

theorem pay (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (b : Bounds n (rate y) (past p) L)
    (hp : p.Prime) (ge : y ≤ p) (al : Allow d F p M) (kp : 0 < k) (a : ℕ → ℕ) :
    ∃ L', Bounds n (rate y) (insert p (past p)) L' ∧
      L.prob (gap d a F (past p)) - fee n y k p M ≤
        L'.prob (gap d a F (insert p (past p))) := by
  obtain ⟨D,hD⟩ := choose_even hp n
  refine ⟨_, step b (by simp : p ∉ past p) _
    (do_large ge hD (safe d a F p)) (rate_anti y hp) (rate_nn y p), ?_⟩
  have u := L.mono (fun x => keep (a := a) size hD x k)
  rw [L.sub,L.scale] at u
  refine le_trans ?_ u
  apply sub_le_sub_left
  rw [fee,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b k kp d a _ _ _ (fun _ hi => size _ (mem_filter.mp hi).1)
    (fun _ _ => raw_nn ..) al.1 al.2) (by positivity)

def expenses (n y m : ℕ) (order : ℕ → ℕ) (C : ℕ → ℝ) :=
  ∑ p ∈ past m \ past y, fee n y (order p) p (C p)

theorem run (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (b : Bounds n (rate y) (past y) L)
    (a : ℕ → ℕ) {order : ℕ → ℕ} {C : ℕ → ℝ} {m : ℕ} (ge : y ≤ m)
    (caps : ∀ p ∈ past m \ past y, Allow d F p (C p) ∧ 0 < order p) :
    ∃ L', Bounds n (rate y) (past m) L' ∧
      L.prob (gap d a F (past y)) - expenses n y m order C ≤ L'.prob (gap d a F (past m)) := by
  induction m, ge using Nat.le_induction with
  | base => exact ⟨L,b,by simp [expenses]⟩
  | succ p ge ih =>
    by_cases hp : p.Prime
    · rw [past_new hp] at caps ⊢
      have no : p ∉ past y := by simp [ge.not_gt]
      have split : insert p (past p) \ past y = insert p (past p \ past y) := by
        ext r
        by_cases e : r = p
        · simp [e,no]
        simp [e]
      rw [split] at caps
      obtain ⟨A,ba,ga⟩ := ih (fun r hr => caps _ (mem_insert_of_mem hr))
      obtain ⟨ok,kp⟩ := caps _ (mem_insert_self ..)
      obtain ⟨B,bb,gb⟩ := pay size ba hp ge ok kp a
      refine ⟨B,bb,?_⟩
      rw [expenses,past_new hp,split,sum_insert (by simp : p ∉ past p \ past y),←expenses]
      linarith
    rw [past_same hp] at caps
    simpa only [expenses,past_same hp] using ih caps

theorem impossible {x : Point} (size : ∀ i ∈ F, 1 < d i ∧ d i < n)
    (cover : ∀ t : ℕ, ∃ i ∈ F, t ≡ a i [MOD d i]) : ¬gap d a F (past n) x := by
  intro g
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset x (fun p => p^n) (past n)
    (fun p hp => pow_ne_zero _ (in_past.mp hp).2.ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (in_past.mp hp).2 (in_past.mp hq).2).mpr ne).pow n n)
  obtain ⟨i,hi,t⟩ := cover u
  apply g i hi (sub_past (size i hi).2)
  intro p hp
  exact (mod_down (val_lt (size i hi) p).le (hu p hp).symm).trans
    (t.of_dvd (component p (by have := size i hi; omega)))

theorem cover_gap (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (b : Bounds n (rate y) (past y) L)
    {order : ℕ → ℕ} {C : ℕ → ℝ} (ge : y ≤ n)
    (caps : ∀ p ∈ past n \ past y, Allow d F p (C p) ∧ 0 < order p)
    (cover : ∀ t : ℕ, ∃ i ∈ F, t ≡ a i [MOD d i]) :
    L.prob (gap d a F (past y)) ≤ expenses n y n order C := by
  obtain ⟨B,_,g⟩ := run size b a ge caps
  apply sub_nonpos.mp
  refine g.trans ?_
  simp only [Law.prob,flag_no (impossible size cover),Law.zero,le_refl]

#print axioms cover_gap
end
end Protected.Moment
