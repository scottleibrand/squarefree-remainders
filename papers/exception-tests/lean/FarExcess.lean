import FarCount

/-! Bound the complete weighted cost of the two-prime boundary. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def lists (P : Finset ℕ) (T Y R : ℕ) (H : Finset ℕ) (n : ℕ) :=
  P.powerset.filter fun A => late (R^(T)) (R^(Y)) A ∧ present 2 (mask 1 H) A n

lemma reports_card (s : Grid T Y R) (cap : H.card ≤ R)
    (lo : ∀ a ∈ H, a < n) (hi : n ≤ R^(Y+T)) :
    (reports P 1 H n).card ≤ R^3 := by
  let cond (q a : ℕ) := a ∈ H ∧ q ∣ n-a
  apply (select H cond R _ _).trans
  · rw [pow_succ' R 2]
    exact Nat.mul_le_mul_left _ (cap.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  · intro q hq
    obtain ⟨a,ha,e⟩ := mem_image.mp (mem_filter.mp hq).2
    rw [one_mul] at e
    have div := (Nat.modEq_iff_dvd' (lo a ha).le).mp e
    exact ⟨a,ha,ha,(dvd_pow_self q (by decide : 2 ≠ 0)).trans div⟩
  intro a _ V _ obs
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · simp [e]
  have lt := lo a (obs q hq).1
  have sub : V ⊆ (n-a).divisors :=
    fun p hp => Nat.mem_divisors.mpr ⟨(obs p hp).2,by omega⟩
  exact (card_le_card sub).trans (s.tau _ (by omega) (by omega))

lemma list_card (s : Grid T Y R) (pr : Primes P) (cap : H.card ≤ R)
    (lo : ∀ a ∈ H, a < n) (hi : n ≤ R^(Y+T)) :
    (lists P T Y R H n).card ≤ R^9 := by
  let W := reports P 1 H n
  have size : W.card ≤ R^3 := reports_card s cap lo hi
  have sub : lists P T Y R H n ⊆
      (W ×ˢ W ×ˢ W).image (fun x => ({x.1,x.2.1,x.2.2} : Finset ℕ)) := by
    intro A ha
    obtain ⟨p,h,hit⟩ := mem_filter.mp ha
    have a := mem_powerset.mp p
    apply encode (fun q hq => mem_filter.mpr ⟨a hq,hit q hq⟩) (((small s h (pr.sub a)).trans (by decide)))
    by_contra! e
    have u := h.1
    rw [e,rad,prod_empty] at u
    exact u.not_ge (Nat.one_le_pow _ _ s.one)
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_product,card_product]
  exact (Nat.mul_le_mul size (Nat.mul_le_mul size size)).trans_eq (by ring)
lemma tally_bound (s : Grid T Y R) (pr : Primes P) (cap : H.card ≤ R)
    (lo : ∀ a ∈ H, a < n) (hi : n ≤ R^(Y+T)) :
    tally 2 (mask 1 H) (R^(T)) (R^(Y)) ∅ P n ≤
      if found T Y R n H then (R:ℝ)^10 else 0 := by
  have e : tally 2 (mask 1 H) (R^(T)) (R^(Y)) ∅ P n =
      ∑ A ∈ lists P T Y R H n, (2:ℝ)^A.card := by
    simp only [tally,lists,sum_filter,empty_union]
  rw [e]
  split
  · have u (A) (ha : A ∈ lists P T Y R H n) : (2:ℝ)^A.card ≤ R := by
      obtain ⟨p,h,_⟩ := mem_filter.mp ha
      apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (small s h (pr.sub (mem_powerset.mp p))))
      exact_mod_cast (show 2^2 ≤ R from le_trans (by decide) s.rp)
    apply (sum_le_sum u).trans
    rw [sum_const,nsmul_eq_mul,pow_succ (R:ℝ) 9]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_card s pr cap lo hi) (by positivity)
  next no =>
    have e : lists P T Y R H n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨p,h,g⟩ := mem_filter.mp ha
      exact no (locate s h (pr.sub (mem_powerset.mp p)) g lo hi)
    simp [e]

lemma excess (s : Grid T Y R) (pr : Primes P) (cap : H.card ≤ R)
    (meth : Method T Y R) (lo : ∀ a ∈ H, a < b) (hi : b+N ≤ R^(Y+T)+1) :
    spill 2 (mask 1 H) (R^(T)) (R^(Y)) ∅ P b (range N) ≤ (R:ℝ)^(Y+21) := by
  let I := (range N).filter (fun i => found T Y R (b+i) H)
  have u (i) (hi' : i ∈ range N) : b+i ≤ R^(Y+T) := by have := mem_range.mp hi';omega
  have size : I.card ≤ R^(Y+11) := by
    have inj : Set.InjOn (fun i => b+i) ↑I := fun _ _ _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injOn inj]
    apply all s meth _ _ cap
    · rintro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact u i (mem_filter.mp hi).1
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hi).2
  unfold spill
  apply (sum_le_sum (s:=range N) (fun i h => tally_bound s pr cap
    (fun a ha => (lo a ha).trans_le (Nat.le_add_right ..)) (u i h))).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e : (I.card:ℝ) ≤ (R:ℝ)^(Y+11) := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (R:ℝ)^10)).trans_eq (by rw [← pow_add])

end
end PairBound.Law.Far
