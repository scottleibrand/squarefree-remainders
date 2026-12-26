import TripleCluster

/-! Combine the two possible sources of a large number of affected shifts. -/
namespace PairBound.Triple
open Finset
open scoped Classical

variable {S T : Finset ℕ} {a b c n n' q r t Q V U W R L Z H X M k j i d l : ℕ}
open ShiftGap

lemma huge_count (rp : 0 < R) (size : ∀ n ∈ S, n ≤ R^(709*k))
    (obs : ∀ n ∈ S, huge k R n) :
    S.card ≤ (R+1)*R^(423*k) := by
  let F := fun a => S.filter (fun n => a < n ∧ ∃ q > R^(286*k), q^2 ∣ n-a)
  have cover (n : ℕ) (hn : n ∈ S) : ∃ a ∈ Icc 0 R, n ∈ F a := by
    obtain ⟨a,ar,hit⟩ := obs n hn
    exact ⟨a,mem_Icc.mpr ⟨Nat.zero_le _,ar⟩,mem_filter.mpr ⟨hn,hit⟩⟩
  have per (a : ℕ) : ((F a).card:ℝ) ≤ (R:ℝ)^(423*k) := by
    apply (largeOne (t:=a) (X:=R^(709*k)) (B:=R^(286*k)) (by positivity)
      (fun n h => ⟨size n (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans
    push_cast
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add,
      show 423*k+286*k=709*k by omega]
  have cnt := (coverCard F cover).trans (sum_le_sum (s:=Icc 0 R) (fun a _ => per a))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.sub_zero] at cnt
  exact_mod_cast cnt

theorem burst (s : Deck k j R) (e : 6*l = 137*k)
    (size : ∀ n ∈ S, R < n ∧ n ≤ R^(709*k))
    (many : ∀ n ∈ S, 298*k < (marked l R n).card) :
    S.card ≤ R^(423*k+37) := by
  have big := s.big
  let A := S.filter (huge k R)
  let B := S.filter fun n => ¬huge k R n
  have a : A.card ≤ R^(423*k+36) := by
    apply (huge_count s.pos (fun n hn => (size n (mem_filter.mp hn).1).2)
      (fun _ h => (mem_filter.mp h).2)).trans
    rw [mul_comm,pow_add]
    exact Nat.mul_le_mul_left _ (le_trans (by nlinarith : R+1 ≤ R^2)
      (Nat.pow_le_pow_right s.pos (by decide)))
  have sub : B ⊆ S := filter_subset ..
  have h (n) (hn : n ∈ B) := cluster (by omega) (size n (sub hn)).1 (mem_filter.mp hn).2
    e (many n (sub hn))
  choose! f mem ok using h
  have b : B.card ≤ R^(423*k+36) := by
    apply (card_le_mul_card_image_of_maps_to mem (R^(423*k+29)) ?_).trans
    · apply (Nat.mul_le_mul_left _ (keys_bound s)).trans
      rw [← pow_add]
    rintro ⟨i,a,b,c⟩ ha
    let U := B.filter fun n => f n = (i,a,b,c)
    have g (n) (hn : n ∈ U) : matchKey R n (i,a,b,c) := by
      rw [← show f n = _ from (mem_filter.mp hn).2]
      exact ok n (mem_filter.mp hn).1
    change U.card ≤ _
    rcases U.eq_empty_or_nonempty with empty|⟨n,hn⟩
    · simp [empty]
    obtain ⟨ab,bc,ac,_⟩ := g n hn
    simp only [keys,mem_product,mem_Ico,mem_Icc] at ha
    exact all s ha.1.1 ab bc ac ha.2.1.2 ha.2.2.1.2 ha.2.2.2.2
      (fun n h => size n (sub (mem_filter.mp h).1)) (fun n h => (g n h).2.2.2)
  rw [← card_filter_add_card_filter_not (s:=S) (huge k R)]
  apply (Nat.add_le_add a b).trans
  rw [← two_mul,pow_succ' R (423*k+36)]
  exact Nat.mul_le_mul_right _ (by omega)

end PairBound.Triple
