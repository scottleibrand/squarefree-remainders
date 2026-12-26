import RepresentationTransfer

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Unconditional periodic approximation, with a fixed spreading threshold
and the same exponent on the exceptional set as for single rows. -/

theorem deviations (t : Tail r B δ) (many : r ≤ m) (dp : 0 < δ)
    (per : cycle B T) (ep : 0 < ε) :
    globalCount (deviate B T (m+1) δ) (423/709+ε) := by
  let α : ℝ := 423/709+ε
  have ap : 1/2 ≤ α := by unfold α;linarith
  have pos : 0 ≤ α := by linarith
  have one (X : ℕ) (xp : 0 < X) : 1 ≤ (X:ℝ)^α :=
    one_le_rpow (by exact_mod_cast xp) pos
  obtain ⟨D,dpos,bd⟩ := row_count dp B ep
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ)
  have rp : 0 < R := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<1/δ) hR)
  have small : 1/(R:ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ dp).mp hR]
  obtain ⟨K,prep⟩ := eventually_atTop.mp (eventually_ready per.1 dp m R)
  let Y := 2^((K+1)*(2*width m))
  let F := (8:ℝ)^m/δ
  have fp : 0 < F := by unfold F;positivity
  refine ⟨(Y:ℝ) + 1 + F*D,by positivity,?_⟩
  intro X xp A up few
  have odd : ∀ n ∈ A, Odd n := fun n hn => (few n hn).1
  change size A ≤ _ * (X:ℝ)^α
  by_cases bound : Y ≤ X
  · obtain ⟨L,lb,le,limit⟩ := cut xp (Nat.succ_pos K) bound
    let U := A.filter (fun n => ¬ n ≤ 2^(width m*L))
    have low : K+1 ≤ width m*L := lb.trans (Nat.le_mul_of_pos_left _ (width_pos _))
    rw [Spread.Binary.budget,mul_assoc] at le
    have high : size U ≤ F*(D*(X:ℝ)^α) :=
      transfer t many rp small dp per ((Nat.succ_pos K).trans_le low)
        (fun j hj => prep j (by omega)) (bd X xp)
        (fun n hn => up n (mem_filter.mp hn).1) le
        (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
        (fun n hn => few n (mem_filter.mp hn).1)
    have eq : size A = size (A.filter (fun n => n ≤ 2^(width m*L))) + size U := by
      unfold size U
      rw [← Nat.cast_add,card_filter_add_card_filter_not]
    rw [eq]
    apply (add_le_add (first_part xp limit ap odd) high).trans
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Y) (zero_le_one.trans (one X xp))]
  have sub : A ⊆ Ioc 0 Y := fun n h => mem_Ioc.mpr ⟨(odd n h).pos,(up n h).trans (le_of_not_ge bound)⟩
  refine (size_mono sub).trans ?_
  rw [size,Nat.card_Ioc,Nat.sub_zero]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one X xp))
  linarith [mul_pos fp dpos]

lemma negligible_of_global {P : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → globalCount P (423/709+ε)) : negligible P := by
  intro ε ep
  obtain ⟨C,cp,bd⟩ := h ε ep
  exact ⟨C,cp,fun X xp => bd X xp _ (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_filter.mp h).2)⟩

theorem answer : claim := by
  obtain ⟨r,_,tail⟩ := tails
  refine ⟨fun B => ⟨_,common_cycle B⟩, r+1,Nat.succ_pos _,?_⟩
  rintro (_|m) le
  · omega
  intro η hp
  have dp : 0 < η/12 := by positivity
  obtain ⟨D,hD⟩ := tail _ dp
  refine ⟨D,fun B big T per => ?_⟩
  have h := negligible_of_global (fun _ ep => deviations (hD B big) (Nat.succ_le_succ_iff.mp le) dp per ep)
  unfold deviate at h
  rwa [show 12*(η/12) = η by ring] at h

end
end Representation
