import Rigidity.CollisionMoment
import Rigidity.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An independent strict upper bound for every multiplicity at least two.
Delete a distinguishing element. The two remaining subsets determine the
deleted value, and the atom at the smaller sample absorbs its cost. -/
namespace Rigidity
open Finset Filter Real Topology
open scoped Classical

theorem atomWeight_erase {D : ℝ} {A : Finset ℕ} {i : ℕ}
    (hA : A ⊆ ambient D) (hi : i ∈ A) :
    atomWeight (ambient D) (A.erase i) = ((i : ℝ)-1) * atomWeight (ambient D) A := by
  have hm := hA hi
  have hp : 0 < (i : ℝ) := by
    exact_mod_cast (show 0 < i from (mem_Icc.mp hm).1)
  have hn : i ∉ ambient D \ A := by simp [hi]
  have hw : 1 - 1 / (i : ℝ) = (i-1 : ℝ) * (1 / (i : ℝ)) := by
    field_simp
  unfold atomWeight
  rw [sdiff_erase hm, prod_insert hn, hw,
    ← mul_prod_erase A (fun j : ℕ => (1:ℝ)/j) hi]
  ring

private abbrev CollisionCode := Σ _ : Finset ℕ, Finset ℕ × Finset ℕ

private noncomputable def codeBook (D : ℝ) (m : ℕ) : Finset CollisionCode :=
  (ambient D).powerset.sigma fun B =>
    let S := (B.filter fun j => m < j).powerset
    S ×ˢ S

private def decodeCollision (c : CollisionCode) : Finset ℕ :=
  insert ((∑ j ∈ c.2.2, j) - ∑ j ∈ c.2.1, j) c.1

private theorem distinguishing_pair {S : Finset ℕ} {k : ℕ} (hk : 2 ≤ k)
    (h : equalSums k S) : ∃ U V : Finset ℕ, U ⊆ S ∧ V ⊆ S ∧
      (∑ j ∈ U, j) = (∑ j ∈ V, j) ∧ ∃ i ∈ U, i ∉ V := by
  obtain ⟨L,s,hl,hs⟩ := h
  obtain ⟨U,hU,V,hV,hne⟩ := one_lt_card.mp (hk.trans hl)
  obtain ⟨hu,hsu⟩ := hs U hU
  obtain ⟨hv,hsv⟩ := hs V hV
  by_cases he : U ⊆ V
  · exact ⟨V,U,hv,hu,hsv.trans hsu.symm,not_subset.mp
      (fun h' => hne (Subset.antisymm he h'))⟩
  exact ⟨U,V,hu,hv,hsu.trans hsv.symm,not_subset.mp he⟩

private theorem collision_code {D : ℝ} {m k : ℕ} {A : Finset ℕ}
    (hk : 2 ≤ k) (hA : A ⊆ ambient D) (h : equalSums k (A.filter fun j => m < j)) :
    ∃ c ∈ codeBook D m, decodeCollision c = A ∧
      (m:ℝ) * atomWeight (ambient D) A ≤ atomWeight (ambient D) c.1 := by
  obtain ⟨U,V,hu,hv,hs,i,hi,hi'⟩ := distinguishing_pair hk h
  obtain ⟨ha,hmi⟩ := mem_filter.mp (hu hi)
  refine ⟨⟨A.erase i,U.erase i,V⟩, ?_, ?_, ?_⟩
  · refine mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset i A).trans hA), ?_⟩
    refine mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩
    · intro j hj
      obtain ⟨hne,hju⟩ := mem_erase.mp hj
      obtain ⟨hja,hjm⟩ := mem_filter.mp (hu hju)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hja⟩,hjm⟩
    · intro j hj
      obtain ⟨hja,hjm⟩ := mem_filter.mp (hv hj)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hi' (he ▸ hj),hja⟩,hjm⟩
  · have hh : (∑ j ∈ V, j) - (∑ j ∈ U.erase i, j) = i :=
      Nat.sub_eq_of_eq_add (hs.symm.trans (add_sum_erase U (fun j => j) hi).symm)
    change insert ((∑ j ∈ V, j) - (∑ j ∈ U.erase i, j)) (A.erase i) = A
    rw [hh,insert_erase ha]
  · change _ ≤ atomWeight (ambient D) (A.erase i)
    rw [atomWeight_erase hA ha]
    have hm : (m : ℝ) + 1 ≤ i := by exact_mod_cast (show m + 1 ≤ i from hmi)
    exact mul_le_mul_of_nonneg_right (by linarith) (atomWeight_nonneg D A)

theorem collision_count {k : ℕ} (hk : 2 ≤ k) (D : ℝ) (m : ℕ) :
    (m:ℝ) * logProb D (fun A => equalSums k (A.filter fun j => m < j)) ≤
      ∑ B ∈ (ambient D).powerset,
        atomWeight (ambient D) B * (4:ℝ)^((B.filter fun j => m < j).card) := by
  let s := (ambient D).powerset.filter fun A => equalSums k (A.filter fun j => m < j)
  have hex (A : Finset ℕ) : ∃ c : CollisionCode, A ∈ s →
      c ∈ codeBook D m ∧ decodeCollision c = A ∧
        (m:ℝ) * atomWeight (ambient D) A ≤ atomWeight (ambient D) c.1 := by
    by_cases ha : A ∈ s
    · obtain ⟨hs,h⟩ := mem_filter.mp ha
      obtain ⟨c,hc⟩ := collision_code hk (mem_powerset.mp hs) h
      exact ⟨c,fun _ => hc⟩
    · exact ⟨⟨∅,∅,∅⟩,fun h => (ha h).elim⟩
  let e := fun A => Classical.choose (hex A)
  have he (A : Finset ℕ) (ha : A ∈ s) :
      e A ∈ codeBook D m ∧ decodeCollision (e A) = A ∧
        (m:ℝ) * atomWeight (ambient D) A ≤ atomWeight (ambient D) (e A).1 :=
    Classical.choose_spec (hex A) ha
  unfold logProb
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ c ∈ codeBook D m, atomWeight (ambient D) c.1 := by
      apply sum_le_sum_of_injOn e
      · intro A hA B hB hab
        exact (he A hA).2.1.symm.trans
          ((congrArg decodeCollision hab).trans (he B hB).2.1)
      · intro c hc
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
        exact (he A ha).1
      · exact fun A ha => (he A ha).2.2
      · exact fun c _ _ => atomWeight_nonneg _ _
    _ = _ := by
      unfold codeBook
      rw [sum_sigma]
      apply sum_congr rfl
      intro B _
      simp only [sum_const, card_product, card_powerset, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow, show (2:ℝ) * 2 = 4 by norm_num,mul_comm]

/-- Along fifth powers at exponent 4/5 the open lower end is exactly n^4. -/
theorem collision_fifth {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    logProb ((n:ℝ)^5) (treeEvent k (4/5) ((n:ℝ)^5)) ≤ 1 / (n:ℝ) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hpow : ((n:ℝ)^5) ^ (4/5 : ℝ) = ↑(n^4 : ℕ) := by
    rw [← rpow_natCast_mul hn0.le 5, Nat.cast_pow]
    norm_num
  have hfilter : treeEvent k (4/5) ((n:ℝ)^5) =
      (fun A : Finset ℕ => equalSums k (A.filter fun i => n^4 < i)) := by
    funext A
    unfold treeEvent
    rw [hpow]
    simp only [Nat.cast_lt]
  rw [hfilter]
  have h := (collision_count hk ((n:ℝ)^5) (n^4)).trans (collisionMoment_sharp n hn)
  rw [Nat.cast_pow] at h
  rw [le_div_iff₀ hn0]
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)^3 by positivity)).mp
  rw [mul_one]
  convert h using 1
  ring

theorem treeGood_four_fifths_fails {k : ℕ} (hk : 2 ≤ k) : ¬ treeGood k (4/5) := by
  intro h
  have hD : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hbad : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto (h.2.2.comp hD) hu
    ((eventually_ge_atTop (1:ℕ)).mono fun n hn => collision_fifth hk n hn)
  exact (not_le.mpr zero_lt_one) hbad

/-- FGK's original closed-window threshold has a strict upper bound
without an entropy optimization or a transfer theorem. -/
theorem beta_le_four_fifths {k : ℕ} (hk : 2 ≤ k) : beta k ≤ 4/5 := by
  refine Real.sSup_le (fun c hc => ?_) (by norm_num)
  by_contra! h
  exact treeGood_four_fifths_fails hk (fgk_to_tree (by norm_num) h hc)

theorem beta_lt_one {k : ℕ} (hk : 2 ≤ k) : beta k < 1 :=
  (beta_le_four_fifths hk).trans_lt (by norm_num)

end Rigidity
