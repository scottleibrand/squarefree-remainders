import NearSaving

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment Branch PairBound Law.Far
open scoped Classical
noncomputable section

variable {δ : ℝ}

theorem all_families_of_cost (h : LowCost) (zero : θ = 0) (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, extreme δ L := by
  have lg : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [h zero (show 0 < δ/4*log 2 by positivity),
    large (by linarith : 0 < δ-2*(δ/4)) 4] with L cheap u
  have lp := Price.pos L
  have small : (least L:ℝ) ≤ size L (δ/4) := by
    rw [←log_le_log_iff (by positivity) (size_pos ..),size,log_rpow (by positivity),log_pow]
    unfold value at cheap
    linarith
  obtain ⟨a,ha,g,b⟩ := primitive L
  refine ⟨least L,a,lp,?_,ha,g,b⟩
  push_cast
  rw [show δ=δ-2*(δ/4)+2*(δ/4) by ring,Price.add,twice]
  exact mul_le_mul u (pow_le_pow_left₀ (by positivity) small 2) (by positivity) (size_pos ..).le

theorem all_families (h : Adequate copiesAt) (zero : θ = 0) (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, extreme δ L :=
  all_families_of_cost (low_cost h) zero dp

theorem throughout_of_cost (h : LowCost) (zero : θ = 0) (dp : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∃ M a : ℕ, 0 < M ∧ (M:ℝ) ≤ (X:ℝ)^δ ∧ a.Coprime M ∧
      ∀ n ≤ X, n ≡ a [MOD M] → failure n := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (all_families_of_cost h zero dp)
  filter_upwards [eventually_ge_atTop (2^N)] with X x
  have xp := (by positivity : 0 < (2:ℕ)^N).trans_le x
  let L := Nat.log 2 X
  obtain ⟨d,a,p,b,_,co,g⟩ := t L (Nat.le_log_of_pow_le (by decide) x)
  refine ⟨4*d^2,a,by positivity,b.trans ?_,co,fun n hn => g n (hn.trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) X).le)⟩
  exact rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 xp.ne') dp.le

theorem throughout (h : Adequate copiesAt) (zero : θ = 0) (dp : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∃ M a : ℕ, 0 < M ∧ (M:ℝ) ≤ (X:ℝ)^δ ∧ a.Coprime M ∧
      ∀ n ≤ X, n ≡ a [MOD M] → failure n :=
  throughout_of_cost (low_cost h) zero dp

theorem windows (h : Adequate copiesAt) (zero : θ = 0) (dp : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
      ∃ n : ℕ, b < n ∧ n ≤ b+r ∧ failure n := by
  filter_upwards [throughout h zero dp] with X u
  obtain ⟨M,a,p,w,_,g⟩ := u
  intro b r top enough
  obtain ⟨n,z,t,k⟩ := block_rep a M (b+1) p
  have bound : M ≤ r := Nat.cast_le.mp (w.trans enough)
  exact ⟨n,by omega,by omega,g n (by omega) k⟩

lemma window_pack {M X a b r k : ℕ} (p : 0 < M) (top : b+r ≤ X) (n : M*k ≤ r)
    (g : ∀ i ≤ X, i ≡ a [MOD M] → failure i) :
    k ≤ ((Ioc b (b+r)).filter failure).card := by
  obtain ⟨x,l,u,c⟩ := block_rep a M (b+1) p
  let f (i : ℕ) := x+M*i
  have inj : Function.Injective f := fun _ _ e => Nat.mul_left_cancel p (Nat.add_left_cancel e)
  have sub : (range k).image f ⊆ (Ioc b (b+r)).filter failure := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have t := (Nat.mul_le_mul_left M (mem_range.mp hi)).trans n
    rw [Nat.mul_succ] at t
    have lt : b < f i := by unfold f;omega
    have le : f i ≤ b+r := by unfold f;omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,le⟩,g _ (le.trans top)
      (Nat.ModEq.trans (by simp [Nat.ModEq,f] : f i ≡ x [MOD M]) c)⟩
  simpa [card_image_of_injective _ inj] using card_le_card sub

#print axioms all_families
#print axioms throughout
#print axioms windows
end
end ShiftGap.Price.Shortlist
