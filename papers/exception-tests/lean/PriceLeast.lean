import PriceClass

/-! The least representable member of a progression and the total exception count. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open PairBound Law.Far


def success (n : ℕ) := ∃ e : ℕ, 2^e < n ∧ Squarefree (n-2^e)
def early (K m a : ℕ) := ∃ n ≤ m^K, n ≡ a [MOD m] ∧ success n

def short := ∃ K : ℕ, 0 < K ∧ ∀ m a : ℕ, 2 ≤ m → 2 ∣ m → Odd a → early K m a
def reduced := ∃ K : ℕ, 0 < K ∧ ∀ d a : ℕ, 0 < d → a%4 = 1 →
    a.Coprime (4*d^2) → early K (4*d^2) a

lemma ample (C : ℝ) (bp : β < 1) :
    ∃ k : ℕ, ∀ m : ℕ, 2 ≤ m → C*((m:ℝ)^(k+1))^β < (m:ℝ)^k := by
  have gap := sub_pos.mpr bp
  obtain ⟨k,w⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop C)).exists
  obtain ⟨j,hj⟩ := exists_nat_gt (((k:ℝ)+1)/ (1-β))
  have rate : (k:ℝ) + ((↑(j+1:ℕ):ℝ))*β ≤ (j:ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [(div_lt_iff₀ gap).mp hj]
  refine ⟨j,fun m hm => ?_⟩
  have p : (2:ℝ) ≤ m := by exact_mod_cast hm
  have g : 0 < (m:ℝ) := by linarith
  have lim := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by linarith) rate
  rw [rpow_add g,rpow_natCast,rpow_natCast,rpow_natCast_mul g.le] at lim
  exact (mul_lt_mul_of_pos_right (w.trans_le (pow_le_pow_left₀ (by norm_num) p k))
    (by positivity)).trans_le lim

lemma progression_test (h : saving) : short := by
  obtain ⟨β,bp,C,_,h⟩ := h
  obtain ⟨k,ok⟩ := ample C bp
  refine ⟨k+1,by omega,?_⟩
  intro m a mp even odd
  have p : 0 < m := by omega
  let g := fun i => a%m + m*i
  have eq (i) : g i ≡ a [MOD m] := by
    unfold g
    rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have top (i) (hi : i ∈ range (m^k)) : g i ≤ m^(k+1) := by
    have v := Nat.mul_le_mul_left m (mem_range.mp hi)
    rw [Nat.mul_succ] at v
    have low := Nat.mod_lt a p
    rw [pow_succ']
    unfold g
    omega
  have inj : Function.Injective g := fun _ _ e => Nat.mul_left_cancel p (Nat.add_left_cancel e)
  by_contra no
  have count := h (m^(k+1)) (by positivity) ((range (m^k)).image g)
    (by
      rintro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact top i hi) (by
      rintro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact ⟨Nat.odd_iff.mpr (Eq.trans ((eq i).of_dvd even) (Nat.odd_iff.mp odd)),
        fun e lt free => no ⟨g i,top i hi,eq i,e,lt,free⟩⟩)
  rw [card_image_of_injective _ inj,card_range,Nat.cast_pow,Nat.cast_pow] at count
  exact (ok m mp).not_ge count

lemma restrict (h : short) : reduced := by
  obtain ⟨K,kp,f⟩ := h
  exact ⟨K,kp,fun d a dp r _ => f _ a
    (by have := Nat.one_le_pow 2 d dp;omega)
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) (Nat.odd_iff.mpr (by omega))⟩

lemma force (h : reduced) : saving := by
  obtain ⟨K,kp,f⟩ := h
  by_contra fail
  obtain ⟨L,d,a,dp,sm,r,cop,loss⟩ := (families fail
    (show 0 < 1/(K:ℝ) by positivity)).exists
  obtain ⟨n,hn,hg,e,lt,free⟩ := f d a dp r cop
  have bound : (4*d^2)^K ≤ 2^L := by
    have ok := pow_le_pow_left₀ (Nat.cast_nonneg _) sm K
    unfold size at ok
    rw [← rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),rpow_one] at ok
    exact_mod_cast ok
  exact (loss n (hn.trans (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hg).2 e lt free

theorem progression_criterion : (saving ↔ short) ∧ (saving ↔ reduced) :=
  ⟨⟨progression_test,fun u => force (restrict u)⟩,⟨fun u => restrict (progression_test u),force⟩⟩

end
end ShiftGap.Price
