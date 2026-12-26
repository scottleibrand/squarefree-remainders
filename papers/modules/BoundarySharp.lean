import BoundaryDensity

/-! The constant two cannot be replaced by a smaller universal constant.
At 2^H+1 all singletons are possible. A pair works exactly when it
avoids the top position. We test only the size of the subtraction. -/
namespace Boundary
open BinaryLayer Finset
noncomputable section

lemma singles (H : ℕ) : (viable H 1 (2^H+1)).card = H := by
  have eq : viable H 1 (2^H+1) = layer H 1 := by
    apply filter_true_of_mem
    intro s hs
    obtain ⟨sub,len⟩ := layer_mem.mp hs
    obtain ⟨a,rfl⟩ := card_eq_one.mp len
    have le := (slots_mem.mp (sub (mem_singleton_self a))).2
    rw [value,sum_singleton]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) le)
  rw [eq,layer_card,Nat.choose_one_right]

lemma pairs (h : ℕ) : (viable (h+1) 2 (2^(h+1)+1)).card = h.choose 2 := by
  have eq : viable (h+1) 2 (2^(h+1)+1) = layer h 2 := by
    ext s
    rw [viable,mem_filter,layer_mem,layer_mem]
    constructor
    · rintro ⟨⟨sub,len⟩,lt⟩
      refine ⟨lower_slots sub ?_,len⟩
      intro t
      have c := card_erase_add_one t
      obtain ⟨i,q⟩ := card_eq_one.mp (show (s.erase (h+1)).card = 1 by omega)
      have e := add_sum_erase s (fun j => (2:ℕ)^j) t
      rw [q,sum_singleton] at e
      have p : 0 < (2:ℕ)^i := by positivity
      unfold value at lt
      omega
    exact fun ⟨sub,len⟩ => ⟨⟨sub.trans (slots_mono (by omega)),len⟩,
      (small_value sub).trans (Nat.lt_succ_self _)⟩
  rw [eq,layer_card]

theorem sharp (h : ℕ) :
    let n := 2^(h+1)+1
    (below binary (slots (h+1)) 1 n).card = h+1 ∧
    (failed binary (slots (h+1)) 1 n).card = 2*h := by
  intro n
  refine ⟨singles _,?_⟩
  have eq := split binary (slots (h+1)) 1 n
  rw [slots_card,Nat.add_sub_cancel] at eq
  change (viable (h+1) 1 n).card*h = _ + (viable (h+1) 2 n).card*2 at eq
  unfold n at eq ⊢
  rw [singles,pairs] at eq
  have e := Nat.choose_succ_right_eq h 1
  rw [Nat.choose_one_right] at e
  cases h with
  | zero => simpa using eq.symm
  | succ h =>
    rw [Nat.add_sub_cancel] at e
    nlinarith

theorem optimal {c : ℝ} (lt : c < 2) :
    ∃ H k n, 2^H ≤ n ∧ c*(viable H k n).card < ((failed binary (slots H) k n).card:ℝ) := by
  obtain ⟨h,hh⟩ := exists_nat_gt (c/(2-c))
  refine ⟨h+1,1,2^(h+1)+1,Nat.le_succ _,?_⟩
  rw [singles,(sharp h).2]
  push_cast
  linarith [(div_lt_iff₀ (by linarith : 0 < 2-c)).mp hh]

#print axioms sharp
#print axioms optimal
end
end Boundary
