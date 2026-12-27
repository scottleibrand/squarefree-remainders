import OddRunOdd

/-! Sharp examples with odd periods. At every third position
repeat a smaller example, and use two rows between. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {A B C P T : ℕ}

def witness (r N : ℕ) (m b : ℕ → ℕ) : Prop :=
  (∀ i ∈ range r, 0 < m i) ∧ avoids (range r) m b 0 ∧
  ∀ x, 0 < x → x < N → ∃ i ∈ range r, x ≡ b i [MOD m i]

def oddExample (r N : ℕ) : Prop :=
  ∃ m b, witness r N m b ∧ ∀ i ∈ range r, ¬2 ∣ m i

lemma triple (h : oddExample r N) : oddExample (r+2) (N*3) := by
  obtain ⟨m,c,⟨pos,miss,full⟩,odd⟩ := h
  let m' (i) := if i < r then 3*m i else 3
  let c' (i) := if i < r then 3*c i else i-r+1
  refine ⟨m',c',⟨?_,?_,?_⟩,?_⟩
  · intro i _
    unfold m'
    split
    · exact Nat.mul_pos (by decide) (pos i (mem_range.mpr (by assumption)))
    decide
  · intro i hi v
    rw [mem_range] at hi
    unfold m' c' at v
    split at v
    · rename_i l
      exact miss i (mem_range.mpr l)
        (Nat.ModEq.mul_left_cancel' (c := 3) (by decide)
          (show 3*0 ≡ 3*c i [MOD 3*m i] from v))
    unfold Nat.ModEq at v
    omega
  · intro x hx small
    by_cases d : x%3=0
    · have t : 3*(x/3)=x := by omega
      obtain ⟨i,hi,hit⟩ := full (x/3) (by omega) (by omega)
      rw [mem_range] at hi
      refine ⟨i,mem_range.mpr (by omega),?_⟩
      rw [show c' i = 3*c i by simp [c',hi],show m' i=3*m i by simp [m',hi]]
      simpa only [t] using hit.mul_left' 3
    let i := r+(x%3-1)
    have l : ¬i < r := by unfold i;omega
    refine ⟨i,mem_range.mpr (by unfold i;omega),?_⟩
    rw [show m' i=3 by simp [m',l],show c' i=x%3 by
      rw [show c' i=i-r+1 by simp [c',l]];unfold i;omega]
    exact (Nat.mod_mod x 3).symm
  intro i _
  unfold m'
  split
  · rename_i t
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with u|u
    · omega
    exact odd i (mem_range.mpr t) u
  decide

theorem oddExample_width (r : ℕ) : oddExample r (width r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      refine ⟨fun _ => 3,fun _ => 1,?_⟩
      simp [width,witness,avoids]
      exact fun _ h => h.ne'
    | 1 =>
      refine ⟨fun _ => 3,fun _ => 1,?_⟩
      simp [width,witness,avoids,Nat.ModEq]
      omega
    | r+2 =>
      rw [width_two]
      exact triple (ih r (by omega))

#print axioms oddExample_width
end OddRun
