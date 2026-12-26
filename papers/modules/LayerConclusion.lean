import LayerStatement
import LayerCore

namespace LayerStatement
open Finset BinaryLayer Real
open scoped Classical
noncomputable section

lemma trials_eq (H k n : ℕ) : trials H k n = viable H k n := rfl
lemma wins_eq (H k n : ℕ) : wins H k n = (good H k n).card := rfl

lemma elig_eq (n k : ℕ) :
    eligible (Nat.log 2 n) k n = (passes (fun r => ¬4 ∣ r) k n).card := by
  unfold eligible
  congr 1
  ext s
  rw [mem_filter,passes_test,trials_eq]
  rfl

lemma pass_good (k n : ℕ) :
    passes (fun r => Squarefree r) k n = good (Nat.log 2 n) k n := by
  ext s
  rw [passes_test,good,mem_filter]

theorem absolute : shifted := by
  intro η ep
  obtain ⟨K,_,bound⟩ := all_translates ninth_block ep
  refine ⟨9216+9*K,by omega,?_⟩
  intro H k n big lo hi odd small
  have interior := ninth_room (by omega) lo hi (le_refl H) (by omega) (le_refl k) (by omega)
  rw [wins_eq,trials_eq,mul_comm (8/π^2:ℝ)]
  exact bound H k n interior (by omega) (by omega) odd small

theorem positive : conditional := by
  intro η ep
  obtain ⟨J,_,bound⟩ := pointwise ninth_block ep
  refine ⟨9216+J,by omega,?_⟩
  intro n k H big lo hi
  have np : 0 < n := lt_of_lt_of_le (show 0 < H by omega) (Nat.log_le_self ..)
  have kp : 0 < k := by omega
  obtain ⟨odd,le,gt,w⟩ := reduce square np kp
  have p := (reduce possible np kp).2.2.2
  rw [possible_count odd] at p
  rw [pass_good,pass_good] at w
  have win : wins H k n = (good (Nat.log 2 (core n)) (free k n) (core n)).card := w
  have mpos : 0 < core n := odd.pos
  have mh : Nat.log 2 (core n) ≤ H := Nat.log_mono_right le
  have hm : H ≤ Nat.log 2 (core n)+2 := by
    have up := Nat.log_mono_right (b:=2) (show n ≤ core n*2*2 by omega)
    rwa [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at up
  have dk : free k n ≤ k ∧ k ≤ free k n + 1 := by unfold free;split <;> omega
  have middle := ninth_room (by omega) lo hi mh hm dk.1 dk.2
  rw [win,show H = Nat.log 2 n from rfl,elig_eq,p]
  exact bound _ _ _ (by omega) middle odd (Nat.pow_log_le_self 2 mpos.ne')
    (Nat.lt_pow_succ_log_self (by decide) _)

theorem supply : numerous := by
  obtain ⟨J,jp,h⟩ := positive (4/π^2) (by positivity)
  refine ⟨J,jp,?_⟩
  intro n k H big lo hi
  obtain ⟨vp,eq⟩ := h n k big lo hi
  have pos : 0 < (eligible H k n:ℝ) := by exact_mod_cast vp
  have lb : (4/π^2)*(eligible H k n:ℝ) ≤ wins H k n := by
    apply (le_div_iff₀ pos).mp
    change |(wins H k n:ℝ)/eligible H k n - 8/π^2| ≤ 4/π^2 at eq
    linarith only [(abs_le.mp eq).1,show (8:ℝ)/π^2=4/π^2+4/π^2 by ring]
  exact ⟨Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) lb),lb⟩

theorem result : conclusion := ⟨absolute,positive,supply⟩

#print axioms result
end
end LayerStatement
