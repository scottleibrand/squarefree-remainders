import StefAtoms
import StefBarrier

namespace StefWalk
open Real Finset
noncomputable section

theorem mass_conv (b c : ℝ) (k : ℕ) :
    ∑ i ∈ range (k+1), mass b i * mass c (k-i) = mass (b+c) k := by
  unfold mass
  rw [add_pow,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := by simpa using hi
  have fac : (k.factorial:ℝ) = (k.choose i:ℝ)*i.factorial*(k-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm
  have a : (k.factorial:ℝ) ≠ 0 := by positivity
  have d : (i.factorial:ℝ) ≠ 0 := by positivity
  have e : ((k-i).factorial:ℝ) ≠ 0 := by positivity
  rw [neg_add,exp_add]
  field_simp
  rw [fac]
  ring

def free (b : ℝ) (i j : ℕ) : ℝ := if i ≤ j then mass b (j-i) else 0

theorem freeNN {b : ℝ} (hb : 0 ≤ b) (i j : ℕ) : 0 ≤ free b i j := by
  unfold free mass
  split <;> positivity

theorem free_conv (b c : ℝ) {B i j : ℕ} (hj : j ≤ B) :
    ∑ k ∈ range (B+1), free b i k * free c k j = free (b+c) i j := by
  by_cases h : i ≤ j
  · conv_rhs => unfold free
    rw [ite_eq_left h,← mass_conv]
    rw [← sum_filter_of_ne (p:=fun k => i ≤ k ∧ k ≤ j)]
    · refine sum_bij (fun k _ => k-i) ?_ ?_ ?_ ?_
      · intro k hk
        simp at hk ⊢
        omega
      · intro k hk l hl eq
        simp at hk hl
        omega
      · intro k hk
        refine ⟨k+i, ?_, by omega⟩
        simp at hk ⊢
        omega
      · intro k hk
        simp at hk
        rw [free,free,ite_eq_left hk.2.1,ite_eq_left hk.2.2,show j-i-(k-i)=j-k by omega]
    · intro k _ hn
      unfold free at hn
      split at hn <;> split at hn <;> simp_all
  · conv_rhs => unfold free
    rw [ ite_eq_right h]
    apply sum_eq_zero
    intro k _
    unfold free
    split <;> split <;> first | omega | simp

def edge (b : ℝ) (H : ℕ → ℕ → ℝ) (t i j : ℕ) :=
  if 0 ≤ H t i ∧ 0 ≤ H (t+1) j then free b i j else 0

def bridge (B : ℕ) (b : ℝ) (H : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, i, j => if i = j then 1 else 0
  | n+1, t, i, j => ∑ k ∈ range (B+1), edge b H t i k * bridge B b H n (t+1) k j

variable {B : ℕ} {b : ℝ} {H : ℕ → ℕ → ℝ}

theorem edge_bounds (hb : 0 ≤ b) (t i j : ℕ) :
    0 ≤ edge b H t i j ∧ edge b H t i j ≤ free b i j := by
  unfold edge
  split <;> simp [freeNN hb]

theorem bridge_bounds (hb : 0 ≤ b) (n t i j : ℕ) (hj : j ≤ B) :
    0 ≤ bridge B b H n t i j ∧ bridge B b H n t i j ≤ free (n*b) i j := by
  induction n generalizing t i with
  | zero =>
    simp only [bridge,Nat.cast_zero,zero_mul]
    by_cases eq : i = j
    · simp [eq,free,mass]
    · simp [eq,freeNN (le_refl (0:ℝ))]
  | succ n ih =>
    rw [bridge,Nat.cast_succ,add_mul,one_mul,add_comm _ b,← free_conv b _ hj]
    exact ⟨sum_nonneg (fun k _ => mul_nonneg (edge_bounds hb _ _ _).1 (ih _ k).1),
      sum_le_sum (fun k _ => mul_le_mul (edge_bounds hb _ _ _).2 (ih _ k).2
        (ih _ k).1 (freeNN hb _ _))⟩

theorem split_bridge (n m t i j : ℕ) (hi : i ≤ B) :
    bridge B b H (n+m) t i j =
    ∑ k ∈ range (B+1), bridge B b H n t i k * bridge B b H m (t+n) k j := by
  induction n generalizing i t with
  | zero => simp [bridge,hi]
  | succ n ih =>
    rw [Nat.succ_add,bridge]
    apply Eq.trans (b:=∑ k ∈ range (B+1), edge b H t i k *
      ∑ l ∈ range (B+1), bridge B b H n (t+1) k l * bridge B b H m (t+1+n) l j)
    · exact sum_congr rfl fun k hk => congrArg _ (ih _ _ (by simpa using hk))
    simp_rw [bridge,Finset.sum_mul,Finset.mul_sum,mul_assoc,show t+1+n=t+n.succ by omega]
    exact sum_comm
end
end StefWalk
