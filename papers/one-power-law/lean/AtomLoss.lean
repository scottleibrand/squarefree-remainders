import AtomOrbit

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! In a complete exponent period, an active residue removes at
most 1/d of all indices. Losses sum to the original survivor mass. -/

variable {c g₀ : ℕ → Prop}

def portion (T : ℕ) (g₀ : ℕ → Prop) :=
  (∑ i ∈ range T, flag (g₀ i))/(T:ℝ)

def loss (T p : ℕ) (g₀ : ℕ → Prop) (x : ℕ) :=
  portion T (fun i => g₀ i ∧ symbol p i = x)

lemma loss_nn (T p : ℕ) (g₀ : ℕ → Prop) (x : ℕ) :
    0 ≤ loss T p g₀ x := div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity)

lemma loss_zero (ap : Allowed p) (pc : agrees c p) (imp : ∀ i, g₀ i → c i)
    (out : n ∉ labels c p) : loss T p g₀ n = 0 := by
  have h (i) : ¬(g₀ i ∧ symbol p i = n) :=
    fun e => out (e.2 ▸ (label_mem ap pc i).mpr (imp i e.1))
  simp [loss,portion,no (h _)]

lemma loss_sum (ap : Allowed p) (pc : agrees c p) (imp : ∀ i, g₀ i → c i) (T : ℕ) :
    ∑ x ∈ labels c p, loss T p g₀ x = portion T g₀ := by
  simp only [loss,portion,← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases gi : g₀ i
  · simp only [gi,true_and,yes]
    exact sum_eq_flag ((label_mem ap pc i).mpr (imp i gi))
  simp [gi,flag]

lemma one_hit (ap : Allowed p) (x : ℕ) :
    ∑ i ∈ range (period p), flag (symbol p i = x) ≤ 1 := by
  by_cases ex : ∃ i ∈ range (period p), symbol p i = x
  · obtain ⟨i,hi,rfl⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · exact flag_le_one _
    intro j hj ne
    exact no (fun e => ne (((symbol_eq ap).mp e).eq_of_lt_of_lt
      (mem_range.mp hj) (mem_range.mp hi)))
  exact le_trans (le_of_eq (sum_eq_zero fun i hi =>
    no (fun e => ex ⟨i,hi,e⟩))) zero_le_one

lemma loss_cap (ap : Allowed p) (tp : 0 < T) (dv : period p ∣ T)
    (g₀ : ℕ → Prop) (x : ℕ) : loss T p g₀ x * (period p:ℝ) ≤ 1 := by
  obtain ⟨a,rfl⟩ := dv
  have h (k i : ℕ) : flag (symbol p (period p*k+i) = x) = flag (symbol p i = x) := by
    have s : period p*k+i ≡ i [MOD period p] := by
      rw [add_comm];exact Nat.add_mul_mod_self_left ..
    rw [(symbol_eq ap).mpr s]
  have b : (∑ i ∈ range (period p*a), flag (g₀ i ∧ symbol p i = x)) ≤ (a:ℝ) := by
    have q (i : ℕ) : flag (g₀ i ∧ symbol p i = x) ≤ flag (symbol p i = x) := by
      rw [flag_and]
      exact mul_le_of_le_one_left (nn _) (flag_le_one _)
    refine (sum_le_sum (s:=range (period p*a)) (fun i _ => q i)).trans ?_
    rw [cycles_sum (fun i => flag (symbol p i = x)) h]
    exact mul_le_of_le_one_right (by positivity) (one_hit ap x)
  rw [loss,portion,div_mul_eq_mul_div,div_le_one (by positivity),Nat.cast_mul,mul_comm (period p:ℝ)]
  exact mul_le_mul_of_nonneg_right b (by positivity)

end
end LocalLaw
