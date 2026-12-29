import PowerClock

/-! A unit conserved flow comparable to the d-th power weights. No
Markov or finiteness assumption on its transition probabilities. -/
namespace Ties
open Real Finset
noncomputable section
variable {p μ : Word → ℝ} {d lo hi L δ : ℝ} {n : ℕ} {r : Word}

structure Current (p μ : Word → ℝ) (d lo hi : ℝ) : Prop where
  dpos : 0 < d
  low : 0 < lo
  high : 0 < hi
  root : μ [] = 1
  add : ∀ x, μ (x++[false]) + μ (x++[true]) = μ x
  below : ∀ x, lo * (p x)^(-d) ≤ μ x
  above : ∀ x, μ x ≤ hi * (p x)^(-d)

lemma partition_level (h : r.length < n) :
    cut r (level n) = cut (r++[false]) (level n) ∪ cut (r++[true]) (level n) ∧
    Disjoint (cut (r++[false]) (level n)) (cut (r++[true]) (level n)) := by
  constructor
  · ext x
    simp only [mem_cut,mem_union,level_mem]
    constructor
    · rintro ⟨fx,⟨a,rfl⟩⟩
      cases a with
      | nil => simp at fx; omega
      | cons b a =>
        have f : r++[b] <+: r++b::a := by simp
        cases b
        · exact Or.inl ⟨fx,f⟩
        · exact Or.inr ⟨fx,f⟩
    · rintro (⟨fx,g⟩|⟨fx,g⟩) <;> exact ⟨fx,(List.prefix_append _ _).trans g⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have a := (mem_cut.mp hx).2
    have b := (mem_cut.mp hy).2
    have q := (depth_order a b (by simp)).eq_of_length (by simp)
    simp at q

namespace Current
variable (G : Current p μ d lo hi)
include G

theorem positive (H : Growth p) (x : Word) : 0 < μ x :=
  (mul_pos G.low (rpow_pos_of_pos (H.pos _) _)).trans_le (G.below x)

theorem level_sum (e : r.length ≤ n) : ∑ x ∈ cut r (level n), μ x = μ r := by
  induction h : n-r.length generalizing r with
  | zero =>
    have u : cut r (level n) = {r} := by
      ext x
      simp only [mem_cut,level_mem,mem_singleton]
      exact ⟨fun g => (g.2.eq_of_length (by omega)).symm,
        by rintro rfl; exact ⟨by omega,List.prefix_refl _⟩⟩
    rw [u,sum_singleton]
  | succ k ih =>
    obtain ⟨u,v⟩ := partition_level (show r.length < n by omega)
    have a (b : Bool) : ∑ x ∈ cut (r++[b]) (level n), μ x = μ (r++[b]) :=
      ih (by simp; omega) (by simp; omega)
    rw [u,sum_union v,a,a,G.add]

theorem unit (n : ℕ) : ∑ x ∈ level n, μ x = 1 := by
  have h : cut [] (level n) = level n := by ext; simp
  rw [←h,G.level_sum (Nat.zero_le _),G.root]

theorem mass (H : Growth p) (hL : 0 < L) :
    PersistentMass (powerClock H G.dpos hL).weight := by
  refine ⟨L/hi,div_pos hL G.high,fun k => ?_⟩
  have eq : L/hi = ∑ x ∈ level k, L/hi * μ x := by rw [←mul_sum,G.unit,mul_one]
  rw [eq]
  apply sum_le_sum
  intro i _
  rw [power_weight]
  have h := mul_le_mul_of_nonneg_left (G.above i) (div_pos hL G.high).le
  exact h.trans_eq (by rw [←mul_assoc,div_mul_cancel₀ _ G.high.ne'])

end Current

def terminal (p μ : Word → ℝ) (n : ℕ) (x : Word) :=
  if x.length = n then μ x/p x else 0

lemma terminal_sum (n) (q : Word → ℝ) :
    ∑ x ∈ nodes n, q x*terminal p μ n x = ∑ x ∈ level n, q x*(μ x/p x) := by
  have h : (nodes n).filter (fun x => x.length = n) = level n := by
    ext; simp [nodes_mem,level_mem]; omega
  simp only [terminal,mul_ite,mul_zero,←sum_filter,h]

lemma terminal_cut (n) (q : Word → ℝ) (r) :
    ∑ x ∈ cut r (nodes n), q x*terminal p μ n x =
      ∑ x ∈ cut r (level n), q x*(μ x/p x) := by
  have h : (cut r (nodes n)).filter (fun x => x.length = n) = cut r (level n) := by
    ext x; simp only [mem_cut,mem_filter,nodes_mem,level_mem]; grind
  simp only [terminal,mul_ite,mul_zero,←sum_filter,h]

#print axioms Current.level_sum
#print axioms Current.mass
end
end Ties
