import BudgetStatement
import EdgeBill

/-! For each group there are three possibilities. A long full group
uses the assumed floor on a shorter interval of exponents. A short
group is small outright. A split group far from its cut must use one
of the last few exponents, and is small by Pascal's identity. -/
namespace Budget.Mirror
open Finset BinaryLayer BudgetStatement Spread Terminal TerminalStatement
open scoped Classical
noncomputable section
variable {P s u : Finset ℕ} {h k L m n t : ℕ} {b δ : ℝ}

lemma turn (pr : ShiftGap.Envelope.Good P) (n : ℕ) (inc : u ⊆ s) :
    safe P n u ↔ safe P (EdgeLaw.target (P.sup id) n s) (s \ u) := by
  have eq : value u + value (s \ u) = value s := by rw [add_comm]; exact sum_sdiff inc
  have same (p : ℕ) (hp : p ∈ P) :
      value u ≡ n [MOD p^2] ↔ value (s \ u) ≡ EdgeLaw.target (P.sup id) n s [MOD p^2] := by
    have z := Nat.ModEq.of_dvd (Representation.divides (pr p hp) (le_sup (f:=id) hp))
      (EdgeLaw.target_residue (P.sup id) n s)
    rw [← eq] at z
    refine ⟨fun a => Nat.ModEq.add_left_cancel' n ((a.add_right _).symm.trans z.symm),?_⟩
    intro a
    have v := (a.add_left (value u)).symm.trans z.symm
    rw [add_comm (value u),add_comm n] at v
    exact Nat.ModEq.add_left_cancel' _ v
  exact ⟨fun f p hp a => f p hp ((same p hp).mpr a),
    fun f p hp a => f p hp ((same p hp).mp a)⟩

lemma last_slots (th : t ≤ h) (m : ℕ) :
    size (layer h (m+1)) - size (layer t (m+1)) ≤ ((h:ℝ)-t) * (h:ℝ)^m := by
  have step (L : ℕ) (tl : t ≤ L) (lh : L ≤ h) :
      size (layer L (m+1)) - size (layer t (m+1)) ≤ ((L:ℝ)-t) * (h:ℝ)^m := by
    induction L, tl using Nat.le_induction with
    | base => simp
    | succ L tl ih =>
      have add := EdgeLaw.one_bit lh m
      rw [Nat.succ_sub_one] at add
      rw [Nat.cast_succ]
      linarith only [add,ih (by omega)]
  exact step h th le_rfl

lemma split_small {A : ℕ} (lh : L ≤ h) (th : t ≤ h)
    (tail : (h:ℝ)-t ≤ δ*h) (far : 2^(t+1) ≤ A) (m : ℕ) :
    size (EdgeLaw.high L (m+1) A) ≤ δ*(h:ℝ)^(m+1) := by
  have sub : EdgeLaw.high L (m+1) A ∪ layer t (m+1) ⊆ layer h (m+1) := by
    intro u mem
    rcases mem_union.mp mem with x|x
    · obtain ⟨inc,len⟩ := layer_mem.mp (mem_filter.mp x).1
      exact layer_mem.mpr ⟨inc.trans (slots_mono lh),len⟩
    obtain ⟨inc,len⟩ := layer_mem.mp x
    exact layer_mem.mpr ⟨inc.trans (slots_mono th),len⟩
  have dis : Disjoint (EdgeLaw.high L (m+1) A) (layer t (m+1)) := by
    rw [disjoint_left]
    intro u big small
    exact (mem_filter.mp big).2.not_ge ((small_value (layer_mem.mp small).1).le.trans far)
  have cmp : size (EdgeLaw.high L (m+1) A) + size (layer t (m+1)) ≤ size (layer h (m+1)) := by
    have c := card_le_card sub
    rw [card_union_of_disjoint dis] at c
    unfold size
    exact_mod_cast c
  apply ((le_sub_iff_add_le.mpr cmp).trans (last_slots th m)).trans
  exact (mul_le_mul_of_nonneg_right tail (by positivity : 0 ≤ (h:ℝ)^m)).trans_eq (by ring)

lemma short_small (lh : L ≤ h) (short : (L:ℝ) ≤ δ*h) (m : ℕ) :
    size (layer L (m+1)) ≤ δ*(h:ℝ)^(m+1) := by
  have bound : L.choose (m+1) ≤ L*h^m := by
    apply (Nat.choose_le_pow L (m+1)).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lh _)
  rw [size,layer_card]
  refine le_trans (by exact_mod_cast bound : (L.choose (m+1):ℝ) ≤ (L:ℝ)*h^m) ?_
  exact (mul_le_mul_of_nonneg_right short (by positivity : 0 ≤ (h:ℝ)^m)).trans_eq (by ring)

#print axioms turn
#print axioms split_small
#print axioms short_small

end
end Budget.Mirror
