import TripleTentCharge
namespace TripleCount.Tent
open Finset
noncomputable section
variable {w a b u v : ℝ} {d : ℕ → ℝ} {r j : ℕ}

def mass (w a : ℝ) (d : ℕ → ℝ) (i : ℕ) :=
  ∑ k ∈ range i, pulse w a (d k)
def shift (w a b u v : ℝ) (d : ℕ → ℝ) (i : ℕ) :=
  u * mass w a d i - v * mass w b d i
def factor (w a h : ℝ) (d : ℕ → ℝ) (r : ℕ) := h / mass w a d r

lemma mass_mono (w a : ℝ) (d : ℕ → ℝ) : Monotone (mass w a d) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => nn)

lemma mass_nn (w a : ℝ) (d : ℕ → ℝ) (i : ℕ) : 0 ≤ mass w a d i :=
  sum_nonneg (fun _ _ => nn)

lemma slot (i : ℕ) : d i - moved w a b u v (d i) =
    shift w a b u v d (i+1) - shift w a b u v d i := by
  simp only [moved,shift,mass,sum_range_succ]
  ring

lemma plateau {h : ℝ} (jle : j ≤ r) (na : 0 < mass w a d r) (nb : 0 < mass w b d r)
    (early : ∀ i < j, pulse w b (d i) = 0)
    (late : ∀ i ∈ Ico j r, pulse w a (d i) = 0) :
    let z := shift w a b (factor w a h d r) (factor w b h d r) d
    z 0 = 0 ∧ z j = h ∧ z r = 0 := by
  have e : mass w b d j = 0 := sum_eq_zero fun i hi => early i (mem_range.mp hi)
  have l : mass w a d r = mass w a d j := by
    unfold mass
    have t : ∑ i ∈ Ico j r, pulse w a (d i) = 0 := sum_eq_zero late
    rw [←sum_range_add_sum_Ico _ jle,t,add_zero]
  simp only [shift,factor,e,mul_zero,sub_zero,← l,div_mul_cancel₀ _ na.ne',
    div_mul_cancel₀ _ nb.ne',sub_self]
  simp [mass]

theorem ceiling {h : ℝ} (ph : 0 ≤ h) (na : 0 < mass w a d r)
    (i : ℕ) (hi : i ≤ r) :
    shift w a b (factor w a h d r) (factor w b h d r) d i ≤ h := by
  have pa : 0 ≤ factor w a h d r := div_nonneg ph na.le
  have pb : 0 ≤ factor w b h d r := div_nonneg ph (mass_nn _ _ _ _)
  refine le_trans (sub_le_self _ (mul_nonneg pb (mass_nn _ _ _ _))) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mass_mono w a d hi) pa) ?_
  exact (div_mul_cancel₀ h na.ne').le

theorem small {h M : ℝ} (ph : 0 ≤ h) (pm : 0 < M)
    (na : M ≤ mass w a d r) (nb : M ≤ mass w b d r) :
    factor w a h d r + factor w b h d r ≤ 2*h/M := by
  rw [two_mul,add_div]
  exact add_le_add (div_le_div_of_nonneg_left ph pm na) (div_le_div_of_nonneg_left ph pm nb)
end
end TripleCount.Tent
#print axioms TripleCount.Tent.plateau
#print axioms TripleCount.Tent.ceiling
#print axioms TripleCount.Tent.small
