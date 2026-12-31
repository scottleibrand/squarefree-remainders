import TripleQuarter
namespace TripleCount
open Finset Real TripleEntropy
noncomputable section

abbrev Times (n : ℕ) := Fin n → ℝ
def ceilSlot {n : ℕ} (d : ℝ) (t : Times n) (i : Fin n) := ⌊t i/d⌋₊+1+i.val
def slots {n : ℕ} (d : ℝ) (t : Times n) := univ.image (ceilSlot d t)
def levels (d : ℝ) (j : ℕ) := exp (j*d)

variable {d : ℝ} {n : ℕ} {t : Times n}

theorem orderedSlots (hd : 0 < d) (mt : Monotone t) : StrictMono (ceilSlot d t) := by
  intro i j hij
  have z := Nat.floor_mono (div_le_div_of_nonneg_right (mt hij.le) hd.le)
  exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_right z 1) hij

lemma slotsCard (hd : 0 < d) (mt : Monotone t) : (slots d t).card = n := by
  rw [slots,card_image_of_injective _ (orderedSlots hd mt).injective,card_univ,Fintype.card_fin]

lemma rankSlot (hd : 0 < d) (mt : Monotone t) (i : Fin n) :
    (pref (slots d t) (ceilSlot d t i)).card = i.val+1 := by
  have e : univ.filter (fun j => ceilSlot d t j ≤ ceilSlot d t i) = Iic i := by
    ext j
    simp [(orderedSlots hd mt).le_iff_le]
  rw [pref,slots,filter_image,e,card_image_of_injective _ (orderedSlots hd mt).injective,
    Fin.card_Iic]

lemma levelPos (d : ℝ) (i : ℕ) : 0 < levels d i := exp_pos _
lemma levelMono (hd : 0 < d) : Monotone (levels d) := by
  intro i j h
  unfold levels
  gcongr

lemma rounded (hd : 0 < d) (hn : (n:ℝ)*d ≤ 1) (i : Fin n) (ht : 0 ≤ t i) :
    exp (t i) ≤ levels d (ceilSlot d t i) ∧ levels d (ceilSlot d t i) ≤ exp 1 * exp (t i) := by
  have a := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t i/d))
  have b := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
  have c := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ)+1 ≤ n by exact_mod_cast i.isLt) hd.le
  unfold levels ceilSlot
  rw [←exp_add,exp_le_exp,exp_le_exp]
  push_cast
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hd.le]

/-- The continuous ordered-event conditions have no spatial variables.
Allow coincident arrivals by rounding the ith time up by i extra bins. -/
structure Track (N : ℕ) (w : ℝ) (t : Times n) : Prop where
  mono : Monotone t
  pos : ∀ i, 0 ≤ t i
  size : (n:ℝ) ≤ exp (L N)^2
  small : ∑ i, exp (t i) ≤ log N / 12
  early : ∑ i, ((L N)^4 + stride (L N))/exp (t i) ≤ 1/2
  budget : ∃ k : ℕ,
    (∑ i : Fin n, 3^(i.val+1)*((4*w+2*stride (L N))/exp (t i)) ≤ exp (log (3/2)*k)) ∧
    (n:ℝ)^2*(2*stride (L N)) +
      ∑ i : Fin n, (4*w+2*stride (L N))/exp (t i) * capped (i.val+1) k ≤ 1/2

variable {N : ℕ} {w : ℝ}

lemma Track.smallSlots (h : Track N w t) (hd : 0 < d) (hn : (n:ℝ)*d ≤ 1) :
    ∑ j ∈ slots d t, levels d j ≤ log N / 4 := by
  rw [slots,sum_image (orderedSlots hd h.mono).injective.injOn]
  refine (sum_le_sum fun i _ => ((rounded hd hn i (h.pos i)).2).trans
    (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
      (exp_pos _).le)).trans ?_
  rw [← mul_sum];linarith [h.small]

lemma Track.fits (h : Track N w t) (hw : 0 < w) (hd : 0 < d) (hn : (n:ℝ)*d ≤ 1) :
    Fits (L N) w (levels d) (slots d t) := by
  have lo (i) := (rounded hd hn i (h.pos i)).1
  have z := strPos (L N)
  have r (i : Fin n) : rate (L N) w (levels d) (ceilSlot d t i) ≤
      (4*w+2*stride (L N))/exp (t i) :=
    div_le_div_of_nonneg_left (by positivity) (exp_pos _) (lo i)
  have inj := (orderedSlots hd h.mono).injective
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (one_le_exp (h.pos i)).trans (lo i)
  · rw [slots,sum_image inj.injOn]
    exact (sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (show 0 ≤ (L N)^4+stride (L N) by positivity)
        (exp_pos _) (lo i)).trans h.early
  · obtain ⟨k,c,b⟩ := h.budget
    refine ⟨k,?_,?_⟩
    · rw [show slots d t = univ.image (ceilSlot d t) from rfl,sum_image inj.injOn]
      refine le_trans ?_ c
      apply sum_le_sum
      intro i _
      rw [← show slots d t = univ.image (ceilSlot d t) from rfl,rankSlot hd h.mono]
      exact mul_le_mul_of_nonneg_left (r i) (by positivity)
    · rw [slotsCard hd h.mono,show slots d t = univ.image (ceilSlot d t) from rfl,sum_image inj.injOn]
      refine le_trans (add_le_add le_rfl ?_) b
      apply sum_le_sum
      intro i _
      rw [← show slots d t = univ.image (ceilSlot d t) from rfl,rankSlot hd h.mono]
      refine mul_le_mul_of_nonneg_right (r i) (sum_nonneg fun j _ => ?_)
      unfold term words
      positivity

end
end TripleCount
#print axioms TripleCount.Track.fits
#print axioms TripleCount.Track.smallSlots
