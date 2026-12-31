import CapBudget
namespace CapHistory
open Real Finset
noncomputable section

/-- Arrival times are indexed backwards. Slot j+1 in chronological
order is stored at N-1-j. -/
def above (s : ℝ) (N k m : ℕ) (u : Hist) : Prop :=
  ∀ j, j < horizon s k → log (count (j+1) k) - m - 1 ≤ u (N-1-j)

def someClose (s : ℝ) (N k m : ℕ) (u : Hist) : Prop :=
  ∃ j, j < horizon s k ∧ u (N-1-j) ≤ log (count (j+1) k)-m

lemma logCountLe (j k : ℕ) : log (count j k) ≤ j * log 3 := by
  have a := countMono j (le_max_left k j)
  rw [countFull (le_max_right k j)] at a
  exact (log_le_log (countPos ..) a).trans_eq (log_pow ..)

lemma aboveSome (s : ℝ) (N k : ℕ) (u : Hist) : ∃ m, above s N k m u := by
  obtain ⟨m,h⟩ := exists_nat_ge (↑(horizon s k)*log 3 -
    ∑ j ∈ range (horizon s k), -|u (N-1-j)|)
  refine ⟨m,fun j hj => ?_⟩
  have a := logCountLe (j+1) k
  have b := mul_le_mul_of_nonneg_right
    (show ((j+1:ℕ):ℝ) ≤ horizon s k by exact_mod_cast hj)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  rw [sum_neg_distrib] at h
  have c := single_le_sum (s:=range (horizon s k)) (f:=fun j => |u (N-1-j)|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr hj)
  linarith [neg_le_abs (u (N-1-j))]

open Classical in
def margin (s : ℝ) (N k : ℕ) (u : Hist) : ℕ := Nat.find (aboveSome s N k u)

theorem marginAbove (s : ℝ) (N k : ℕ) (u : Hist) :
    above s N k (margin s N k u) u := by
  classical
  exact Nat.find_spec (aboveSome s N k u)

theorem marginClose (s : ℝ) (N k : ℕ) (u : Hist) (hm : margin s N k u ≠ 0) :
    someClose s N k (margin s N k u) u := by
  classical
  let m := margin s N k u
  have h : ¬above s N k (m-1) u := Nat.find_min (aboveSome s N k u)
    (show m-1<m by unfold m;omega)
  unfold above at h
  push Not at h
  obtain ⟨j,hj,z⟩ := h
  have a : 1 ≤ m := by unfold m; omega
  rw [Nat.cast_sub a,Nat.cast_one] at z
  exact ⟨j,hj,by change _ ≤ _ - (m:ℝ); linarith⟩

lemma marginZero (s : ℝ) (N : ℕ) (u : Hist) : margin s N 0 u = 0 := by
  by_contra h
  obtain ⟨_,e,_⟩ := marginClose s N 0 u h
  simp [horizon] at e

theorem marginLe {s : ℝ} {N k : ℕ} {u : Hist} (nonneg : ∀ j, j ≤ N → 0 ≤ u j)
    (cut : horizon s k < N) : margin s N k u ≤ ⌊N*log 3⌋₊ := by
  by_cases a : margin s N k u = 0
  · rw [a];exact Nat.zero_le _
  obtain ⟨j,hj,b⟩ := marginClose s N k u a
  apply Nat.le_floor
  have c := (logCountLe (j+1) k).trans (mul_le_mul_of_nonneg_right
    (show ((j+1:ℕ):ℝ) ≤ N by exact_mod_cast (show j+1 ≤ N by omega))
    (log_nonneg (by norm_num : (1:ℝ) ≤ 3)))
  linarith [nonneg (N-1-j) (by omega)]

theorem marginStep {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 8/5)
    {N k : ℕ} {u : Hist} (nn : ∀ j, j ≤ N → 0 ≤ u j) (order : Antitone u) :
    (margin s N (k+1) u : ℝ) ≤ margin s N k u + 1 + log 45 := by
  by_cases h : margin s N (k+1) u = 0
  · rw [h,Nat.cast_zero]; have a := log_nonneg (by norm_num : (1:ℝ) ≤ 45)
    positivity
  obtain ⟨j,hj,q⟩ := marginClose s N (k+1) u h
  have z := adjacent lo hi k (j+1) hj
  have b : log (count (min (j+1) (horizon s k)) k) -
      margin s N k u - 1 ≤ u (N-1-j) := by
    generalize h' : min (j+1) (horizon s k) = t
    cases t with
    | zero =>
      rw [countZero,log_one]
      linarith [nn (N-1-j) (by omega),Nat.cast_nonneg (α:=ℝ) (margin s N k u)]
    | succ l =>
      exact (marginAbove s N k u l (by omega)).trans (order (by omega))
  linarith only [b,z,q]

def slack := toll + 3*(1+log 45)

def balanced (N : ℕ) (T : ℝ) (k m : ℕ) :=
  N*log 3-T ≤ toll*k+3*m ∧ toll*k+3*m ≤ N*log 3-T+slack

theorem chooseCell {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 8/5)
    {N : ℕ} (large : 5 ≤ N) {T : ℝ} (a : T < N*log 3) (b : N ≤ (11/10:ℝ)*T)
    {u : Hist} (nn : ∀ j, j ≤ N → 0 ≤ u j) (order : Antitone u) :
    ∃ k m, k ≤ (N+1)/2 ∧ m ≤ ⌊N*log 3⌋₊ ∧ balanced N T k m ∧ above s N k m u ∧
      (m = 0 ∨ someClose s N k m u) := by
  classical
  let ok := fun k : ℕ => N*log 3-T ≤ toll*k + 3*margin s N k u
  have top : ok ((N+1)/2) :=
    (enough b).trans (le_add_of_nonneg_right (by positivity))
  have ex : ∃ k, ok k := ⟨_,top⟩
  let k := Nat.find ex
  have c : k ≤ (N+1)/2 := Nat.find_min' ex top
  have r : ok k := Nat.find_spec ex
  refine ⟨k,margin s N k u,c,marginLe nn (horizonEarly lo hi large c),⟨r,?_⟩,
    marginAbove s N k u,or_iff_not_imp_left.mpr (marginClose s N k u)⟩
  have pos : k ≠ 0 := by
    intro h
    rw [h] at r
    simp [ok,marginZero] at r
    linarith
  have z : ¬ok (k-1) := Nat.find_min ex (show k-1<k by omega)
  unfold ok at z
  have j := marginStep lo hi (k:=k-1) nn order
  rw [Nat.sub_add_cancel (show 1≤k by omega)] at j
  rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one] at z
  unfold slack
  linarith only [z,j]
end
end CapHistory
#print axioms CapHistory.marginStep
#print axioms CapHistory.chooseCell
