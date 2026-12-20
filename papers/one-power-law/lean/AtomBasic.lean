import AtomAllTail

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Averaging over the input gives a weaker but unconditional transfer
for every fixed positive k, including a single power. -/
variable {L m : ℕ}

def struckAt (B n : ℕ) (w : List ℕ) :=
  shift w < n ∧ ∃ q > B, q^2 ∣ n-shift w

def largeHits (B L k n : ℕ) := ∑ w ∈ tuples L k, flag (struckAt B n w)

lemma basic_compare (B : ℕ) (odd : Odd n) (win : Window m L n) :
    Representation.total L (m+1) (safe B n) ≤
      Representation.total L (m+1) (represents n) + repeats L (m+1) +
      largeHits B L (m+1) n := by
  unfold Representation.total repeats largeHits
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  have a := nn (represents n w)
  have b := nn (¬w.Nodup)
  have c := nn (struckAt B n w)
  by_cases good : safe B n w
  · rw [yes good]
    by_cases nd : w.Nodup
    · by_cases ok : represents n w
      · rw [yes ok];linarith
      have lt := (size_shift hw).1.trans_lt win.left
      have bad : ¬Squarefree (n-shift w) := fun s => ok ⟨nd,lt,s⟩
      have eo := Nat.Odd.sub_even lt.le odd (size_shift hw).2
      rw [Nat.squarefree_iff_prime_squarefree] at bad
      push Not at bad
      obtain ⟨p,pr,dv⟩ := bad
      have op : 2 < p := by
        have pl := pr.two_le
        by_contra! sm
        have e : p = 2 := by omega
        subst p
        exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_trans
          (dvd_mul_right 2 2) dv)) eo
      rw [← sq] at dv
      have high : B < p := lt_of_not_ge fun l => good p pr op l
        ((Nat.modEq_iff_dvd' lt.le).mpr dv)
      rw [yes (show struckAt B n w from ⟨lt,p,high,dv⟩)]
      linarith
    rw [yes nd]
    linarith
  rw [no good]
  linarith

theorem basic_accuracy (dp : 0 < δ) (per : cycle B T)
    (odd : Odd n) (prep : Ready m T 0 (Nat.log 2 n) δ)
    (bd : largeHits B (cutLength m T (Nat.log 2 n)) (m+1) n ≤
      δ*(cutLength m T (Nat.log 2 n):ℝ)^(m+1)) :
    |actual (m+1) n - model B T (m+1) n| ≤ 12*δ := by
  let H := Nat.log 2 n
  let L := cutLength m T H
  have lp : 0 < L := lt_of_lt_of_le (by positivity) prep.big
  have lh : L ≤ H := cut_small ..
  have hp := lp.trans_le lh
  have dv : T ∣ L := dvd_mul_right _ _
  have win := room_for_all odd.pos prep
  have cmp := basic_compare B odd win
  have gap := total_gap lh (m+1) (represents n)
  have tail := bd.trans (show δ*(L:ℝ)^(m+1) ≤ 10*δ*(L:ℝ)^(m+1) by
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have err := repeat_small lp prep.collisions
  have range := model_range per.1 B (m+1) n
  have eq := full_cycle per dv (m+1) n
  rw [actual_eq]
  refine normalize (U:=(L:ℝ)^(m+1)) dp (by positivity : 0 < (H:ℝ)^(m+1))
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast lh) _) range.1 range.2
    (cutoff_cost hp prep.trim) ?_ ?_
  · rw [← eq]
    exact gap.2.trans (add_le_add (below ..) le_rfl)
  rw [← eq]
  exact cmp.trans (by
    rw [add_assoc]
    apply add_le_add gap.1
    exact (add_le_add err tail).trans_eq (by ring))

end
end LocalLaw
