import BranchMeasure

/-! Transfer between arbitrary samples passing every test in a fixed window.
The signed recursion is truncated when the product first reaches T, so no
oversized modulus ever needs a short-interval discrepancy estimate. -/
namespace ShiftGap.Branch
open Finset Real
noncomputable section
open scoped Classical

variable {T B L : ℕ} {v : Prop}
variable (A C : Sample T B L v)

def unused (B : ℕ) (s S : Finset ℕ) := ∀ q ∈ S, (Allowed q ∧ q ≤ B) ∧ q ∉ s

def available (B : ℕ) (s : Finset ℕ) :=
  (Ioc 0 B).filter (fun q => Allowed q ∧ q ∉ s)

theorem unused_avail (B : ℕ) (s : Finset ℕ) : unused B s (available B s) := by
  intro q hq
  obtain ⟨mem,pr,ne⟩ := mem_filter.mp hq
  exact ⟨⟨pr,(mem_Ioc.mp mem).2⟩,ne⟩

theorem part_test {s : Finset ℕ} {a : Assignment} {i : ℕ}
    (hs : valid B s) (hi : i < L) (miss : ¬ blocker s a (1+i)) :
    part A s a yes = part A s a (testAt (available B s) (1+i)) := by
  apply freq_congr
  intro n hn
  refine ⟨?_,fun h => ⟨h.1,h.2.1,trivial⟩⟩
  rintro ⟨hm,hf,_⟩
  obtain ⟨q,hq,pr,hit⟩ := A.force n hn hm.1 hf i hi
  have fresh : q ∉ s := fun he => miss ((blocks_iff hs hm _).mp ⟨q,he,hit⟩)
  exact ⟨hm,hf,q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.1.pos,hq⟩,pr,fresh⟩,hit⟩

def Accurate (s : Finset ℕ) (a : Assignment) :=
  |diff A C s a yes| ≤ charge T (P s) ∧
  ∀ (S : Finset ℕ) (e : ℕ), unused B s S →
    |diff A C s a (testAt S e)| ≤ charge T (P s) * over S

theorem restrict_test {s : Finset ℕ} {a : Assignment} (ht : 0 < T)
    (hs : valid B s) (lo : P s < T)
    (deeper : ∀ t, valid B t → P s < P t → P t < T → ∀ b, Accurate A C t b)
    (S : Finset ℕ) (e : ℕ) (un : unused B s S) :
    |diff A C s a (testAt S e)| ≤ charge T (P s) * over S := by
  induction S using Finset.induction_on with
  | empty => simp [diff_empty,over]
  | @insert q S ne ih =>
    obtain ⟨⟨hq,hb⟩,fresh⟩ := un q (mem_insert_self ..)
    let t := insert q s
    let b := Function.update a q e
    have st : valid B t := by
      intro p hp
      rcases mem_insert.mp hp with he|old
      · exact he ▸ (show Allowed q ∧ q ≤ B from ⟨hq,hb⟩)
      exact hs p old
    have out : unused B s S := fun p hp => un p (mem_insert_of_mem hp)
    have out' : unused B t S := by
      intro p hp
      obtain ⟨pr,old⟩ := out p hp
      exact ⟨pr,fun he => (mem_insert.mp he).elim (fun eq => ne (eq ▸ hp)) old⟩
    have step : P t = q * P s := prod_insert fresh
    have child : |diff A C t b (outside S e)| ≤ charge T (P t) * (1 + over S) := by
      by_cases small : P t < T
      · have gr : P s < P t := by
          rw [step]
          exact lt_mul_of_one_lt_left (pos hs) (by have := hq.2;omega)
        obtain ⟨all,rest⟩ := deeper t st gr small b
        rw [diff_outside]
        exact (abs_sub _ _).trans ((add_le_add all (rest S e out')).trans_eq (by ring))
      have le : P t ≤ B*T := by rw [step];exact Nat.mul_le_mul hb lo.le
      apply le_trans (diff_late A C b (outside S e) ht st (le_of_not_gt small) le)
      exact le_mul_of_one_le_right (charge_nn ..) (le_add_of_nonneg_right (over_nn _))
    rw [diff_insert A C fresh,over_insert ne]
    apply le_trans (abs_add_le _ _)
    apply le_trans (add_le_add (ih out) child)
    rw [step,charge_mul]
    exact le_of_eq (by ring)

theorem accurate {s : Finset ℕ} (hb : 0 < B) (ht : 0 < T)
    (ruleL : GapRule T B L) (hs : valid B s) (lo : P s < T) (a : Assignment) :
    Accurate A C s a := by
  suffices h : ∀ k : ℕ, ∀ t, T - P t = k → valid B t → P t < T →
      ∀ b, Accurate A C t b from h _ _ rfl hs lo a
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t eq ht' lt b
    have deeper : ∀ r, valid B r → P t < P r → P r < T → ∀ c, Accurate A C r c :=
      fun r hr h1 h2 => ih (T-P r) (by omega) r rfl hr h2
    have partB := restrict_test A C (a:=b) ht ht' lt deeper
    refine ⟨?_,partB⟩
    by_cases cov : full t b
    · exact diff_covered A C hb ht ht' cov lt
    obtain ⟨i,hi,miss⟩ := ruleL _ ht' lt b cov
    have eqd : diff A C t b yes = diff A C t b (testAt (available B t) (1+i)) := by
      unfold diff
      rw [part_test A ht' hi miss,part_test C ht' hi miss]
    rw [eqd]
    apply le_trans (partB _ (1+i) (unused_avail B t))
    exact mul_le_of_le_one_right (charge_nn ..)
      (over_small (fun q hq => (unused_avail B t q hq).1.1))

def oddsOnly (F : Test) : Test := fun n => Odd n ∧ F n

theorem part_root (a : Assignment) : part A ∅ a yes = freq A.X (oddsOnly A.F) :=
  freq_congr (fun _ _ => by simp [matchesAt,yes,oddsOnly])

/-- The comparison theorem. Both the cutoff and the test window are finite. -/
theorem compare (hb : 0 < B) (ht : 1 < T) (ruleL : GapRule T B L) :
    |freq A.X (oddsOnly A.F) - freq C.X (oddsOnly C.F)| ≤ 2 / √(T:ℝ) := by
  have h := (accurate A C (s:=∅) hb (by omega) ruleL (by simp [valid])
    (by simpa [P] using ht) (fun _ => 0)).1
  rw [diff,part_root,part_root] at h
  simpa [P,charge,w] using h

end
end ShiftGap.Branch
