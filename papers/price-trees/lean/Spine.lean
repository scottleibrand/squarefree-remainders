import Levels

/-! A path is indexed by absolute depth and stops *before* its upper
endpoint n. At two paths' intersection only a consecutive set of
coefficients changes. -/
namespace Ties
open Finset
noncomputable section

def OnPath (w : Word) (n : ℕ) (a : Word) : Prop := a <+: w ∧ a.length < n
def earlier (a w : Word) := OnPath w w.length a

instance (w : Word) (n : ℕ) (a : Word) : Decidable (OnPath w n a) := by
  unfold OnPath; infer_instance

instance (w a : Word) : Decidable (earlier a w) := by
  unfold earlier; infer_instance

variable {a b j w r : Word} {m n k : ℕ}

lemma earlier_iff : earlier a w ↔ a <+: w ∧ a ≠ w := by
  refine ⟨fun h => ⟨h.1,fun e => h.2.ne (congrArg List.length e)⟩,?_⟩
  rintro ⟨e,f⟩
  exact ⟨e,lt_of_le_of_ne e.length_le (fun eq => f (e.eq_of_length eq))⟩

lemma earlier.trans (e : earlier a b) (f : earlier b w) : earlier a w :=
  ⟨e.1.trans f.1,e.2.trans f.2⟩

lemma take_mem (hn : n ≤ w.length) (h : k < n) : OnPath w n (w.take k) :=
  ⟨List.take_prefix _ _,by rwa [List.length_take_of_le (h.le.trans hn)]⟩

lemma on_take (h : OnPath w n a) : w.take a.length = a :=
  (List.prefix_iff_eq_take.mp h.1).symm

lemma through (h : a <+: w) (q : k ≤ a.length) : a.take k = w.take k := by
  simpa [List.take_take,min_eq_left q] using congrArg (List.take k) (List.prefix_iff_eq_take.mp h)

lemma under_take (h : a <+: w) (q : a.length ≤ k) : a <+: w.take k := by
  simpa [List.take_of_length_le q] using h.take k

lemma depth_order (ha : a <+: w) (hb : b <+: w) (q : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take.mp hb]
  exact under_take ha q

def sectionAt (w : Word) (k n : ℕ) : Finset Word := (Ico k n).image w.take

theorem mem_section (hn : n ≤ w.length) :
    a ∈ sectionAt w k n ↔ OnPath w n a ∧ k ≤ a.length := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨e,f⟩ := mem_Ico.mp hd
    exact ⟨take_mem hn f,by rwa [List.length_take_of_le (f.le.trans hn)]⟩
  · rintro ⟨e,f⟩
    exact mem_image.mpr ⟨_,mem_Ico.mpr ⟨f,e.2⟩,on_take e⟩

/-- Stop immediately below the last common ancestor. -/
structure Meeting (w : Word) (n : ℕ) (j : Word) where
  d : ℕ
  left : d ≤ n
  right : d ≤ j.length
  same : ∀ k, k < d → w.take k = j.take k
  last : ∀ k, k < n → k < j.length → w.take k = j.take k → k < d

theorem meet_exists (w : Word) (n : ℕ) (j : Word) : Nonempty (Meeting w n j) := by
  let P (k : ℕ) := w.take k = j.take k
  let a := Nat.findGreatest P (min n j.length)
  have ha : P a := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by simp [P])
  refine ⟨min (min n j.length) (a+1), by omega,by omega,?_,?_⟩
  · intro k hk
    have hu : k ≤ a := by omega
    simpa [List.take_take,min_eq_left hu] using congrArg (List.take k) ha
  · intro k hn hj he
    have h : k ≤ a := by
      by_contra! hn'
      exact Nat.findGreatest_is_greatest hn' (by omega) he
    omega

namespace Meeting
variable (M : Meeting w n j)

include M

theorem left_iff (e : OnPath w n a) : earlier a j ↔ a.length < M.d := by
  constructor
  · intro f
    exact M.last _ e.2 f.2 ((on_take e).trans (on_take f).symm)
  · intro h
    exact ⟨List.prefix_iff_eq_take.mpr ((on_take e).symm.trans (M.same _ h)),h.trans_le M.right⟩

theorem right_iff (e : earlier a j) : OnPath w n a ↔ a.length < M.d := by
  constructor
  · intro f
    exact (M.left_iff f).mp e
  · intro h
    exact ⟨List.prefix_iff_eq_take.mpr ((on_take e).symm.trans (M.same _ h).symm),h.trans_le M.left⟩

end Meeting

def part {A : Type} [AddCommMonoid A] (F : Word → A) (w : Word) (k n : ℕ) :=
  ∑ h ∈ Ico k n, F (w.take h)

variable {A : Type} [AddCommMonoid A] {F G : Word → A}

lemma part_congr (hn : n ≤ w.length)
    (eq : ∀ u, OnPath w n u → k ≤ u.length → F u = G u) :
    part F w k n = part G w k n := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨p,q⟩ := mem_Ico.mp hi
  exact eq _ (take_mem hn q) (by rwa [List.length_take_of_le (q.le.trans hn)])

lemma part_sum (hn : n ≤ w.length) :
    part F w k n = ∑ u ∈ sectionAt w k n, F u := by
  rw [sectionAt,sum_image]
  · rfl
  · intro x hx y hy h
    have a := (mem_Ico.mp hx).2.le.trans hn
    have b := (mem_Ico.mp hy).2.le.trans hn
    simpa only [List.length_take_of_le a,List.length_take_of_le b] using congrArg List.length h

@[simp] lemma part_nil (F : Word → A) (w : Word) (h : n ≤ k) : part F w k n = 0 := by
  simp [part,Ico_eq_empty_of_le h]

lemma part_split (F : Word → A) (w : Word) (h : k ≤ m) (e : m ≤ n) :
    part F w k m + part F w m n = part F w k n :=
  sum_Ico_consecutive _ h e

lemma part_step (F : Word → A) (w : Word) (h : k < n) :
    F (w.take k) + part F w (k+1) n = part F w k n := by
  rw [← part_split F w (Nat.le_succ k) h]
  simp [part]

lemma part_before (F : Word → A) (M : Meeting w n j) (h : m ≤ M.d) :
    part F w k m = part F j k m := by
  apply sum_congr rfl
  intro i hi
  rw [M.same _ ((mem_Ico.mp hi).2.trans_le h)]

#print axioms meet_exists
#print axioms part_sum
end
end Ties
