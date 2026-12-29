import Children

/-! The bound below one is needed for the full set. An arbitrary
partial sum can exceed one even after the first child has arrived. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U : Finset Word} {j i : Word} {l : List Word} {b : Bool}
  {x y g : ℝ}

def Quiet (i : Word) (U : Finset Word) (x : ℝ) :=
  (i ∈ U → 103/100 ≤ x ∧ x ≤ 11/10) ∧ (i ∉ U → x = 2*log 2)

def Tight (i : Word) (l : List Word) (U : Finset Word) :=
  i ∈ U ∨ ∃ b, i++[b] ∈ l ∧ i++[b] ∉ U

def Past (i : Word) (l : List Word) (U : Finset Word) (x : ℝ) :=
  (0 ≤ x ∧ x ≤ 11/10) ∧ (¬ Filled i l → log 2 ≤ x) ∧ (Tight i l U → x ≤ 9/10)

def RangeAt (i : Word) (l : List Word) (U : Finset Word) (x : ℝ) :=
  (Vacant i l → Quiet i U x) ∧ (¬ Vacant i l → Past i l U x)

lemma first_child_range (u : 0 ≤ g) (v : g ≤ 1/2) (h : log 2 ≤ x) (hi : x ≤ 14/10) :
    (log 2 ≤ g*x + (1-g)*log 2 ∧ g*x + (1-g)*log 2 ≤ 11/10) ∧
    (x ≤ 11/10 → g*x + (1-g)*log 2 ≤ 9/10) := by
  have z : 0 ≤ 1-g := by linarith
  have h1 : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  refine ⟨⟨by nlinarith,?_⟩,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hi u,mul_le_mul_of_nonneg_left h1 z]
  intro hx
  linarith [mul_le_mul_of_nonneg_left hx u,mul_le_mul_of_nonneg_left h1 z]

lemma second_child_range (u : 0 ≤ g) (v : g ≤ 1/2) (h : 0 ≤ x ∧ x ≤ 11/10)
    (k : log 2 ≤ y ∧ y ≤ 11/10) :
    0 ≤ g*x + (1-g)*(y-log 2) ∧ g*x + (1-g)*(y-log 2) ≤ 9/10 := by
  have z : 0 ≤ 1-g := by linarith
  exact ⟨add_nonneg (mul_nonneg u h.1) (mul_nonneg z (sub_nonneg.mpr k.1)),
    by linarith [mul_le_mul_of_nonneg_left h.2 u,
      mul_le_mul_of_nonneg_left (show y-log 2 ≤ 1/2 by linarith [k.2,log_two_gt_d9]) z]⟩

lemma Past.short (a : 0 ≤ x) (e : x ≤ 9/10) (f : Filled i l) : Past i l U x :=
  ⟨⟨a,by linarith⟩,fun g => (g f).elim,fun _ => e⟩

lemma Past.mid (a : x = log 2) : Past i l U x :=
  ⟨⟨by linarith [log_two_gt_d9],by linarith [log_two_lt_d9]⟩,fun _ => a.ge,
    fun _ => by linarith [log_two_lt_d9]⟩

lemma past_first (inU : i++[b] ∈ U) (vac : Vacant i l) (h : Quiet i U x)
    (k : Quiet i (offPath U (i++[b])) y) (u : 0 ≤ g) (v : g ≤ 1/2) :
    Past i (l++[i++[b]]) U (g*x + (1-g)*(y-log 2)) := by
  have a : i ∉ offPath U (i++[b]) :=
    fun z => (mem_filter.mp z).2 (List.prefix_append _ _)
  rw [k.2 a,show 2*log 2-log 2 = log 2 by ring]
  have m : log 2 ≤ x ∧ x ≤ 14/10 := by
    by_cases e : i ∈ U
    · obtain ⟨l,r⟩ := h.1 e
      constructor <;> linarith [log_two_lt_d9]
    rw [h.2 e]
    constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]
  obtain ⟨⟨lo,hi⟩,t⟩ := first_child_range u v m.1 m.2
  refine ⟨⟨by linarith [log_two_gt_d9],hi⟩,fun _ => lo,?_⟩
  rintro (e|⟨c,hc,out⟩)
  · exact t (h.1 e).2
  have eq := List.mem_singleton.mp ((List.mem_append.mp hc).resolve_left (vac c))
  -- If the new child is omitted, this mixture is not the applicable case.
  rw [eq] at out
  exact (out inU).elim

lemma filled_after (a : ¬ Vacant i l) (fr : i++[b] ∉ l) : Filled i (l++[i++[b]]) := by
  unfold Vacant at a
  push Not at a
  obtain ⟨c,hc⟩ := a
  intro d
  have ne : c ≠ b := by rintro rfl; contradiction
  have z : d = c ∨ d = b := by cases c <;> cases b <;> cases d <;> simp_all
  rcases z with rfl|rfl
  · exact List.mem_append_left _ hc
  · simp

lemma not_vacant (l : List Word) (i : Word) (b : Bool) : ¬Vacant i (l++[i++[b]]) :=
  fun h => h b (by simp)

#print axioms past_first
end
end Ties
