import Layout

/-! Reduction to individual schedules on finite ancestral tests. No
estimate relating two different schedules is needed as an input. -/
namespace Ties
open Finset MeasureTheory
noncomputable section

variable {p : Word → ℝ} {T : Scale p} {c : ℝ} {V W U : Finset Word}
  {D B L m n : ℕ} {C : Plan p W m n B D}
  {P : Trials V m} {Q : Choice m → Priority p}

def rates (P : Trials V m) (Q : Choice m → Priority p) (a : Choice m) (x : Word) (t : ℝ) :=
  row p ((Q a).order (P.S a t)) x

structure OnTime (T : Scale p) (c : ℝ) (U : Finset Word)
    (P : Trials V m) (Q : Choice m → Priority p) : Prop where
  actual : Actual T P
  tree : ∀ a t, Ancestral (P.S a t)
  empty : ∀ a t, t ≤ 0 → P.S a t = ∅
  low : ∀ a, ∀ x ∈ U, c*T.tick x ≤ P.A a x
  int : ∀ a, ∀ x ∈ U, Integrable (rates P Q a x)
  zero : ∀ a, ∀ x ∈ U, ∫ t, rates P Q a x t = 0
  bound : ∀ a, ∀ x ∈ U, ∀ t, |rates P Q a x t| ≤ 1

namespace OnTime
variable (A : OnTime T c U P Q) {v x : Word}
include A

theorem absent (a : Choice m) (t : ℝ) (h : x ∉ P.S a t) :
    rates P Q a x t = 0 := by
  apply no_row
  intro j e fj
  exact h ((A.tree a t _ ((Q a).mem.mp e)).2 _ List.nil_prefix fj)

def traceAt (e : x ∈ U) (f : v <+: x) (a : Choice m) : Trace (T.tick v) where
  g := rates P Q a x
  int := A.int _ _ e
  area := A.zero _ _ e
  bound := A.bound _ _ e
  outside := by
    intro u hu
    apply A.absent
    rcases hu with g|g
    · simp [A.empty _ _ g]
    · intro hx
      have time := (P.stops _ _ _ ((T.pos v).trans g)).mp hx
      exact g.not_ge (time.le.trans ((A.actual.upper _ _).trans (T.below _ _ f)))

end OnTime

def ScheduleInput (T : Scale p) (c : ℝ) :=
  ∀ (U : Finset Word) {m : ℕ} (Q : Choice m → Priority p),
    ∃ V, U ⊆ V ∧ ∃ P : Trials V m, OnTime T c U P Q

def gather (C : Plan p W m n B D) (L : ℕ) :=
  W ∪ univ.biUnion (fun w : ↥W => groupSites C w L)

theorem gather_mem (C : Plan p W m n B D) (w : ↥W) : groupSites C w L ⊆ gather C L :=
  fun _ e => mem_union_right _ (mem_biUnion.mpr ⟨w,mem_univ _,e⟩)

namespace Layout
variable (A : Layout C)
def buffered (H : Growth p) (h : B+D ≤ L) (sep : separated C L)
    (R : OnTime T c (gather C L) P A.priority) (z : Slot W m) :
    Buffered T c P (baseAt C z) z.2 B D L := by
  have inside (b) : A.G.site (z,b) ∈ gather C L :=
    gather_mem C _ (part_sites C z.1 z.2 L (A.inside h z b))
  have ev := A.marked z
  have e := (ball_mem.mp (center_mem p (baseAt C z) B D)).1
  refine {
    x := A.G.site (z,false)
    y := A.G.site (z,true)
    x_loc := ev.xi
    y_loc := ev.xj
    x_low := fun a => R.low a _ (inside false)
    y_low := fun a => R.low a _ (inside true)
    row := R.traceAt (inside false) (ball_mem.mp ev.xi).1
    iso := fun d => A.G.iso d z
    compare := fun a u _ sub => A.isolate H z a _ (A.solo h sep z sub)
    weak := fun a u _ sub => A.G.nonnegative H ev e
      (rooted_cut (R.tree a u) _) (A.solo h sep z sub)
    strong := ?_ }
  intro a u _ sub hx hy N size
  apply A.G.detected H ev e (rooted_cut (R.tree a u) _) (A.solo h sep z sub)
  · intro b
    cases b
    · exact mem_cut.mpr ⟨hx,e.trans (ball_mem.mp ev.xi).1⟩
    · exact mem_cut.mpr ⟨hy,e.trans (ball_mem.mp ev.xj).1⟩
  · exact (congrArg Finset.card (cut_twice e (P.S a u))).trans_le size

end Layout

theorem ScheduleInput.localBounds (H : Growth p) (s : ScheduleInput T c) : LocalBounds T c := by
  intro m n B D L W C h sep
  obtain ⟨A⟩ := layout_exists C h sep
  obtain ⟨V,e,P,R⟩ := s (gather C L) A.priority
  exact ⟨V,subset_union_left.trans e,fun w => (gather_mem C w).trans e,
    P,R.actual,fun w i => ⟨A.buffered H h sep R (w,i)⟩⟩

theorem no_finite_schedule (H : Growth p) (mass : PersistentMass T.weight)
    (hc : 0 < c) (s : ScheduleInput T c) : ¬ finiteRates p :=
  no_menu (LocalBounds.measured hc (ScheduleInput.localBounds H s)) mass

#print axioms ScheduleInput.localBounds
#print axioms no_finite_schedule
end
end Ties
