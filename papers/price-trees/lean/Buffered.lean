import Window

/-! Local comparisons are only needed on actual cuts. A bound on the
number of active descendants is needed only for the positive jump. -/
namespace Ties
open Finset
noncomputable section

variable {p : Word → ℝ} {T : Scale p} {c : ℝ} {V W : Finset Word}
  {m n D B L : ℕ} {P : Trials V m} {r : Word} {i : Fin m}

structure Buffered (T : Scale p) (c : ℝ) (P : Trials V m)
    (r : Word) (i : Fin m) (B D L : ℕ) where
  x : Word
  y : Word
  x_loc : x ∈ ball (center p r B D) D
  y_loc : y ∈ ball (center p r B D) D
  x_low : ∀ a, c*T.tick x ≤ P.A a x
  y_low : ∀ a, c*T.tick y ≤ P.A a y
  row : Choice m → Trace (T.tick (center p r B D))
  iso : Bool → Finset Word → ℝ
  compare : ∀ a, ∀ u > 0, cut r (P.S a u) ⊆ ball r L →
    |(row a).g u - iso (a i) (cut r (P.S a u))| ≤ outsideBound B
  weak : ∀ a, ∀ u > 0, cut r (P.S a u) ⊆ ball r L →
    0 ≤ iso true (cut r (P.S a u)) - iso false (cut r (P.S a u))
  strong : ∀ a, ∀ u > 0, cut r (P.S a u) ⊆ ball r L →
    x ∈ P.S a u → y ∈ P.S a u → ∀ N, #(cut (center p r B D) (P.S a u)) ≤ N →
    contrast D N ≤ iso true (cut r (P.S a u)) - iso false (cut r (P.S a u))

namespace Window
variable (R : Window T c D)
include R in
theorem active (hc : 0 < c) (a : Choice m) {u : ℝ}
    (hu : 0 < u) (h : u ≤ 2*(R.G.a*T.tick (center p r R.B D)))
    {x : Word} (hx : x ∈ ball (center p r R.B D) D) (low : c*T.tick x ≤ P.A a x) :
    x ∈ P.S a u := by
  apply (P.stops _ _ _ hu).mpr
  have g := mul_lt_mul_of_pos_right R.early (T.pos (center p r R.B D))
  have t := mul_le_mul_of_nonneg_left (T.reach _ _ _ hx) hc.le
  linarith

def readings (hc : 0 < c) (U : Actual T P)
    (E : Buffered T c P r i R.B D R.L) : Readings T R.G P r i R.B D R.L := by
  have info (a : Choice m) (u : ℝ) (e : R.G.start*T.tick (center p r R.B D) ≤ u) :
      0 < u ∧ cut r (P.S a u) ⊆ ball r R.L ∧ P.S a u ∩ ball r R.L = cut r (P.S a u) := by
    have hu := (mul_pos R.G.start_pos (T.pos _)).trans_le e
    have t := (mul_le_mul_of_nonneg_left (T.reach _ _ _ (center_mem p r R.B D))
      R.G.start_pos.le).trans e
    rw [← mul_assoc] at t
    exact ⟨hu,R.footprint.contains U a r hu t,R.footprint.sees U a r hu t⟩
  refine ⟨E.row,E.iso,?_,?_⟩
  · intro a u e
    obtain ⟨hu,sub,eq⟩ := info a u e.1
    rw [eq]
    exact (E.compare a u hu sub).trans R.far
  · intro a u e
    obtain ⟨hu,sub,eq⟩ := info a u e.1
    rw [eq,pulse]
    by_cases h : u ∈ Set.Icc (R.G.a*T.tick (center p r R.B D)) (2*(R.G.a*T.tick (center p r R.B D)))
    · rw [Set.indicator_of_mem h,R.bound]
      exact E.strong a u hu sub (R.active hc a hu h.2 E.x_loc (E.x_low a))
        (R.active hc a hu h.2 E.y_loc (E.y_low a)) _
        ((card_le_card (R.limit.contains U a _ hu h.1)).trans (ball_size _ _))
    · rw [Set.indicator_of_notMem h]
      exact E.weak _ _ hu sub

theorem readable (hc : 0 < c) (U : Actual T P)
    (E : Buffered T c P r i R.B D R.L) : Nonempty (Readings T R.G P r i R.B D R.L) :=
  ⟨R.readings hc U E⟩

end Window

def separated (C : Plan p W m n B D) (L : ℕ) :=
  ∀ w w' : ↥W, ∀ i j : Fin m, ∀ u, u ∈ ball (anchor C w i) L →
      u ∈ ball (anchor C w' j) L → w = w' ∧ i = j

def LocalBounds (T : Scale p) (c : ℝ) :=
  ∀ {m n B D L : ℕ} {W : Finset Word} (C : Plan p W m n B D), B+D ≤ L → separated C L →
    ∃ V : Finset Word, W ⊆ V ∧ (∀ w : ↥W, groupSites C w L ⊆ V) ∧
      ∃ P : Trials V m, Actual T P ∧ ∀ w : ↥W, ∀ i : Fin m,
        Nonempty (Buffered T c P (anchor C w i) i B D L)

theorem LocalBounds.measured (hc : 0 < c) (H : LocalBounds T c) : Measured T := by
  intro D
  obtain ⟨R⟩ := choose_window T hc D
  refine ⟨R.G,R.B,R.L,?_⟩
  intro m n W C sep
  obtain ⟨V,sub,sites,U,A,data⟩ := H C R.reach sep
  exact ⟨V,sub,sites,U,A,fun w i => (data w i).elim (R.readable hc A)⟩

#print axioms Window.readable
#print axioms LocalBounds.measured
end
end Ties
