import Scales

/-! Disjoint locations for the independent bits. All addresses live in
the same tree. Copies in a given block have equal anchor prices. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {m n B D L : ℕ} {W : Finset Word}

abbrev Plan (p : Word → ℝ) (W : Finset Word) (m n B D : ℕ) :=
  ∀ w : ↥W, Copies p w.val n B D m

def anchor (C : Plan p W m n B D) (w : ↥W) (i : Fin m) := (C w).v i

theorem anchor_mem (C : Plan p W m n B D) (w : ↥W) (i : Fin m) :
    anchor C w i ∈ ball w.val n :=
  ball_mem.mpr ⟨(C w).below i, ((C w).depth i).le⟩

theorem buffer_inside (C : Plan p W m n B D) (w : ↥W) (i : Fin m) :
    ball (anchor C w i) L ⊆ ball w.val (n+L) := by
  intro u hu
  have ev := ball_mem.mp (anchor_mem C w i)
  have e := ball_mem.mp hu
  exact ball_mem.mpr ⟨ev.1.trans e.1,by omega⟩

theorem disjoint_buffers (C : Plan p W m n B D) (h : Spaced W (n+L))
    (w w' : ↥W) (i j : Fin m) {u : Word}
    (h₁ : u ∈ ball (anchor C w i) L) (h₂ : u ∈ ball (anchor C w' j) L) :
    w = w' ∧ i = j := by
  by_cases eq : w = w'
  · subst w'
    refine ⟨rfl,?_⟩
    by_contra ne
    exact (C w).separate i j ne u (ball_mem.mp h₁).1 (ball_mem.mp h₂).1
  · exact (h _ w.property _ w'.property (fun e => eq (Subtype.ext e)) u
      (buffer_inside C w i h₁) (buffer_inside C w' j h₂)).elim

def groupSites (C : Plan p W m n B D) (w : ↥W) (L : ℕ) :=
  univ.biUnion (fun i => ball (anchor C w i) L)

lemma small_sites (C : Plan p W m n B D) (w : ↥W) (L : ℕ) :
    #(groupSites C w L) ≤ m*#(nodes L) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin m, #(nodes L) := sum_le_sum (fun _ _ => ball_size _ _)
    _ = _ := by simp

lemma part_sites (C : Plan p W m n B D) (w : ↥W) (i : Fin m) (L : ℕ) :
    ball (anchor C w i) L ⊆ groupSites C w L :=
  fun _ e => mem_biUnion.mpr ⟨i,mem_univ _,e⟩

lemma group_inside (C : Plan p W m n B D) (w : ↥W) (L : ℕ) :
    groupSites C w L ⊆ ball w.val (n+L) := by
  intro u hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  exact buffer_inside C w i hi

variable (T : Scale p)

def duration (C : Plan p W m n B D) (w : ↥W) (hm : 0 < m) :=
  T.tick (anchor C w ⟨0,hm⟩) / T.low 1

theorem duration_pos (C : Plan p W m n B D) (w : ↥W) (hm : 0 < m) :
    0 < duration T C w hm := div_pos (T.pos _) (T.low_pos _)

lemma duration_band (C : Plan p W m n B D) (w : ↥W) (hm : 0 < m) (i : Fin m) :
    T.low 1 ^ 2 * duration T C w hm ≤ T.tick (anchor C w i) ∧
    T.tick (anchor C w i) ≤ duration T C w hm := by
  have f (i j) := T.near (anchor C w i) (anchor C w j) ((C w).near j i (T.price _))
  have u := T.low_pos 1
  unfold duration
  rw [pow_two,←mul_div_assoc,le_div_iff₀ u,div_le_iff₀ u]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (f ⟨0,hm⟩ i) u.le]
  simpa [mul_comm] using f i ⟨0,hm⟩

lemma duration_low (C : Plan p W m n B D) (w : ↥W) (hm : 0 < m) :
    T.low n * T.tick w.val ≤ duration T C w hm :=
  (T.reach _ _ _ (anchor_mem C w ⟨0,hm⟩)).trans (duration_band T C w hm _).2

#print axioms disjoint_buffers
#print axioms duration_band
#print axioms duration_low
end
end Ties
