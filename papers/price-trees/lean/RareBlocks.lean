import FiniteReduction

/-! A fixed charge budget on all separated collections implies
vanishing mass at individual levels, without averaging in depth. -/
namespace Ties
open Finset Filter
open scoped Classical
noncomputable section
variable {p μ : Word → ℝ} {F : Word → Prop} {W U : Finset Word}
  {L n : ℕ} {ε : ℝ}

def share (μ : Word → ℝ) (F : Word → Prop) (n : ℕ) :=
  ∑ w ∈ (level n).filter F, μ w

lemma at_level (h : U ⊆ level n) (L) : Spaced U L := by
  intro a u b v ne w i j
  have x := (ball_mem.mp i).1
  have y := (ball_mem.mp j).1
  have e := (level_mem.mp (h u)).trans (level_mem.mp (h v)).symm
  exact (List.prefix_or_prefix_of_prefix x y).elim
    (fun l => ne (l.eq_of_length e)) (fun l => ne (l.eq_of_length e.symm).symm)

lemma new_level (w : Spaced W L) (t : U ⊆ level n)
    (e : W.sup List.length + L < n) : Disjoint W U ∧ Spaced (W ∪ U) L := by
  have gap (a) (i : a ∈ W) (b) (j : b ∈ U) : a.length + L < b.length := by
    rw [level_mem.mp (t j)]
    exact lt_of_le_of_lt (Nat.add_le_add_right (le_sup (f:=List.length) i) L) e
  have far (a) (i : a ∈ W) (b) (j : b ∈ U) (y) (m : y ∈ ball a L) (k : y ∈ ball b L) :=
    (gap a i b j).not_ge ((ball_mem.mp k).1.length_le.trans (ball_mem.mp m).2)
  constructor
  · exact disjoint_left.mpr (fun a i j => by have := gap a i a j; omega)
  intro a u b v ne x i j
  rcases mem_union.mp u with h|h <;> rcases mem_union.mp v with g|g
  · exact w a h b g ne x i j
  · exact far a h b g x i j
  · exact far b g a h x j i
  exact at_level t L a h b g ne x i j

theorem far_apart (h : ∀ k, ∃ n ≥ k, ε ≤ share μ F n) (L m : ℕ) :
    ∃ W : Finset Word, Spaced W L ∧ (∀ w ∈ W, F w) ∧ m*ε ≤ ∑ i ∈ W, μ i := by
  induction m with
  | zero => exact ⟨∅,by simp [Spaced],by simp,by simp⟩
  | succ m ih =>
    obtain ⟨W,g,u,b⟩ := ih
    obtain ⟨n,e,a⟩ := h (W.sup List.length+L+1)
    obtain ⟨d,v⟩ := new_level g (filter_subset F (level n)) e
    refine ⟨_,v,fun i t => (mem_union.mp t).elim (u i) (fun f => (mem_filter.mp f).2),?_⟩
    rw [sum_union d,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add b a

def Crowded (p : Word → ℝ) (n B D m : ℕ) (w : Word) :=
  Nonempty (Copies p w n B D m)

theorem rare_blocks (r : TrialInput p μ) (D : ℕ) :
    ∃ B m : ℕ, 0 < m ∧ ∀ n : ℕ, ∀ ε > 0, ∀ᶠ j in atTop,
      share μ (Crowded p n B D m) j < ε := by
  obtain ⟨B,J,K,test⟩ := r D
  obtain ⟨m,hm,pos⟩ := ((enough_bits J K).and (eventually_gt_atTop 0)).exists
  refine ⟨B,m,pos,?_⟩
  intro n ε h
  obtain ⟨L,c,hc,run⟩ := test m n pos
  obtain ⟨l,hl⟩ := exists_nat_gt ((Fintype.card (PairIndex m K):ℝ)*2/(c*ε))
  rw [eventually_atTop]
  by_contra! u
  obtain ⟨W,v,a,k⟩ := far_apart u L l
  obtain ⟨V,sub,P,obs,scale⟩ := run W v a
  have b := selected P sub hm (fun w => c*μ w) obs scale
  rw [←mul_sum] at b
  have g := (div_lt_iff₀ (mul_pos hc h)).mp hl
  linarith [mul_le_mul_of_nonneg_left k hc.le]

#print axioms far_apart
#print axioms rare_blocks
end
end Ties
