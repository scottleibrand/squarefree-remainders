import Splice

/-! A family of incomparable roots can all be credited on a single
later level at a uniform loss. Each of them needs only one child. -/
namespace Ties
open Finset Real
noncomputable section
variable {p q : Word → ℝ} {a b : Word} {n : ℕ}

abbrev RichLevels := ∀ n, ceilingTrial n blockExponent

def branchSum (p : Word → ℝ) (n : ℕ) (a : Word) :=
  ∑ w ∈ cut a (level n), (p w)^(-blockExponent)

lemma admissible_top (H : Growth p) (o : p [] = 1) (X : LocalTests p) (n) :
    TopTests p n := by
  have g : Block [] (([] : Word).length+n) p :=
    ⟨nodes_mem.mpr (by simp),H,o,fun _ _ => X [] _⟩
  simpa [show restrictPrice p [] = p by ext i; simp [restrictPrice]] using g.top

lemma common_cap (H : Growth p) (X : TopTests p n) :
    levelSum p n blockExponent ≤ (15:ℝ)^blockExponent/2 := by
  obtain ⟨_,A,k⟩ := power_transfer H X benchmark_pos
  apply le_trans k
  apply (mul_le_mul_of_nonneg_left (ready_bound A) (by positivity : 0 ≤ (3:ℝ)^blockExponent)).trans_eq
  rw [←mul_div_assoc,←mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

lemma reset_level (h : RichLevels) (n) :
    ∃ q, Ready q n ∧ 1 ≤ (3:ℝ)^blockExponent * resetMass q n blockExponent := by
  obtain ⟨p,H,o,X,m⟩ := h n
  obtain ⟨q,A,k⟩ := power_transfer H (admissible_top H o X n) benchmark_pos
  exact ⟨q,A,m.trans k⟩

lemma splice_sum (H : Growth p) (A : Ready q n) (a : Word) :
    branchSum (splice p q a) ((socket a).length+n) (socket a) =
      (5*p a)^(-blockExponent) * resetMass q n blockExponent := by
  rw [branchSum,hang_level,sum_hang,resetMass,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [splice_inside,mul_rpow (by have := H.pos a; positivity) (A.G.pos _).le]

lemma pay_level (Y : RichLevels) (H : Growth p) (X : TopTests p n)
    (e : a.length < n) :
    ∃ r, Growth r ∧ TopTests r n ∧ (∀ w, ¬socket a <+: w → r w = p w) ∧
      (p a)^(-blockExponent) ≤ (15:ℝ)^blockExponent * branchSum r n a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (socket a).length ≤ n by
    simpa [socket] using e)
  obtain ⟨q,A,c⟩ := reset_level Y k
  let r := splice p q a
  have G := splice_growth H A a
  refine ⟨r,G,splice_top H A X,fun _ f => (splice_outside _ _ f).1.symm,?_⟩
  have sub {j} : branchSum r j (socket a) ≤ branchSum r j a := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun w m => mem_cut.mpr ⟨(mem_cut.mp m).1,
        (List.prefix_append _ _).trans (mem_cut.mp m).2⟩
    exact fun i _ _ => (rpow_pos_of_pos (G.pos i) _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left sub (by positivity))
  dsimp only [r]
  rw [splice_sum H A,show (15:ℝ)=3*5 by norm_num,mul_rpow (by norm_num) (by norm_num),
    mul_rpow (by norm_num) (H.pos _).le,rpow_neg (by norm_num : (0:ℝ)≤5)]
  apply le_trans (le_mul_of_one_le_right (rpow_pos_of_pos (H.pos a) (-blockExponent)).le c)
  apply le_of_eq
  have g : 0 < (5:ℝ)^blockExponent := by positivity
  field_simp

#print axioms common_cap
#print axioms reset_level
#print axioms pay_level
end
end Ties
