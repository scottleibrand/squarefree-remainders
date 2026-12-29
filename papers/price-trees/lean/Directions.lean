import Blend

/-! Evaluate the entire weighted sum of derivatives in one pass. -/
namespace Ties
open Finset
noncomputable section
variable {p q : Word → ℝ} {C : State} {E : Word → State}
  {V S : Finset Word} {l : List Word} {j : Word}

def Blended (p q : Word → ℝ) (S : Finset Word) (C : State) (E : Word → State) :=
  ∀ w, Blend p q S (C w) (fun i => E i w)

lemma Blended.eval (H : Growth p) (h : Ancestral S) (e : j ∈ S) (b : Blended p q S C E)
    (k : ℕ) : Blend p q S (evalPath p q C j k)
      (fun i => evalPath p (bump p i) (E i) j k) := by
  have pth : Blend p q S (part C j k j.length) (fun i => part (E i) j k j.length) :=
    Blend.sum (Ico k j.length) (A:=fun m => C (j.take m))
      (F:=fun i m => E i (j.take m)) (fun _ _ => b _)
  exact Blend.soft H e ((Blend.at_bonus H q h e).add pth)

lemma Blended.add (H : Growth p) (h : Ancestral S) (e : j ∈ S) (b : Blended p q S C E) :
    Blended p q S (addSplit p q C j) (fun i => addSplit p (bump p i) (E i) j) := by
  intro a
  by_cases g : a = j
  · subst a
    simp only [at_birth]
    exact (Blend.soft H e (Blend.at_bonus H q h e)).sub (Blend.sons H q e)
  by_cases f : a <+: j
  · have w := earlier_iff.mpr ⟨f,g⟩
    simp only [at_ancestor _ _ _ w]
    exact (b.eval H h e _).sub (b.eval H h e _)
  simp only [away _ _ _ f]
  exact b a

lemma Blended.run (H : Growth p) (h : Ancestral S) (e : ∀ j ∈ l, j ∈ S) (b : Blended p q S C E) :
    Blended p q S (sweep p q C l) (fun i => sweep p (bump p i) (E i) l) := by
  induction l generalizing C E with
  | nil => exact b
  | cons j l ih =>
    exact ih (fun _ g => e _ (List.mem_cons_of_mem _ g)) (b.add H h (e _ List.mem_cons_self))

theorem score_direction (H : Growth p) (q : Word → ℝ) (Q : Priority p) (h : Ancestral S) :
    ∑ i ∈ S, q i*score Q S i = (surplus p q (Q.order S)).2 := by
  have init : Blended p q S 0 (fun _ => 0) := fun _ => Blend.zero _ _ _
  let l := Q.order S
  have b := init.run H h (l:=l) (fun _ e => Q.mem.mp e)
  have a : Blend p q S (surplus p q l) (fun i => surplus p (bump p i) l) := by
    refine Blend.sum l.toFinset (A:=fun x => freeTerm p q x + sweep p q 0 l x)
      (F:=fun i x => freeTerm p (bump p i) x + sweep p (bump p i) 0 l x) ?_
    intro x e
    rw [show l.toFinset = S from Q.as_set _] at e
    exact (Blend.free H q h e).add (b x)
  rw [← a.total]
  apply sum_congr rfl
  intro i _
  change q i * ((surplus p (bump p i) l).2 / p i) = _
  rw [← mul_div_assoc,div_mul_eq_mul_div]

theorem OnBranch.income_eq {r : Word} (g : OnBranch r q) (H : Growth p)
    (Q : Priority p) (h : Ancestral S) :
    income Q r S q = (surplus p q (Q.order S)).2 := by
  rw [income,←score_direction H q Q h]
  apply sum_subset (filter_subset _ _)
  intro i e no
  rw [g.2 _ (fun m => no (mem_cut.mpr ⟨e,m⟩)),zero_mul]

#print axioms OnBranch.income_eq
end
end Ties
