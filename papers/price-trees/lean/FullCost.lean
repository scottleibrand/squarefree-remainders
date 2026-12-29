import Homogeneous

/-! The weighted sum of all row entries is the score of the test,
independent of priority. Hence peeling uses exactly the assigned cost. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {C : State} {E : Word → State}
  {V S : Finset Word} {l : List Word} {j : Word}

def InBalance (S : Finset Word) (C : State) (E : Word → State) :=
  ∀ w, Accounts S (C w) (fun i => E i w)

lemma InBalance.eval (H : Growth p) (h : Ancestral S) (e : j ∈ S) (b : InBalance S C E)
    (k : ℕ) : Accounts S (evalPath p 0 C j k)
      (fun i => evalPath p (bump p i) (E i) j k) := by
  have pth : Accounts S (part C j k j.length) (fun i => part (E i) j k j.length) :=
    Accounts.sum (Ico k j.length) (A:=fun m => C (j.take m))
      (F:=fun i m => E i (j.take m)) (fun _ _ => b _)
  exact Accounts.soft H e ((Accounts.at_bonus p h e).add pth)

lemma InBalance.add (H : Growth p) (h : Ancestral S) (e : j ∈ S) (b : InBalance S C E) :
    InBalance S (addSplit p 0 C j) (fun i => addSplit p (bump p i) (E i) j) := by
  intro a
  by_cases g : a = j
  · subst a
    simp only [at_birth]
    exact (Accounts.soft H e (Accounts.at_bonus p h e)).sub (Accounts.sons p e)
  by_cases f : a <+: j
  · have w := earlier_iff.mpr ⟨f,g⟩
    simp only [at_ancestor _ _ _ w]
    exact (b.eval H h e _).sub (b.eval H h e _)
  simp only [away _ _ _ f]
  exact b a

lemma InBalance.run (H : Growth p) (h : Ancestral S) (e : ∀ j ∈ l, j ∈ S) (b : InBalance S C E) :
    InBalance S (sweep p 0 C l) (fun i => sweep p (bump p i) (E i) l) := by
  induction l generalizing C E with
  | nil => exact b
  | cons j l ih =>
    exact ih (fun _ g => e _ (List.mem_cons_of_mem _ g)) (b.add H h (e _ List.mem_cons_self))

theorem score_total (H : Growth p) (Q : Priority p) (h : Ancestral S) :
    ∑ i ∈ S, p i*score Q S i = cost p S := by
  have init : InBalance S 0 (fun _ => 0) := fun _ => Accounts.zero _
  let l := Q.order S
  have b := init.run H h (l:=l) (fun _ e => Q.mem.mp e)
  have a : Accounts S (surplus p 0 l) (fun i => surplus p (bump p i) l) := by
    refine Accounts.sum l.toFinset (A:=fun x => freeTerm p 0 x + sweep p 0 0 l x)
      (F:=fun i x => freeTerm p (bump p i) x + sweep p (bump p i) 0 l x) ?_
    intro x e
    rw [show l.toFinset = S from Q.as_set _] at e
    exact (Accounts.free p h e).add (b x)
  have eq := price_independent H 0 0 (Q.sorted S) ((Priority.basic p).sorted S)
    (fun _ => Q.mem.trans (Priority.mem _).symm)
  unfold cost
  rw [←eq,←a.total]
  apply sum_congr rfl
  intro i _
  exact mul_div_cancel₀ _ (H.pos i).ne'

lemma total_in (H : Growth p) (Q : Priority p) (h : Ancestral S) (e : S ⊆ V) :
    ∑ i ∈ V, p i*score Q S i = cost p S := by
  rw [← score_total H Q h]
  symm
  exact sum_subset e fun i _ g => by rw [score_absent Q h g,mul_zero]

def Paid (V : Finset Word) (Q : Priority p) (A c : Word → ℝ) :=
  ∀ i, Earns (fun t => score Q (active V A t) i) (c i)

variable {Q : Priority p} {A c : Word → ℝ}

lemma Paid.test (h : Paid V Q A c) (U : Finset Word) (q : Word → ℝ) :
    Earns (fun t => ∑ i ∈ U, q i*score Q (active V A t) i) (∑ i ∈ U, q i*c i) :=
  earns_sum (F:=fun i t => q i*score Q (active V A t) i) U (fun i _ => (h i).scale (q i))

theorem Paid.account (H : Growth p) (a : Times V A) (h : Paid V Q A c) :
    Earns (fun t => cost p (active V A t)) (∑ i ∈ V, p i*c i) :=
  (h.test V p).congr (Filter.Eventually.of_forall (fun t =>
    total_in H Q (a.tree t) (active_sub V A t)))

#print axioms score_total
#print axioms Paid.account
end
end Ties
