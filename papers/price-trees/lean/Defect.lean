import Tangent

/-! Compare pressure on an alternate tree q with the simultaneous
tangent evaluated at q. One local loss and a convex combination give
the entire new error on a descendant-closed set. -/
namespace Ties
open Finset
noncomputable section
variable {S U : Finset Word} {p q : Word → ℝ} {j : Word} {k : ℕ}
  {C E : State} {x y b R : ℝ}

def err (C E : State) (U : Finset Word) : ℝ :=
  (∑ a ∈ U, E a).1 - (∑ a ∈ U, C a).2

def phaseAt (p f : Word → ℝ) (C : State) (j : Word) (k : ℕ) :=
  (pathInput p f C j k).1 / p j

def penaltyAt (p q : Word → ℝ) (C E : State) (j : Word) (k : ℕ) :=
  loss (q j) (pathInput q 0 E j k).1 (phaseAt p q C j k)

lemma SuffixAt.err_step (h : SuffixAt U j k) (p q : Word → ℝ)
    (a : C j = 0) (b : E j = 0) :
    let g := gate (phaseAt p q C j k)
    err (addSplit p q C j) (addSplit q 0 E j) U =
      penaltyAt p q C E j k + g * err C E U + (1-g)*err C E (offPath U j) := by
  intro g
  unfold err
  rw [h.change,h.change,h.split E,h.split C,a,b]
  simp only [penaltyAt,loss,response,evalPath,pushSoft,children,pathInput,leaf,g,phaseAt,Prod.fst_add,
    Prod.snd_add,Prod.snd_sub,Prod.fst_sub,Prod.fst_zero,Prod.snd_zero]
  ring

def Accuracy (S : Finset Word) (C E : State) (R : ℝ) :=
  ∀ U, TailOf S U → 0 ≤ err C E U ∧ err C E U ≤ R

lemma Accuracy.zero (S) : Accuracy S 0 0 0 := by
  intro U _
  simp [err]

lemma mix_bound {a g : ℝ} (hx : 0 ≤ x ∧ x ≤ R) (hy : 0 ≤ y ∧ y ≤ R)
    (hb : 0 ≤ a ∧ a ≤ b) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 ≤ a + g*x + (1-g)*y ∧ a + g*x + (1-g)*y ≤ R + b := by
  have v := sub_nonneg.mpr hg.2
  exact ⟨add_nonneg (add_nonneg hb.1 (mul_nonneg hg.1 hx.1)) (mul_nonneg v hy.1),
    by linarith [hb.2,mul_le_mul_of_nonneg_left hx.2 hg.1,mul_le_mul_of_nonneg_left hy.2 v]⟩

theorem Accuracy.step (s : Ancestral S) (e : j ∈ S)
    (h : Accuracy S C E R) (u : ∀ k, phaseAt p q C j k ∈ band) (a : C j = 0) (b : E j = 0)
    (hb : ∀ k, k ≤ j.length → 0 ≤ penaltyAt p q C E j k ∧ penaltyAt p q C E j k ≤ x) :
    Accuracy S (addSplit p q C j) (addSplit q 0 E j) (R+x) := by
  intro U hu
  by_cases m : j ∈ U
  · obtain ⟨k,hk⟩ := hu.suffix s m
    rw [hk.err_step _ _ a b]
    refine mix_bound (h _ hu) (h _ (hu.off j)) (hb k hk.1) ?_
    obtain ⟨l,r⟩ := gate_limits (u k)
    constructor <;> linarith
  unfold err
  rw [hu.untouched e m,hu.untouched e m]
  exact ⟨(h _ hu).1,(h _ hu).2.trans (le_add_of_nonneg_right
    ((hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2))⟩

theorem partial_safe (H : Growth p) (l : List Word) :
    Safe p (sweep p 0 0 l) := by
  exact (Safe.zero H).run H (fun w => by simpa using (H.pos w).le) _

theorem partial_band (H : Growth p) (q : Word → ℝ) (l : List Word) (j : Word) (k : ℕ) :
    phaseAt p q (sweep p q 0 l) j k ∈ band := by
  have e := Same.directions p 0 q (C:=0) (E:=0) (fun _ => rfl) l
  unfold phaseAt
  rw [e.atInput]
  exact (partial_safe H l).inputs H q j k

#print axioms SuffixAt.err_step
#print axioms Accuracy.step
end
end Ties
