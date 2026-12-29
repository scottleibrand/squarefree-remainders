import Pay

/-! Classify updates relative to a particular site i. Only adding
i itself or one of its two immediate children forces a new term. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U : Finset Word} {j i : Word} {l : List Word}

def Vacant (i : Word) (l : List Word) := ∀ b, i++[b] ∉ l
def Filled (i : Word) (l : List Word) := ∀ b, i++[b] ∈ l

lemma below_child (s : Ancestral l.toFinset) (e : j ∈ l) (g : earlier i j) :
    ∃ b, i++[b] ∈ l := by
  obtain ⟨⟨v,rfl⟩,ne⟩ := earlier_iff.mp g
  cases v with
  | nil => simp at ne
  | cons b v =>
    exact ⟨b,List.mem_toFinset.mp ((s _ (List.mem_toFinset.mpr e)).2 _
      List.nil_prefix (by simp))⟩

lemma vacant_iff (s : Ancestral l.toFinset) : Vacant i l ↔ Bottom l.toFinset i := by
  constructor
  · intro h j e g
    by_contra ne
    obtain ⟨b,hb⟩ := below_child s (List.mem_toFinset.mp e) (earlier_iff.mpr ⟨g,ne⟩)
    exact h _ hb
  intro h b e
  have eq := h (i++[b]) (List.mem_toFinset.mpr e) (List.prefix_append _ _)
  simpa using congrArg List.length eq

lemma pay_unseen (p : Word → ℝ) (U : Finset Word) (s : Ancestral l.toFinset) (e : i ∉ l) :
    pay p i l U = 0 := by
  have g : ∀ j ∈ l, ¬i <+: j := fun j hj h =>
    e (List.mem_toFinset.mp ((s _ (List.mem_toFinset.mpr hj)).2 _ List.nil_prefix h))
  have z := zero_vel_run p (C:=0) g (fun _ => rfl)
  have a : ∑ j ∈ l.toFinset, chargeAt p i j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨b,c⟩ := bump_off p (g _ (List.mem_toFinset.mp hj))
    rw [chargeAt,b,c,mul_zero,sub_zero]
  simp [pay,a,Prod.snd_sum,z]

lemma bonus_none (p) (g : ∀ b, j ≠ i++[b]) : bonus (bump p i) j = 0 := by
  cases j using List.reverseRecOn with
  | nil => simp [bonus]
  | append_singleton u b =>
    have ne : u ≠ i := by rintro rfl; exact g b rfl
    simp [bonus_child,bump,ne]

lemma bonus_self (p i) : bonus (bump p i) i = 0 := by
  apply bonus_none
  intro b eq
  simpa using congrArg List.length eq

lemma pay_start (H : Growth p) (h : TailOf S U) (s : Ancestral S) (m : i ∈ S)
    (d : Ancestral l.toFinset) (fr : i ∉ l) :
    (i ∈ U → 103/100 ≤ pay p i (l++[i]) U ∧ pay p i (l++[i]) U ≤ 11/10) ∧
    (i ∉ U → pay p i (l++[i]) U = 2 * log 2) := by
  constructor
  · intro g
    obtain ⟨z,e,hz⟩ := pay_on H i h s g fr
    rw [hz,pay_unseen _ _ d fr,pay_unseen _ _ d fr,bonus_self]
    have u := entropy_floor e
    have v := (entropy_interval e).2.trans (by linarith [log_three_lt_d9] : log 3 ≤ 11/10)
    simpa [bump,(H.pos i).ne'] using And.intro u v
  intro g
  rw [pay_off _ _ h m g fr,pay_unseen _ _ d fr,chargeAt,bonus_self]
  simp [bump,(H.pos i).ne']

lemma pay_quiet (H : Growth p) (h : TailOf S U) (s : Ancestral S)
    (m : j ∈ S) (fr : j ∉ l) (a : j ≠ i) (b : ∀ c, j ≠ i++[c]) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 ∧ pay p i (l++[j]) U =
      g * pay p i l U + (1-g) * pay p i l (offPath U j) := by
  by_cases e : j ∈ U
  · obtain ⟨z,hz,w⟩ := pay_on H i h s e fr
    obtain ⟨x,y⟩ := gate_limits hz
    refine ⟨gate z,by linarith,by linarith,?_⟩
    rw [w,bonus_none _ b]
    simp [bump,a]
  refine ⟨1,zero_le_one,le_rfl,?_⟩
  rw [pay_off _ _ h m e fr,chargeAt,bonus_none _ b]
  simp [bump,a]

lemma pay_child (H : Growth p) (h : TailOf S U) (s : Ancestral S)
    {b : Bool} (m : i++[b] ∈ S) (fr : i++[b] ∉ l) :
    (i ∉ U ∧ pay p i (l++[i++[b]]) U = pay p i l U - log 2) ∨
    i++[b] ∈ U ∧ ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1/2 ∧ pay p i (l++[i++[b]]) U =
      g * pay p i l U + (1-g) * (pay p i l (offPath U (i++[b])) - log 2) := by
  have ne : i++[b] ≠ i := by intro z; simpa using congrArg List.length z
  by_cases e : i++[b] ∈ U
  · obtain ⟨z,hz,w⟩ := pay_on H i h s e fr
    obtain ⟨x,y⟩ := gate_limits hz
    refine Or.inr ⟨e,gate z,by linarith,y,?_⟩
    rw [w,bonus_child]
    simp [bump,ne,(H.pos i).ne']
  left
  refine ⟨fun a => e (h.2 _ a _ m (List.prefix_append _ _)),?_⟩
  rw [pay_off _ _ h m e fr,chargeAt,bonus_child]
  simp [bump,ne,neg_div,(H.pos i).ne',sub_eq_add_neg]

#print axioms pay_start
#print axioms pay_quiet
#print axioms pay_child
end
end Ties
