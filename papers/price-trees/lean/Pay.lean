import BranchBound

/-! Reward of a single site for the same family of descendant-closed
sets. Linear terms are included once, even outside the chosen set. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U : Finset Word} {j i : Word} {l : List Word}

def chargeAt (p : Word → ℝ) (i j : Word) :=
  2*log 2*bump p i j - bonus (bump p i) j

def pay (p : Word → ℝ) (i : Word) (l : List Word) (U : Finset Word) :=
  ((∑ a ∈ l.toFinset, chargeAt p i a) + (∑ a ∈ U, sweep p (bump p i) 0 l a).2) / p i

lemma pay_row (H : Growth p) (hi : i ∈ l) :
    pay p i l l.toFinset = row p l i + 1 := by
  have e : ∑ a ∈ l.toFinset, bump p i a = p i := by simp [bump,hi]
  unfold pay row surplus
  rw [sum_add_distrib,Prod.snd_add,Prod.snd_sum]
  have eq : (∑ a ∈ l.toFinset, (freeTerm p (bump p i) a).2) =
      (∑ a ∈ l.toFinset, chargeAt p i a) - p i := by
    rw [←e,←sum_sub_distrib]
    rfl
  simp only [Prod.snd_sum,eq]
  rw [div_add_one (H.pos i).ne']
  congr 1
  ring

lemma pay_off (p i) (h : TailOf S U) (e : j ∈ S) (no : j ∉ U)
    (fr : j ∉ l) :
    pay p i (l++[j]) U = pay p i l U + chargeAt p i j / p i := by
  have eq : (l++[j]).toFinset = insert j l.toFinset := by ext; simp
  unfold pay
  rw [eq,sum_insert (by simpa using fr),sweep_append,sweep_cons,sweep_nil,h.untouched e no,
      ←add_div]
  congr 1
  ring

lemma pay_on (H : Growth p) (i) (h : TailOf S U) (s : Ancestral S)
    (e : j ∈ U) (fr : j ∉ l) :
    ∃ z ∈ band, pay p i (l++[j]) U = entropy z * (bump p i j / p i) +
      gate z * pay p i l U +
      (1-gate z) * (pay p i l (offPath U j) - bonus (bump p i) j / p i) := by
  obtain ⟨k,hk⟩ := h.suffix s e
  refine ⟨_,partial_band H (bump p i) l j k,?_⟩
  have eq : (l++[j]).toFinset = insert j l.toFinset := by ext; simp
  unfold pay
  rw [eq,sum_insert (by simpa using fr),sweep_append,sweep_cons,sweep_nil,
    hk.change,hk.split (sweep p (bump p i) 0 l),absent_zero _ _ rfl fr,add_zero]
  simp only [Prod.snd_add,Prod.snd_sub,evalPath,pushSoft,children,response,phaseAt]
  rw [show (pathInput p (bump p i) (sweep p (bump p i) 0 l) j k).2 =
    bonus (bump p i) j + (part (sweep p (bump p i) 0 l) j k j.length).2 by rfl]
  unfold chargeAt
  ring

lemma pay_nil (p i U) : pay p i [] U = 0 := by simp [pay]

lemma mix_interval {a b x y g : ℝ} (u : a ≤ x ∧ x ≤ b) (v : a ≤ y ∧ y ≤ b)
    (z : 0 ≤ g ∧ g ≤ 1) : a ≤ g*x+(1-g)*y ∧ g*x+(1-g)*y ≤ b := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left u.1 z.1,
      mul_le_mul_of_nonneg_left v.1 (sub_nonneg.mpr z.2)]
  linarith [mul_le_mul_of_nonneg_left u.2 z.1,
    mul_le_mul_of_nonneg_left v.2 (sub_nonneg.mpr z.2)]

#print axioms pay_row
#print axioms pay_on
end
end Ties
