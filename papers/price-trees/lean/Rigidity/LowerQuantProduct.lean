import Rigidity.ProductBits
import Rigidity.HistoryMoment
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def lowerAvg (p : HistoryLaw X) (f : X → ℝ) := ∑ x, p.mass x * f x

def lowerPr (p : HistoryLaw X) (E : X → Prop) := ∑ x, if E x then p.mass x else 0

theorem lower_avg_mono (p : HistoryLaw X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.mass x → f x ≤ g x) :
    lowerAvg p f ≤ lowerAvg p g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with e|e
  · simp [←e]
  exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem lower_avg_le (p : HistoryLaw X) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, 0 < p.mass x → f x ≤ c) : lowerAvg p f ≤ c := by
  simpa [lowerAvg,←sum_mul,p.total] using lower_avg_mono p (g := fun _ => c) h

theorem lower_avg_ge (p : HistoryLaw X) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, 0 < p.mass x → c ≤ f x) : c ≤ lowerAvg p f := by
  simpa [lowerAvg,←sum_mul,p.total] using lower_avg_mono p (f := fun _ => c) h

theorem lower_avg_flip (p : HistoryLaw X) (q : HistoryLaw Y) (f : X → Y → ℝ) :
    lowerAvg p (fun x => lowerAvg q (f x)) =
      lowerAvg q (fun y => lowerAvg p (fun x => f x y)) := by
  simp only [lowerAvg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm .. 

theorem lower_avg_pr (p : HistoryLaw X) (q : HistoryLaw Y) (E : X → Y → Prop) :
    lowerAvg p (fun x => lowerPr q (E x)) =
      lowerAvg q (fun y => lowerPr p (fun x => E x y)) := by
  simp only [lowerAvg, lowerPr,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm]

theorem lower_pr_nn (p : HistoryLaw X) (E : X → Prop) : 0 ≤ lowerPr p E :=
  sum_nonneg fun x _ => by split <;> simp [p.nonneg]

theorem lower_pr_mono (p : HistoryLaw X) {E F : X → Prop}
    (h : ∀ x, 0 < p.mass x → E x → F x) : lowerPr p E ≤ lowerPr p F := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with e|e
  · simp [←e]
  by_cases he : E x
  · simp [he,h x e he]
  simp only [he,↓reduceIte]
  split <;> simp [p.nonneg]

theorem lower_pr_union (p : HistoryLaw X) {E : X → Prop} (F : I → X → Prop)
    (h : ∀ x, 0 < p.mass x → E x → ∃ i, F i x) :
    lowerPr p E ≤ ∑ i, lowerPr p (F i) := by
  unfold lowerPr
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_le_sum fun x _ => ?_
  have hh (i) (_ : i ∈ univ) : 0 ≤ if F i x then p.mass x else 0 := by
    split <;> simp [p.nonneg]
  split
  · rename_i he
    rcases (p.nonneg x).eq_or_lt with e|e
    · exact e.symm.trans_le (sum_nonneg hh)
    obtain ⟨i,hi⟩ := h x e he
    simpa only [hi,↓reduceIte] using single_le_sum hh (mem_univ i)
  exact sum_nonneg hh

variable {Ω : I → Type} [∀ i, Fintype (Ω i)]

def lowerPi (p : ∀ i, HistoryLaw (Ω i)) : HistoryLaw (∀ i, Ω i) where
  mass := independentMass (fun i => (p i).mass)
  nonneg := fun _x => prod_nonneg fun i _ => (p i).nonneg _
  total := independentMass_total _ fun i => (p i).total

theorem lower_pi_pos (p : ∀ i, HistoryLaw (Ω i)) (x : ∀ i, Ω i)
    (h : 0 < (lowerPi p).mass x) (i : I) : 0 < (p i).mass (x i) := by
  change 0 < ∏ j, (p j).mass (x j) at h
  rw [←prod_erase_mul _ _ (mem_univ i)] at h
  exact pos_of_mul_pos_right h (prod_nonneg fun _ _ => (p _).nonneg _)

theorem lower_resample (p : ∀ i, HistoryLaw (Ω i)) (i : I) (f : (∀ i, Ω i) → ℝ) :
    lowerAvg (lowerPi p) (fun x => lowerAvg (p i) (fun y => f (Function.update x i y))) =
      lowerAvg (lowerPi p) f := by
  let e : ((∀ i, Ω i) × Ω i) → ((∀ i, Ω i) × Ω i) :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have he : Function.Involutive e := by intro z; simp [e]
  let F (z : (∀ i, Ω i) × Ω i) := (lowerPi p).mass z.1 * ((p i).mass z.2 * f z.1)
  have ht : ∑ z, F z = lowerAvg (lowerPi p) f := by
    rw [Fintype.sum_prod_type]
    simp only [F,←mul_sum,←sum_mul, (p i).total,one_mul,lowerAvg]
  refine Eq.trans ?_ ht
  rw [←Equiv.sum_comp he.toPerm F,Fintype.sum_prod_type]
  simp only [lowerAvg,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change _ = F (Function.update x i y,x i)
  simp only [F,lowerPi,independentMass]
  rw [← prod_erase_mul univ _ (mem_univ i),←prod_erase_mul univ
    (fun j => (p j).mass (Function.update x i y j)) (mem_univ i),Function.update_self]
  have h : ∏ j ∈ univ.erase i, (p j).mass (Function.update x i y j) =
      ∏ j ∈ univ.erase i, (p j).mass (x j) := prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

end
end Rigidity
