import Rigidity.LowerQuantPosterior
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

variable {E : X → X → Prop}

def lowerRefine (E : X → X → Prop) (c : X → Fin 3) :=
  joint (fun a b => c a = c b) E

omit [Fintype X] in
theorem lowerRefine_equiv (he : Equivalence E) (c : X → Fin 3) :
    Equivalence (lowerRefine E c) := jointEquiv _ _
      ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ he

def lowerInfo (p : HistoryLaw X) (E : X → X → Prop) (c : X → Fin 3) (x : X) :=
  log (blockMass p.mass E x) - log (blockMass p.mass (lowerRefine E c) x)

theorem lower_info_mean (p : HistoryLaw X) (E : X → X → Prop) (c : X → Fin 3) :
    lowerAvg p (lowerInfo p E c) = partitionEntropy p.mass (lowerRefine E c) -
      partitionEntropy p.mass E := by
  simp only [lowerAvg,lowerInfo,mul_sub,sum_sub_distrib,partitionEntropy]
  ring

theorem lower_info_nn (p : HistoryLaw X) (he : Equivalence E) (c : X → Fin 3)
    {x : X} (hx : 0 < p.mass x) : 0 ≤ lowerInfo p E c x := by
  apply sub_nonneg.mpr
  refine log_le_log (lower_block_pos p (lowerRefine_equiv he c) hx) ?_
  exact lower_pr_mono p (E := lowerRefine E c x) (F := E x) (fun _ _ h => h.2)

theorem lower_post_exp (p : HistoryLaw X) (he : Equivalence E) (c : X → Fin 3)
    {x z : X} (hx : 0 < p.mass x) (hz : 0 < (lowerPost p E x).mass z) :
    (∑ y with c y = c z, (lowerPost p E x).mass y) = exp (-lowerInfo p E c z) := by
  obtain ⟨he',hp⟩ := lower_post_source p he hx hz
  have ha := lower_block_pos p he hp
  have hb := lower_block_pos p (lowerRefine_equiv he c) hp
  rw [lowerInfo,neg_sub,exp_sub,exp_log hb,exp_log ha]
  conv_rhs => rw [←blockMassEq p.mass E he he']
  unfold blockMass
  rw [div_eq_mul_inv,sum_mul,sum_filter]
  apply sum_congr rfl
  intro y _
  have heq : E z y ↔ E x y := ⟨he.trans he',he.trans (he.symm he')⟩
  rw [lower_post_entry p he hx]
  by_cases e : c y = c z <;> simp [lowerRefine,joint,heq,eq_comm (a := c z),e,ite_mul,div_eq_mul_inv,
    blockMass]

theorem lower_information_sq {x : ℝ} (hx : 0 ≤ x) : exp (-x)*x^2 ≤ 4 := by
  have he : x/2 ≤ exp (x/2) := by linarith [add_one_le_exp (x/2)]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (exp _),←exp_add,add_halves] at hh
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  nlinarith

/-- The three outcomes have bounded information second moment,
uniformly over the prior histories and the probabilities of the symbols. -/
theorem lower_info_second (p : HistoryLaw X) (he : Equivalence E) (c : X → Fin 3) :
    lowerAvg p (fun x => (lowerInfo p E c x)^2) ≤ 12 := by
  rw [← lower_balance_tower p (lowerPost p E) (lower_post_balance p he)]
  refine lower_avg_le _ fun x hx => ?_
  unfold lowerAvg
  rw [← sum_fiberwise _ c]
  refine le_trans (sum_le_sum (g := fun _ => (4:ℝ)) ?_) (by norm_num)
  intro u _
  by_cases hu : ∃ z, c z = u ∧ 0 < (lowerPost p E x).mass z
  · obtain ⟨z,rfl,hz⟩ := hu
    calc
      _ = (∑ y with c y = c z, (lowerPost p E x).mass y) * (lowerInfo p E c z)^2 := by
        rw [sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rcases ((lowerPost p E x).nonneg y).eq_or_lt with h|h
        · simp [←h]
        have he' := he.trans (he.symm (lower_post_source p he hx h).1)
          (lower_post_source p he hx hz).1
        have hf : lowerRefine E c y z := ⟨(mem_filter.mp hy).2,he'⟩
        simp only [lowerInfo,blockMassEq p.mass E he he',
          blockMassEq p.mass _ (lowerRefine_equiv he c) hf]
      _ ≤ _ := by
        rw [lower_post_exp p he c hx hz]
        exact lower_information_sq (lower_info_nn p he c (lower_post_source p he hx hz).2)
  rw [sum_eq_zero]
  · norm_num
  intro y hy
  have hz := ((lowerPost p E x).nonneg y).eq_or_lt.resolve_right fun h =>
    hu ⟨y,(mem_filter.mp hy).2,h⟩
  simp [← hz]

end
end Rigidity
