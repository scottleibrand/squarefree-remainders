import Rigidity.PressFork

/-! The full induction, from entropy costs at individual forks all the
way to a chronological schedule. The two remaining inputs concern the
unrestricted cube alone. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {V : RowSpace k} {n : ℕ} {p : Prices k}
  {μ : BitColumn k → ℝ} {C : PressCuts p} (O : PressOpt L n C)

theorem PressOpt.induction (hh : PressSection L n V) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) (hl : pressLocalUpper k)
    (U : Finset (Slot k)) (hu : pressPiece L U) (t : ℝ) (ht : pressFloor p U t) :
    O.bound V μ U t := by
  by_cases hd : pressMissing L V U
  · obtain ⟨i,hi,rfl⟩ := (pressPiece_cases hh.tree hu).resolve_left
      (fun hv => pressVacant_full hv hh.upper hd)
    have ih (d : Bool) : O.bound V μ (pressChild L i d) (p i) :=
      PressOpt.induction hh hp hpos hμ hs hl _ (pressPiece_child L i d) _ (pressChild_floor hp i d)
    rw [bound,ite_eq_left hd]
    intro s h1 h2
    have g := O.reserve hh hp hpos hμ hs hl hi hd ih ht h1 h2
    rcases le_total 0 ((28/1000)*O.X (pressBranch L i) t +
      s*(O.X (pressBranch L i) t - pressZero L (pressBranch L i) μ)) with e|e
    · exact (mul_le_mul_of_nonneg_right (ht.2 i (mem_insert_self ..)) e).trans g
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht.1) e)
    have z := O.reserve hh hp hpos hμ hs hl hi hd ih ht (s := 0) le_rfl (by norm_num)
    rw [zero_mul,add_zero] at z
    exact (mul_nonneg (hpos i).le (mul_nonneg (by norm_num)
      (pressZero_bounds L (pressBranch L i) (O.legal (pressBranch L i) t).1).1)).trans z
  exact O.full hh.tree hu hμ hs hp ht hd
termination_by U.card
decreasing_by
  have e := card_lt_card (pressChild_sub L i d)
  grind

theorem pressReserve_of_cube (ho : pressOptimizers k) (hl : pressLocalUpper k) :
    pressForkReserve k := by
  intro L n _ V hh hd μ hμ hs p hp hpos C
  obtain ⟨O⟩ := ho L hh.tree n p hp hpos C
  have hu : pressPiece L univ := pressPiece_univ L n
  have ht : pressFloor p univ 0 :=
    ⟨le_rfl,fun i _ => by rw [mul_zero]; exact hp.1.1 _⟩
  have hm : μ ∈ splitLaws L n.val :=
    ⟨hμ,fun x hx => by_contra fun e => hx (hh.upper (hs x e))⟩
  have g := O.induction hh hp hpos hm hs hl _ hu _ ht
  have hd' : pressMissing L V univ := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_univ _,hi⟩
  rw [PressOpt.bound,ite_eq_left hd'] at g
  have e := g 0 le_rfl (by norm_num)
  simp only [PressOpt.deficit,PressOpt.P,PressCuts.objective,pressReward,mul_zero,zero_mul,
    add_zero,sub_zero,pressScore_univ] at e
  exact (sub_nonneg.mp e).trans (pressBase_le L C (O.legal univ 0))

theorem pressureUpper_of_cube (hk : 2 ≤ k)
    (ho : pressOptimizers k) (hl : pressLocalUpper k) :
    pressureUpper k :=
  pressureUpper_of_reserve hk (pressReserve_of_cube ho hl)

end
end Rigidity
