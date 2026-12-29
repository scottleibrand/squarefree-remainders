import Rigidity.SharpTiedStep
import Rigidity.SharpTiedAtom
import Rigidity.SharpTiedFork
import Rigidity.SharpTiedTangent

namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {L : SplitRows k} {V : RowSpace k} {n : ℕ} {p : Prices k}
  {μ : BitColumn k → ℝ} {C : PressCuts p} (O : TiedOpt L n C)


theorem tied_missing_desc {i : Slot k} (hh : PressSection L n V)
    (h : pressMissing L V (pressBranch L i)) : (pressDesc L i).Nonempty := by
  by_contra he
  have hz : pressDesc L i = ∅ := not_nonempty_iff_eq_empty.mp he
  have hb : pressChild L i false = ∅ ∧ pressChild L i true = ∅ := by
    simpa [pressDesc] using hz
  obtain ⟨j,hj,hj'⟩ := h
  have hi : j = i := by simpa [pressBranch,hz] using hj
  subst j
  have hv (d : Bool) : pressVacant n (pressChild L i d) := by
    cases d <;> simp [pressVacant,hb.1,hb.2]
  exact hj' (by simp [pressCommon,pressVacant_mask (hv _) hh.upper])

theorem TiedOpt.induction (hh : PressSection L n V) (hp : p ∈ tiedCone L) (hed : tiedEdge L p)
    (hpos : ∀ i, 0 < p i) (hμ : μ ∈ splitLaws L n)
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) (hl : pressLocalUpper k)
    (U : Finset (Slot k)) (hu : pressPiece L U) (t : ℝ) (ht : tiedFloor p U t)
    (hgap : ∀ j ∈ U, (pressDesc L j).Nonempty → 2*t ≤ p j) :
    O.bound V μ U t := by
  by_cases hd : pressMissing L V U
  · obtain ⟨i,hi,rfl⟩ := (pressPiece_cases hh.tree hu).resolve_left
      (fun hv => pressVacant_full hv hh.upper hd)
    have ih (d : Bool) : O.bound V μ (pressChild L i d) (p i) :=
      TiedOpt.induction hh hp hed hpos hμ hs hl _ (pressPiece_child L i d) _ (tiedChild_floor hp i d)
        (fun j hj => hed i j ((pressChild_mem L i j d).mp hj).1)
    have h₂ := hgap i (mem_insert_self ..) (tied_missing_desc hh hd)
    rw [bound,ite_eq_left hd]
    intro s h1 h2
    have g := O.reserve hh hp hpos hμ hs hl hi hd ih ht h₂ h1 h2
    rcases le_total 0 ((28/1000)*O.X (pressBranch L i) t +
      s*(O.X (pressBranch L i) t - pressZero L (pressBranch L i) μ)) with e|e
    · exact (mul_le_mul_of_nonneg_right h₂ e).trans g
    apply le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht.1) e)
    have z := O.reserve hh hp hpos hμ hs hl hi hd ih ht h₂ (s := 0) le_rfl (by norm_num)
    rw [zero_mul,add_zero] at z
    exact (mul_nonneg (hpos i).le (mul_nonneg (by norm_num)
      (pressZero_bounds L (pressBranch L i) (O.legal (pressBranch L i) t).1).1)).trans z
  exact O.full hh.tree hu hμ hs hp ht hd
termination_by U.card
decreasing_by
  have e := card_lt_card (pressChild_sub L i d)
  grind

def tiedForkReserve (k : ℕ) : Prop :=
  ∀ (L : SplitRows k) (n : Fin k), 3 ≤ n.val →
    ∀ V, PressSection L n.val V → pressDependent L V →
    ∀ μ ∈ probVectors (BitColumn k), (∀ x, μ x ≠ 0 → liftBits x ∈ V) →
    ∀ p ∈ tiedCone L, tiedEdge L p → (∀ i, 0 < p i) → ∀ C : PressCuts p,
      (∑ i, C.actual L V μ i) ≤ splitPressure L n.val p

variable (P : PressLayout F) (hk : 2 ≤ k)

theorem tiedPoint_positive (h : tiedForkReserve k) (q : Fin (r+1))
    (p : Prices k) (hp : p ∈ tiedCone P.L) (hed : tiedEdge P.L p) (hpos : ∀ i, 0 < p i) (C : PressCuts p) :
    C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p := by
  rcases lt_or_ge (pressAt P hk q).val 3 with lt|ge
  · exact pressPoint_two P hk q C (by omega)
  by_cases hd : pressDependent P.L (F.V q)
  · have hs (x) (hx : F.law q x ≠ 0) : liftBits x ∈ F.V q :=
      by_contra fun hn => hx (F.supported q x hn)
    rw [tiedBill_balance _ _ C (pressAt P hk q) P hp (F.total q) hs]
    exact h P.L _ ge _ (pressSection P hk q) hd _ ⟨F.nonneg q,F.total q⟩ hs p hp hed hpos C
  exact pressPoint_independent P hk q C fun i => by_contra fun hn => hd ⟨i,hn⟩

theorem tiedReserve_of_cube (ho : tiedOptimizers k) (hl : pressLocalUpper k) :
    tiedForkReserve k := by
  intro L n _ V hh hd μ hμ hs p hp hed hpos C
  obtain ⟨O⟩ := ho L hh.tree n p hp hpos C
  have hu : pressPiece L univ := pressPiece_univ L n
  have ht : tiedFloor p univ 0 :=
    ⟨le_rfl,fun i _ => hpos i⟩
  have hm : μ ∈ splitLaws L n.val :=
    ⟨hμ,fun x hx => by_contra fun e => hx (hh.upper (hs x e))⟩
  have g := O.induction hh hp hed hpos hm hs hl _ hu _ ht
    (fun j _ _ => by simpa using (hpos j).le)
  have hd' : pressMissing L V univ := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,mem_univ _,hi⟩
  rw [TiedOpt.bound,ite_eq_left hd'] at g
  have e := g 0 le_rfl (by norm_num)
  simp only [TiedOpt.deficit,TiedOpt.P,PressCuts.objective,pressReward,mul_zero,zero_mul,
    add_zero,sub_zero,pressScore_univ] at e
  exact (sub_nonneg.mp e).trans (pressBase_le L C (O.legal univ 0))


theorem tiedOptimizers_proof (k : ℕ) : tiedOptimizers k := by
  intro L hc n p hp hpos C
  have hn : n.val ≤ k-1 := by omega
  obtain ⟨a,legal,best⟩ := tiedBest_exists C L n.val
  obtain ⟨ref,gap⟩ := tiedOpt_tangent C hpos a legal best
  have atom := tiedOpt_atom (C := C) hc hn hp hpos a legal best
  obtain ⟨lower,zero⟩ := tiedOpt_fork (C := C) hc hn hp hpos
    (pressLocalUpper_proved k) a legal best
  exact ⟨⟨a,legal,best,ref,gap,atom,lower,zero⟩⟩

end
end Rigidity
