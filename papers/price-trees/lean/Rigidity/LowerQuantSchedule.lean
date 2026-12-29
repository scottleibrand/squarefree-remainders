import Rigidity.LowerQuantBounds

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

structure LowerPlan (k r : ℕ) extends GradeData k r where
  canonical : canonicalRows L
  stages : StrictMono A
  complete : A (Fin.last r) = univ
  positive : ∀ i, 0 < w i
  total : b + ∑ i, w i ≤ 1
  boundary : 0 < b
  closes : ∀ i v t, directSplit L v t → t ∈ A i → v ∈ A i
  localBound : ∀ i v, v ∈ A i → localScoreBounds L (A i) v (g i v)

theorem lowerPlan_exists (hk : 2 ≤ k) {b : ℝ} (hb : 0 < b) (hlt : b < beta k) :
    ∃ (r : ℕ) (P : LowerPlan k r), P.b = b := by
  obtain ⟨x,hx,hx'⟩ := exists_between hlt
  obtain ⟨L,w,hc,h⟩ := program_of_lt_beta hk (pressureUpper_proof hk) (hb.trans hx) hx'
  obtain ⟨z,_,hs,_,p,hp,hp',f,μ,hg,hμ,hh⟩ := delay_of_program hk hc h hb hx
  obtain ⟨r,A,hm,hall,he⟩ := live_chain hk hμ hh hb
  have hl (i) := (hall _).mpr (Set.mem_range_self i)
  choose q hq using fun i => group_law hc hp hp' hμ hg (hl i)
  have hsum : (∑ i, groupWeight μ (A i)) ≤ 1-b := calc
    _ = ∑ B ∈ univ.image A, groupWeight μ B := (sum_image hm.injective.injOn).symm
    _ ≤ ∑ B, groupWeight μ B := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ =>
      sum_nonneg fun i _ => hμ.1 _
    _ = 1-b := by unfold groupWeight; rw [sum_comm]; simp only [hμ.2.1,hs]
  let P : LowerPlan k r :=
    { L := L, A := A, p := p, g := fun i => groupScore μ f (A i), b := b
      price := fun i j he => by linarith [hp.2 i j he,hp' i]
      grows := hm.monotone
      w := fun i => groupWeight μ (A i)
      hw := fun i => (live_weight hμ (hl i)).le
      q := q, hq := hq
      pays := groups_pay hμ hm hall hh
      canonical := hc
      stages := hm
      complete := he
      positive := fun i => live_weight hμ (hl i)
      total := by linarith
      boundary := hb
      closes := by
        intro i v t hvt ht
        obtain ⟨j,hj⟩ := (hl i).2
        exact (hμ.2.2.1 _ hj).2 v t hvt ht
      localBound := fun i _ hv => localScoreBounds_of_group hc hp hp' hμ hg (hl i) hv }
  exact ⟨r,P,rfl⟩

section
open LowerPlan

variable (P : LowerPlan k r) (v : Slot k)

def LowerPlan.duration (i : Fin (r+1)) := if v ∈ P.A i then P.w i else 0

def LowerPlan.rem (i : Fin (r+1)) := if splitBottom P.L v (P.A i) then 0 else P.duration v i

def LowerPlan.activation := P.b + ∑ i, P.duration v i

def LowerPlan.firstChild := P.b + ∑ i, P.rem v i

theorem LowerPlan.activation_bounds : P.b ≤ P.activation v ∧ P.activation v ≤ 1 := by
  unfold activation
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => by simp [duration]; split <;> simp [P.hw])
  refine le_trans (add_le_add_right (sum_le_sum (s := univ) (g := P.w) ?_) _) P.total
  intro i _
  simp [duration]; split <;> simp [P.hw]

theorem LowerPlan.credit : P.b < ∑ i, P.duration v i * (P.g i v - 1) := by
  have he : v ∈ P.A (Fin.last r) := by simp [P.complete]
  have := P.pays v (fun _ => True) (by simp) ⟨Fin.last r,he,trivial⟩
  simpa [duration,he,ite_mul] using this

theorem LowerPlan.shrink : 2 * P.firstChild v < P.activation v := by
  have h := sum_le_sum (s := univ) fun i _ =>
    show P.duration v i * (P.g i v - 1) ≤ P.duration v i / 10 - P.rem v i / 5 from by
      by_cases hv : v ∈ P.A i
      · have he := P.localBound i v hv
        by_cases hb : splitBottom P.L v (P.A i)
        · simp [duration,rem,hv,hb]
          nlinarith [(he.1 hb).2, P.hw i]
        simp [duration,rem,hv,hb]
        nlinarith [he.2.1 hb, P.hw i]
      simp [duration,rem,hv]
  simp only [div_eq_mul_inv,sum_sub_distrib,← sum_mul] at h
  unfold firstChild activation
  linarith [P.credit v,P.boundary]

theorem LowerPlan.child (u : Slot k) (h : directSplit P.L v u) :
    P.activation u ≤ P.firstChild v := by
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  by_cases hu : u ∈ P.A i
  · have hn : ¬ splitBottom P.L v (P.A i) := fun hh => hh u hu h
    simp [duration,rem,hu,hn,P.closes i v u h hu]
  unfold rem duration
  split_ifs <;> simp_all only [le_refl,P.hw]

end

end
end Rigidity
