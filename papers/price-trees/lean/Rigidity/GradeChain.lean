import Rigidity.GradeProof
import Rigidity.ConvDelay

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable {r : ℕ} {L : SplitRows k} {w : Fin k → ℝ} {μ : DelayCell k → ℝ}
  {h : DelayScores k} {u : ℝ} {p : Prices k}

def liveGroup (μ : DelayCell k → ℝ) (A : SplitSet k) := A.Nonempty ∧ ∃ i, 0 < μ (i,A)

def groupWeight (μ : DelayCell k → ℝ) (A : SplitSet k) := ∑ i, μ (i,A)

def groupScore (μ : DelayCell k → ℝ) (h : DelayScores k) (A : SplitSet k) (v : Slot k) :=
  (∑ i, μ (i,A) * h i A v) / groupWeight μ A

theorem active_somewhere (hμ : delayWeights L w μ) (hh : delayPays μ h u)
    (hu : 0 < u) (v : Slot k) : ∃ A, liveGroup μ A ∧ v ∈ A := by
  by_contra he
  refine (hu.trans (hh v).1).not_ge (sum_nonpos fun s _ => ?_)
  obtain ⟨i,A⟩ := s
  rcases (hμ.1 (i,A)).eq_or_lt with e|e
  · rw [← e,zero_mul]
  have hn : v ∉ A := fun hv => he ⟨A,⟨⟨v,hv⟩,i,e⟩,hv⟩
  simp [delayValue,hn]

theorem live_order (hμ : delayWeights L w μ) {A B : SplitSet k}
    (ha : liveGroup μ A) (hb : liveGroup μ B) (hle : A.card ≤ B.card) : A ⊆ B := by
  obtain ⟨i,hi⟩ := ha.2
  obtain ⟨j,hj⟩ := hb.2
  exact (hμ.2.2.2 _ hi _ hj).elim id fun e => (eq_of_subset_of_card_le e hle).symm.subset

theorem live_chain (hk : 2 ≤ k) (hμ : delayWeights L w μ) (hh : delayPays μ h u)
    (hu : 0 < u) : ∃ (r : ℕ) (A : Fin (r+1) → SplitSet k),
      StrictMono A ∧ (∀ B, liveGroup μ B ↔ B ∈ Set.range A) ∧ A (Fin.last r) = univ := by
  let S := (univ.filter (liveGroup μ)).image Finset.card
  obtain ⟨B,hb,_⟩ := active_somewhere hμ hh hu ⟨0,by omega⟩
  have hne : 0 < S.card := card_pos.mpr ⟨_,mem_image.mpr
    ⟨B,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩⟩
  let r := S.card-1
  have he : S.card = r+1 := by unfold r; omega
  let f := S.orderEmbOfFin he
  have hex (i : Fin (r+1)) : ∃ A, liveGroup μ A ∧ A.card = f i := by
    obtain ⟨A,ha,e⟩ := mem_image.mp (S.orderEmbOfFin_mem he i)
    exact ⟨_,(mem_filter.mp ha).2,e⟩
  choose A ha heq using hex
  have hm : StrictMono A := by
    intro i j hij
    have e : (A i).card < (A j).card := by rw [heq,heq]; exact f.strictMono hij
    exact ⟨live_order hμ (ha i) (ha j) e.le,fun h => e.not_ge (card_le_card h)⟩
  have allA (C) : liveGroup μ C ↔ C ∈ Set.range A := by
    refine ⟨fun hc => ?_,by rintro ⟨i,rfl⟩; exact ha i⟩
    have hc' : C.card ∈ Set.range f := by
      rw [show Set.range f = _ from S.range_orderEmbOfFin he]
      exact mem_image.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
    obtain ⟨i,hi⟩ := hc'
    have e := (heq i).trans hi
    exact ⟨i,eq_of_subset_of_card_le (live_order hμ (ha i) hc e.le) e.ge⟩
  refine ⟨r,A,hm,allA,eq_univ_of_forall fun v => ?_⟩
  obtain ⟨C,hc,hv⟩ := active_somewhere hμ hh hu v
  obtain ⟨i,rfl⟩ := (allA C).mp hc
  exact hm.monotone (Fin.le_last i) hv

variable {A : Fin (r+1) → SplitSet k}

theorem live_weight (hμ : delayWeights L w μ) {B : SplitSet k} (hb : liveGroup μ B) :
    0 < groupWeight μ B := by
  obtain ⟨i,hi⟩ := hb.2
  exact sum_pos' (fun j _ => hμ.1 (j,B)) ⟨i,mem_univ _,hi⟩

theorem group_law (hc : canonicalRows L) (hp : p ∈ conePrices L) (hp' : ∀ j, 0 < p j)
    (hμ : delayWeights L w μ) (hg : ∀ i, h i ∈ retainedMixture L p i)
    {B : SplitSet k} (hb : liveGroup μ B) : ∃ q, gradeLaw L p B (groupScore μ h B) q := by
  obtain ⟨t,ht⟩ := hb.2
  let j (i : Fin k) := if 0 < μ (i,B) then i else t
  have e (i) : 0 < μ (j i,B) := by unfold j; split <;> assumption
  have he (i) := grade_law_exists hc (hμ.2.2.1 _ (e i)) hp hp' (hg (j i))
  choose z hz using he
  let a (i : Fin k) := μ (i,B) / groupWeight μ B
  have hpos := live_weight hμ hb
  have ha : a ∈ probVectors _ := ⟨fun i => div_nonneg (hμ.1 _) hpos.le,by
    unfold a
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hpos.ne'⟩
  have eq : mixLaw a (fun i => h (j i) B) = groupScore μ h B := by
    funext v
    unfold mixLaw groupScore
    simp only [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rcases (hμ.1 (i,B)).eq_or_lt with h0|h0
    · simp [a,← h0]
    simp [a,j,h0,div_eq_mul_inv,mul_right_comm]
  rw [← eq]
  exact ⟨_,grade_mix ha hz⟩

theorem group_sum (hμ : delayWeights L w μ) (hm : StrictMono A)
    (hall : ∀ B, liveGroup μ B ↔ B ∈ Set.range A)
    (h : DelayScores k) (v : Slot k) (I : SplitSet k → Prop) :
    (∑ s, if I s.2 then μ s * delayValue h s v else 0) =
      ∑ i, if v ∈ A i ∧ I (A i) then groupWeight μ (A i) * (groupScore μ h (A i) v - 1)
        else 0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  symm
  refine sum_of_injOn A hm.injective.injOn (fun _ _ => mem_univ _) ?_ ?_
  · intro B _ hB
    have hn : ¬liveGroup μ B := by simpa only [hall,coe_univ,Set.image_univ] using hB
    refine sum_eq_zero fun i _ => ?_
    by_cases hv : v ∈ B
    · have e := le_antisymm (le_of_not_gt fun e => hn ⟨⟨v,hv⟩,i,e⟩) (hμ.1 (i,B))
      simp [e]
    simp [delayValue,hv]
  intro i _
  have hpos := live_weight hμ ((hall _).mpr (Set.mem_range_self i))
  by_cases hv : v ∈ A i <;> by_cases hi : I (A i) <;>
    simp [hv,hi,delayValue,groupScore,mul_sub,sum_sub_distrib,mul_div_cancel₀ _ hpos.ne']
  rfl

theorem groups_pay (hμ : delayWeights L w μ) (hm : StrictMono A)
    (hall : ∀ B, liveGroup μ B ↔ B ∈ Set.range A) (hh : delayPays μ h u)
    (v : Slot k) (D : Fin (r+1) → Prop) (hD : ∀ i j, i ≤ j → D j → D i)
    (hex : ∃ i, v ∈ A i ∧ D i) :
    (if v ∈ A (Fin.last r) ∧ D (Fin.last r) then u else 0) <
      ∑ i, if v ∈ A i ∧ D i then groupWeight μ (A i) * (groupScore μ h (A i) v - 1)
        else 0 := by
  by_cases e : v ∈ A (Fin.last r) ∧ D (Fin.last r)
  · have he (i) := hD i _ (Fin.le_last i) e.2
    have ht := group_sum hμ hm hall h v (fun _ => True)
    rw [ite_eq_left e]
    apply lt_of_lt_of_eq (hh v).1
    simpa [he] using ht
  let I (B : SplitSet k) := ∃ i, D i ∧ B ⊆ A i
  have he (i) : I (A i) ↔ D i := by
    refine ⟨?_,fun hi => ⟨i,hi,Subset.rfl⟩⟩
    rintro ⟨j,hj,hij⟩
    exact hD _ _ (hm.le_iff_le.mp hij) hj
  have hl : ∃ s, 0 < μ s ∧ v ∈ s.2 ∧ I s.2 := by
    obtain ⟨i,hv,hd⟩ := hex
    obtain ⟨j,hj⟩ := ((hall _).mpr (Set.mem_range_self i)).2
    exact ⟨_,hj,hv,(he _).mpr hd⟩
  have ht := (hh v).2 I (by
    rintro B C h ⟨i,hi,hc⟩; exact ⟨i,hi,h.trans hc⟩) hl
  rw [group_sum hμ hm hall] at ht
  simpa only [e,↓reduceIte,he] using ht

theorem grade_from_delay (hk : 2 ≤ k) (hc : canonicalRows L) (hu : 0 < u)
    (hw : ∑ i, w i = 1-u) (hd : delayedSchedule L w u) :
    ∃ (r : ℕ) (G : GradeData k r), G.b = u ∧ StrictMono G.A ∧ (G.A 0).Nonempty ∧
      G.A (Fin.last r) = univ ∧ (∀ i, 0 < G.w i) ∧ (∑ i, G.w i) ≤ 1 - G.b := by
  obtain ⟨p,hp,hp',h,μ,hg,hμ,hh⟩ := hd
  obtain ⟨r,A,hm,hall,he⟩ := live_chain hk hμ hh hu
  have hl (i) := (hall _).mpr (Set.mem_range_self i)
  choose q hq using fun i => group_law hc hp hp' hμ hg (hl i)
  let G : GradeData k r :=
    { L := L, A := A, p := p, g := fun i => groupScore μ h (A i), b := u
      price := fun i j he => by linarith [hp.2 i j he,hp' i]
      grows := hm.monotone
      w := fun i => groupWeight μ (A i)
      hw := fun i => (live_weight hμ (hl i)).le
      q := q, hq := hq
      pays := groups_pay hμ hm hall hh }
  refine ⟨_,G,rfl,hm,(hl _).1,he,fun i => live_weight hμ (hl i),?_⟩
  calc
    _ = ∑ B ∈ univ.image A, groupWeight μ B := (sum_image hm.injective.injOn).symm
    _ ≤ ∑ B, groupWeight μ B := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ =>
      sum_nonneg fun i _ => hμ.1 _
    _ = 1-u := by unfold groupWeight; rw [sum_comm]; simp only [hμ.2.1,hw]

end
end Rigidity
