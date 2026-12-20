import ManyBound
import OrderMass

/-! Quantitative lower bounds on the number of surviving exponents.
Only active primes in small product sets need be controlled, and the
admissible primes can vary with X. -/
namespace ShiftGap.Rankin
open Finset Real Branch Filter
noncomputable section
open scoped Classical

def relevant (L n q : ℕ) := (hits L n q).Nonempty

def localBound (G : Family) (L T n : ℕ) (rho : ℝ) :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q ∧ G q ∧ relevant L n q) → P s < T →
    ∑ q ∈ s, density q ≤ rho

lemma remain {G : Family} {L T n : ℕ} {rho : ℝ} (load : localBound G L T n rho)
    {s : Finset ℕ} (hs : ∀ q ∈ s, Allowed q) (sel : ∀ q ∈ s, G q) (low : P s < T) :
    (L:ℝ)*(1-rho) ≤ (untouched powers L n s).card + (s.card:ℝ) := by
  let V := s.filter (relevant L n)
  let I := untouched powers L n s
  have sub : V ⊆ s := filter_subset ..
  have vs : ∀ q ∈ V, Allowed q ∧ G q ∧ relevant L n q :=
    fun q hq => ⟨hs q (sub hq),sel q (sub hq),(mem_filter.mp hq).2⟩
  have le : P V ≤ P s :=
    prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (hs q hq).1.pos)
  have cap := load V vs (le.trans_lt low)
  have union : range L ⊆ I ∪ V.biUnion (hits L n) := by
    intro i hi
    by_cases miss : ∀ q ∈ s, ¬ obstructs powers n q i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,miss⟩))
    push Not at miss
    obtain ⟨q,hq,hit⟩ := miss
    have mem : i ∈ hits L n q := mem_filter.mpr ⟨hi,hit⟩
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,⟨i,mem⟩⟩,mem⟩))
  have card := (card_le_card union).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at card
  have first : (L:ℝ) ≤ I.card + ∑ q ∈ V, ((hits L n q).card:ℝ) := by exact_mod_cast card
  have second : ∑ q ∈ V, ((hits L n q).card:ℝ) ≤ (L:ℝ)*rho + s.card := by
    apply le_trans (sum_le_sum (fun q hq => hit_bound L n (vs q hq).1))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
      (Nat.cast_le.mpr (card_le_card sub))
  change _ ≤ I.card+(s.card:ℝ)
  linarith

/-- The constants a and β depend only on the desired slack. -/
lemma choose_slack {rho η : ℝ} (h : rho + η < 1) :
    ∃ a : ℕ, ∃ β : ℝ, 0 < a ∧ 0 < β ∧ β < 1 ∧
      (1:ℝ)/a + β < 1-rho-η := by
  let β := (1-rho-η)/3
  have hp : 0 < β := by unfold β;linarith
  obtain ⟨a,ha⟩ := exists_nat_gt (1/β)
  have ap : 0 < (a:ℝ) := (by positivity : 0 < 1/β).trans ha
  have sm : 1/(a:ℝ) < β := by
    rw [div_lt_iff₀ hp] at ha
    rw [div_lt_iff₀ ap,mul_comm]
    exact ha
  refine ⟨a,min β (1/2),by exact_mod_cast ap,lt_min hp (by norm_num),
    lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  exact (add_lt_add_of_lt_of_le sm (min_le_left ..)).trans (by unfold β;linarith)

lemma shortage_of_local {G : Family} {j a n : ℕ} {rho β η : ℝ}
    (bg : a*2^a ≤ j) (ap : 0 < a) (bp : 0 < β) (zero : 0 ≤ η)
    (slack : (1:ℝ)/a + β < 1-rho-η)
    (load : localBound G (2*j) (2^j) n rho)
    (low : ((passes G (2*j) n).card:ℝ) ≤ (2*j:ℕ)*η) :
    shortage G (2*j) (2^j) β n := by
  intro s hs sel cheap
  let U := untouched powers (2*j) n s
  have le := remain load hs sel cheap
  have card : (a:ℝ)*s.card < ((2*j:ℕ):ℝ) := by exact_mod_cast few bg hs cheap
  have loss : (s.card:ℝ) < ((2*j:ℕ):ℝ)*(1/(a:ℝ)) := by
    rw [mul_one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact card
  have gap := mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg (α:=ℝ) (2*j))
  have cc : (U.card:ℝ) ≤ ((2*j:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    unfold U untouched
    exact (card_filter_le ..).trans_eq (card_range _)
  change _ ≤ U.card+(s.card:ℝ) at le
  have need : ((2*j:ℕ):ℝ)*η < U.card * (1-β) := by
    linarith [mul_le_mul_of_nonneg_right cc bp.le]
  have ne : U.Nonempty := by
    by_contra! emp
    rw [emp,card_empty,Nat.cast_zero,zero_mul] at need
    exact not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) zero) need
  exact ⟨ne,low.trans need.le⟩

theorem many_local {rho η ε : ℝ} (zero : 0 ≤ η) (margin : rho+η < 1) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (G : Family) (A : Finset ℕ), (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, 0 < n) →
      (∀ n ∈ A, localBound G (2*level X) (2^level X) n rho) →
      (∀ n ∈ A, ((passes G (2*level X) n).card:ℝ) ≤ (2*level X:ℕ)*η) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨a,β,ap,bp,_,slack⟩ := choose_slack margin
  obtain ⟨D,hd,rule⟩ := many_rate he bp
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8^(a*2^a))] with X xp size
  intro G A up pos load few
  have bg : a*2^a ≤ level X := Nat.le_log_of_pow_le (by decide) size
  exact rule (G:=G) xp up pos (fun n hn =>
    shortage_of_local bg ap bp zero slack (load n hn) (few n hn))

end
end ShiftGap.Rankin
