import CoverTail

/-! The sharp lower threshold for the proportion of legal exponents
giving squarefree remainders. The bound below uses no assumption on orders. -/
namespace ShiftGap.Envelope
open Finset Real Rankin Filter Orders
noncomputable section
open scoped Classical

lemma dense {X a n : ℕ} {γ β η : ℝ} (bg : a*2^a ≤ level X)
    (ap : 0 < a) (bp : 0 < β) (slack : (1:ℝ)/a + β < γ-η)
    (big : 3 ≤ level X) (lo : 2^(2*level X) < n) (hi : n ≤ X)
    (survive : ∀ s, Good s → (length n:ℝ)*γ ≤ count s n (length n) + (s.card:ℝ))
    (odd : Odd n) (low : ((successes n).card:ℝ) ≤ (length n:ℝ)*η)
    (no : ¬ largeHit (4*level X) (2^level X) n) :
    thick powers allPrimes (4*level X) (2^level X) (2^level X) (β/2) n := by
  let j := level X
  obtain ⟨l,h⟩ := length_range big lo hi
  intro s hs _ cheap
  have ok : Good s := fun q hq => (hs q hq).1
  have le := survive s ok
  have card : (a:ℝ)*s.card < (length n:ℝ) := by
    exact_mod_cast (few bg ok cheap).trans_le l
  have loss : (s.card:ℝ) < (length n:ℝ)*(1/(a:ℝ)) := by
    rw [mul_one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact card
  have gap := mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg (α:=ℝ) (length n))
  let U := untouched powers (4*j) n s
  let f := needed powers allPrimes (2^j) n
  have need : (length n:ℝ)*β < ((U.filter f).card:ℝ) := by
    have cover := unhit_legal allPrimes s h no
    rw [pass_eq odd] at cover
    change (count s n (length n):ℝ) ≤ _ + ((U.filter f).card:ℝ) at cover
    linarith
  have pos : 0 < (U.filter f).card := by
    exact_mod_cast ((mul_nonneg (Nat.cast_nonneg _) bp.le).trans_lt need)
  have cap : (U.card:ℝ) ≤ 2*length n := by
    exact_mod_cast (show U.card ≤ 2*length n by
      have sz : U.card ≤ 4*j := count_le ..
      omega)
  refine ⟨(card_pos.mp pos).mono (filter_subset ..),?_⟩
  change (U.card:ℝ)*(β/2) ≤ ((U.filter f).card:ℝ)
  linarith [mul_le_mul_of_nonneg_right cap bp.le]

theorem below_threshold {η ε : ℝ} (how : η < θ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
      (∀ n ∈ A, ((successes n).card:ℝ) ≤ (length n:ℝ)*η) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨γ,hγ,lt⟩ := exists_between how
  obtain ⟨a,β,ap,bp,_,slack⟩ := choose_slack (by linarith : (1-γ)+η < 1)
  obtain ⟨N,unif⟩ := eventually_atTop.mp (uniform lt)
  have hp : 0 < β/2 := by positivity
  obtain ⟨F,ok⟩ := exists_thin (show 1 < 1+ε by linarith) hp
  have hk : 1 ≤ Rankin.cost F^F.card := one_le_pow₀ (cost_one _)
  refine ⟨2*C (Rankin.cost F^F.card) ε,mul_pos (by norm_num) (positive hk he),?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8^(a*2^a)),
    eventually_ge_atTop (8^3),eventually_ge_atTop (8^N)] with X xp size init bound
  intro A up odd low
  have bg : a*2^a ≤ level X := Nat.le_log_of_pow_le (by decide) size
  have big : 3 ≤ level X := Nat.le_log_of_pow_le (by decide) init
  have nn : N ≤ level X := Nat.le_log_of_pow_le (by decide) bound
  apply large_window (G:=allPrimes) xp hp he ok up
    (fun n hn => by obtain ⟨i,h⟩ := odd n hn;omega)
  intro n hn legal no
  have l := (length_range big legal (up n hn)).1
  exact dense (γ:=γ) bg ap bp (by linarith) big legal (up n hn)
    (fun s hs => unif _ (by omega) s hs n) (odd n hn) (low n hn) no

theorem success_sub {s : Finset ℕ} (hs : Good s) (n L : ℕ) :
    (range L).filter (fun i => powers i < n ∧ Squarefree (n-powers i)) ⊆ left s n L := by
  intro i hi
  obtain ⟨h,lt,sf⟩ := mem_filter.mp hi
  refine left_mem.mpr ⟨mem_range.mp h,?_⟩
  intro q hq hit
  have div := (Nat.modEq_iff_dvd' lt.le).mp hit
  rw [pow_two] at div
  exact Nat.squarefree_iff_prime_squarefree.mp sf q (hs q hq).1 div

theorem success_le {s : Finset ℕ} {n m : ℕ} (hs : Good s)
    (eq : n ≡ m [MOD modulus s]) :
    ((successes n).card:ℝ) ≤ length n * fraction s m + cycle s := by
  apply le_trans _ (interval hs m (length n)).2
  apply Nat.cast_le.mpr
  rw [count,← same_left eq]
  apply card_le_card
  intro i hi
  obtain ⟨lt,sf⟩ := success_iff.mp hi
  exact success_sub hs _ _ (mem_filter.mpr ⟨mem_range.mpr (legal_iff.mpr lt),lt,sf⟩)

theorem above_threshold {η : ℝ} (h : θ < η) :
    ∃ D a : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, n ≡ a [MOD D] →
      Odd n ∧ ((successes n).card:ℝ) ≤ (length n:ℝ)*η := by
  obtain ⟨s,m,hs,low⟩ := choose h
  have cop : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (hs q hq)).pow_right _)
  obtain ⟨a,ha,hm⟩ := Nat.chineseRemainder cop 1 m
  obtain ⟨N,large⟩ := exists_nat_gt ((cycle s:ℝ)/(η-fraction s m))
  have dp := sub_pos.mpr low
  have mp := mod_pos hs
  refine ⟨2*modulus s,a,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2^N)] with n big
  intro eq
  obtain ⟨h2,rest⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr eq
  have ord : Odd n := Nat.odd_iff.mpr (h2.trans ha)
  have ln : N ≤ length n := Nat.le_log_of_pow_le (by decide) (by omega)
  have cost := (div_lt_iff₀ dp).mp (large.trans_le (Nat.cast_le.mpr ln))
  exact ⟨ord,(success_le hs (rest.trans hm)).trans (by linarith)⟩

end
end ShiftGap.Envelope
