import PriceGrowth
import EarlyModulus
import SurviveOrdinary

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Branch Early
open scoped Classical Topology
noncomputable section
variable {s t v : Finset ℕ} {n L q y : ℕ} {δ : ℝ}

def bill (s : Finset ℕ) := ∑ q ∈ s, log q
def value (L : ℕ) := log (least L)
def quote (L n : ℕ) (s : Finset ℕ) := bill s + Envelope.count s n L * log L
def height (L : ℕ) := 64 + ⌈(log L)^2⌉₊
def keep (L q : ℕ) := q ≤ 4*(height L)^2 ∨
  Orders.W q ∧ log q * period q ≤ L * (log L)^2

lemma bill_pos (s : Finset ℕ) : 0 ≤ bill s :=
  sum_nonneg fun _ _ => log_natCast_nonneg _

lemma bills (hs : Envelope.Good s) : log (P s) = bill s := by
  unfold P bill
  rw [Nat.cast_prod,log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).1.ne_zero

lemma add_bill (u : t ⊆ s) : bill s = bill t + bill (s \ t) := by
  unfold bill
  rw [add_comm,sum_sdiff u]

lemma scale (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ s : Finset ℕ, Envelope.Good s →
      (s.card:ℝ)*log L ≤ (1+δ)*bill s + δ*L := by
  have dp' : 0 < 1 - 1/(1+δ) := by
    rw [sub_pos,div_lt_one (by positivity)]
    linarith
  have lim := (tendsto_rpow_neg_atTop dp').comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ)<δ/(1+δ) by positivity)),
    eventually_gt_atTop 0] with L h lp
  intro s hs
  let a := (1:ℝ)/(1+δ)
  let x := (L:ℝ)^a
  have xp : 0 < x := by unfold x;positivity
  have sm : x*(1+δ) ≤ δ*L := by
    change (L:ℝ)^(-(1-a)) < δ/(1+δ) at h
    rw [neg_sub,rpow_sub_one (by positivity)] at h
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h.le
  have fp := Nat.factorial_pos s.card
  have w := log_le_log (by positivity) (pow_div_factorial_le_exp x xp.le s.card)
  rw [log_div (by positivity) (by positivity),log_exp,log_pow] at w
  have f := log_le_log (by positivity : (0:ℝ) < s.card.factorial)
    (Nat.cast_le.mpr (factorial_bound hs) : (s.card.factorial:ℝ) ≤ P s)
  rw [bills hs] at f
  have eq : log x * (1+δ) = log L := by
    unfold x a
    rw [log_rpow (by positivity)]
    field_simp
  linarith only [sm,mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ 1+δ),
    mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 1+δ),
    congrArg (fun z : ℝ => s.card*z) eq]

lemma missed (cov : ∀ i < L, Blocks s n (1+i)) (hs : Envelope.Good s) (t : Finset ℕ) :
    (Envelope.count t n L:ℝ) ≤ L*(∑ p ∈ s \ t, Rankin.density p) + (s \ t).card := by
  have sub : Envelope.left t n L ⊆ (s \ t).biUnion (Rankin.hits L n) := by
    intro i hi
    obtain ⟨lt,g⟩ := Envelope.left_mem.mp hi
    obtain ⟨p,hp,hit⟩ := cov i lt
    exact mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun ht => g p ht hit⟩,
      mem_filter.mpr ⟨mem_range.mpr lt,hit⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  unfold Envelope.count
  calc
    _ ≤ ∑ p ∈ s \ t, ((Rankin.hits L n p).card:ℝ) := by exact_mod_cast le
    _ ≤ ∑ p ∈ s \ t, ((L:ℝ)*Rankin.density p+1) :=
      sum_le_sum (fun p hp => Rankin.hit_bound _ _ (hs p (mem_sdiff.mp hp).1))
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

end
end ShiftGap.Price.Shortlist
