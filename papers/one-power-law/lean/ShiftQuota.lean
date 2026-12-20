import ShiftLoss

/-! One tree suffices for every block, with the same list of
candidate exponents at all inputs. Only legal positions are charged. -/
namespace ShiftGap.Rankin.Full
open Finset Branch PairBound Triple Filter Real
open scoped Classical
noncomputable section

variable {R n k j L : ℕ} {A F : Finset ℕ} {γ η ε : ℝ} {G : Family} {P₀ : ℕ → Prop}

lemma cover (G : Family) (k R : ℕ) (s : Finset ℕ) (up : length n ≤ L) :
    (untouched powers (length n) n s).card ≤ (passes G (length n) n).card +
      ((untouched powers L n s).filter (needed powers G (R^(137*k)) n)).card +
      (lost k R n).card := by
  let I := untouched powers (length n) n s
  let D := (untouched powers L n s).filter (needed powers G (R^(137*k)) n)
  have sub : I ⊆ passes G (length n) n ∪ D ∪ lost k R n := by
    intro i h
    obtain ⟨rng,ok⟩ := mem_filter.mp h
    by_cases e : ∀ q, Allowed q → G q → ¬obstructs powers n q i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨rng,legal (mem_range.mp rng),e⟩))
    push Not at e
    obtain ⟨q,hq,gq,hit⟩ := e
    rcases le_or_gt q (R^(137*k)) with low|high
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp rng).trans_le up),ok⟩,q,low,hq,gq,hit⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨rng,q,hq.1,high,hit⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

def Few (G : Family) (P₀ : ℕ → Prop) (η : ℝ) (n : ℕ) :=
  P₀ n ∧ ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*η

lemma quota (kp : 1 ≤ k) (gap : η < γ) (ok : margin G P₀ γ) :
    ∀ᶠ j : ℕ in atTop, ∀ n, (2^j)^(286*k) < n → n ≤ (2^j)^(709*k) →
      Few G P₀ η n → ¬excess k (2^j) n →
      thick powers G (j*(709*k)) ((2^j)^(137*k)) ((2^j)^(286*k)) ((γ-η)/6) n := by
  obtain ⟨B,b⟩ := eventually_atTop.mp ok
  have gp := sub_pos.mpr gap
  let K := (298*k)*(709*k)
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((K:ℝ)/((γ-η)/4)))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop B,lim,
    list_cost (by omega : 2 ≤ 24*k) gp] with j jp jb enough small
  rintro n lo hi ⟨prop,low⟩ no s hs sel tiny
  have cheap := small s (fun q hq => (hs q hq).1) (tiny.trans_le
    (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^j) (by omega)))
  have z : (K:ℝ) < (j:ℝ)*((γ-η)/4) := (div_lt_iff₀ (by positivity)).mp enough
  have xp : 0 < (2^j:ℕ)^(286*k) := by positivity
  have mid : 2^length n ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  have lo' := lo
  rw [← pow_mul] at lo' hi
  have min : j*(286*k) ≤ length n := Nat.le_log_of_pow_le (by decide) (by omega)
  have base : j ≤ length n := (Nat.le_mul_of_pos_right _ (by omega : 0 < 286*k)).trans min
  have L := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (mid.trans (by omega : n-1 ≤ 2^(j*(709*k))))
  have max : j*(709*k) ≤ 3*length n := by
    apply le_trans _ (Nat.mul_le_mul_left 3 min)
    nlinarith
  have h := b (length n) (jb.trans base) n le_rfl prop s (fun q hq => (hs q hq).1) sel (tiny.trans lo)
  let I := untouched powers (j*(709*k)) n s
  let D := I.filter (needed powers G ((2^j)^(137*k)) n)
  have a : ((untouched powers (length n) n s).card:ℝ) ≤
      (passes G (length n) n).card + (D.card:ℝ) + K :=
    by exact_mod_cast (cover G k (2^j) s L).trans (Nat.add_le_add_left (lost_bound jp L no) _)
  have x := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr base) gp.le
  have d : (length n:ℝ)*((γ-η)/2) < D.card := by linarith
  have pos : 0 < D.card := by
    exact_mod_cast (mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ (γ-η)/2 by positivity)).trans_lt d
  have u : (I.card:ℝ) ≤ 3*length n := by
    exact_mod_cast ((card_le_card (filter_subset ..)).trans_eq (card_range _)).trans max
  refine ⟨(card_pos.mp pos).mono (filter_subset ..),?_⟩
  change (I.card:ℝ)*((γ-η)/6) ≤ (D.card:ℝ)
  linarith [mul_le_mul_of_nonneg_right u gp.le]

end
end ShiftGap.Rankin.Full
