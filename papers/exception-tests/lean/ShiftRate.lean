import ShiftQuota

/-! Every proportion below the guaranteed margin, at the three-witness exponent. -/
namespace ShiftGap.Rankin.Full
open Finset Branch PairBound Filter Real Three
open scoped Classical
noncomputable section

variable {v : Shifts} {L R n k j l X : ℕ} {δ ε γ η α : ℝ} {G : Family} {A F : Finset ℕ}
  {P₀ : ℕ → Prop}

theorem combined (s : Triple.Deck k j R)
    (he : 0 ≤ ε) (dp : 0 < δ) (ok : thin F (1+ε) δ)
    (size : ∀ n ∈ A, n ≤ R^(709*k))
    (need : ∀ n ∈ A, ¬excess k R n → thick powers G L (R^(137*k)) (R^(286*k)) δ n) :
    (A.card:ℝ) ≤ (R:ℝ)^(423*k+37) + price (R^(709*k)) (R^(137*k)) (R^(286*k)) ε *
      cost F^F.card := by
  have rp := s.pos
  let D := A.filter (fun n => excess k R n)
  let E := A.filter (fun n => ¬excess k R n)
  have d : D.card ≤ R^(423*k+37) := excess_bound s
    (fun n h => size n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have e := many_tree (B:=R^(137*k)) (T:=R^(286*k)) he dp ok
    (by positivity) ∅ E (by simp [valid]) (G:=G) (by simp)
    (by rw [P,prod_empty];exact Nat.mul_pos (by positivity) (by positivity)) (by simp [Pattern])
    (fun n h => (size n (mem_filter.mp h).1)) (v:=powers) (L:=L)
    (fun n h => need n (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [empty] at e
  have id : A.card = D.card + E.card := (card_filter_add_card_filter_not ..).symm
  rw [id,Nat.cast_add]
  exact add_le_add (by exact_mod_cast d) e

theorem bound (kp : 1 ≤ k) (gap : η < γ) (ok : margin G P₀ γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, Three.Valid (210*k) j D (Few G P₀ η) := by
  have gp := sub_pos.mpr gap
  let K := 210*k
  have p : 1 ≤ K := by unfold K;omega
  have ep : 0 < Three.tax K := by unfold Three.tax;positivity
  obtain ⟨F,hf⟩ := exists_thin (by linarith : (1:ℝ) < 1+Three.tax K)
    (by positivity : 0 < (γ-η)/6)
  let H := cost F^F.card
  have hp : 1 ≤ H := one_le_pow₀ (cost_one _)
  refine ⟨3+2*H,by linarith,?_⟩
  filter_upwards [Triple.deck kp,quota p gap ok] with j s need
  intro A size prop
  let R := (2:ℕ)^j
  let D := A.filter fun n => n ≤ R^(286*K)
  let E := A.filter fun n => ¬n ≤ R^(286*K)
  have sub : E ⊆ A := filter_subset ..
  have sm : D.card ≤ R^(286*K)+1 := by
    have g : D ⊆ range (R^(286*K)+1) :=
      fun n h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    simpa using card_le_card g
  have hi (n) (h : n ∈ E) : R^(286*K) < n := lt_of_not_ge (mem_filter.mp h).2
  have u := combined (A:=E) (G:=G) (L:=j*(709*K)) s ep.le (by positivity : 0 < (γ-η)/6) hf
    (fun n h => size n (sub h)) (fun n h => need n (hi n h) (size n (sub h)) (prop n (sub h)))
  rw [Three.price_box p (by positivity)] at u
  have e : A.card = D.card + E.card := (card_filter_add_card_filter_not ..).symm
  rw [e,Nat.cast_add]
  have b : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have g := Nat.cast_le (α:=ℝ) |>.mpr sm
  unfold R at g
  push_cast at g u
  have x := pow_le_pow_right₀ b (by omega : 286*K ≤ 423*K+37)
  have y := pow_le_pow_right₀ b (by omega : 423*K+1 ≤ 423*K+37)
  change _ ≤ _ + _ * H at u
  change _ ≤ _ * _^(423*K+37)
  change _ ≤ ((2:ℝ)^j)^(423*K+37) + 2*((2:ℝ)^j)^(423*K+1)*H at u
  linarith [mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ H),one_le_pow₀ b (n:=423*K+37)]

theorem margin_count (he : 0 < ε) (gap : η < γ) (ok : margin G P₀ γ) :
    globalCount (Few G P₀ η) (423/709+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ he).mp (by linarith : 1/ε < k)
  obtain ⟨D,dp,bd⟩ := bound kp.le gap ok
  apply Three.promote (by omega : 1 ≤ 210*k) dp bd (by positivity)
  push_cast
  linarith

end
end ShiftGap.Rankin.Full
