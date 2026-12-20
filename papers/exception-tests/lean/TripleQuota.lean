import TripleTree

/-! Uniform quota on all positive integers through the upper cutoff.
The part through the stopping height is counted trivially. -/
namespace ShiftGap.Rankin.Three
open Finset Branch PairBound Filter Real
open scoped Classical
noncomputable section

variable {v : Shifts} {L R n k j l X : ℕ} {δ ε γ α : ℝ} {G : Family} {A F : Finset ℕ}
  {P₀ : ℕ → Prop}

def quota (k : ℕ) (γ : ℝ) := γ/(4*709*k)
def Few (G : Family) (P₀ : ℕ → Prop) (k : ℕ) (γ : ℝ) (n : ℕ) :=
  P₀ n ∧ ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*quota k γ

lemma provide (kp : 1 ≤ k) (gp : 0 < γ) (ok : margin G P₀ γ) :
    ∀ᶠ j : ℕ in atTop, ∀ n, (2^j)^(286*k) < n → n ≤ (2^j)^(709*k) →
      Few G P₀ k γ n → demand powers G j ((2^j)^(286*k)) n (γ/2) := by
  filter_upwards [ok,list_cost (by omega : 2 ≤ 24*k) gp] with j reserve cheap
  rintro n lo hi ⟨pn,low⟩ s hs sel tiny
  have sm : 2^j < n := (Nat.le_self_pow (by omega : 286*k ≠ 0) _).trans_lt lo
  have mid : 2^length n ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  rw [← pow_mul] at hi
  have a : j ≤ length n := Nat.le_log_of_pow_le (by decide) (by omega)
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (mid.trans (by omega : n-1 ≤ 2^(j*(709*k))))
  have fresh := reserve n a pn s hs sel (tiny.trans lo)
  have cost := cheap s hs (tiny.trans_le (Nat.pow_le_pow_right
    (by positivity : 0 < (2:ℕ)^j) (by omega)))
  have bound : (length n:ℝ)*quota k γ ≤ (j:ℝ)*(γ/4) := by
    have kpos : 0 < (k:ℝ) := by positivity
    unfold quota
    have top : (length n:ℝ) ≤ j*(709*(k:ℝ)) := by exact_mod_cast b
    apply (mul_le_mul_of_nonneg_right top (by positivity : 0 ≤ γ/(4*709*k))).trans
    exact le_of_eq (by field_simp)
  have m := (Nat.cast_le.mpr (pass_initial G a)).trans (low.trans bound)
  linarith

def Valid (k j : ℕ) (D : ℝ) (P : ℕ → Prop) :=
  ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ (2^j)^(709*k)) →
    (∀ n ∈ A, P n) → (A.card:ℝ) ≤ D*((2:ℝ)^j)^(423*k+37)

theorem bound (kp : 1 ≤ k) (gp : 0 < γ) (ok : margin G P₀ γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, Valid (210*k) j D (Few G P₀ (210*k) γ) := by
  let K := 210*k
  have p : 1 ≤ K := by unfold K;omega
  have ep : 0 < tax K := by unfold tax;positivity
  obtain ⟨F,hf⟩ := exists_thin (by linarith : (1:ℝ) < 1+tax K)
    (by positivity : 0 < γ/2/2)
  let H := cost F^F.card
  have hp : 1 ≤ H := one_le_pow₀ (cost_one _)
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (((298*K:ℕ):ℝ)/(γ/2/2)))
  refine ⟨3+2*H,by linarith,?_⟩
  filter_upwards [Triple.deck kp,provide p gp ok,lim] with j s need large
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
  have cap (i) (h : i < j) : powers i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) (by omega : 1+i ≤ j)
  have u := combined (A:=E) (G:=G) s (l:=4795*k) (by omega) ep.le
    (by positivity : 0 < γ/2) hf cap (powers_inj j)
    ((div_lt_iff₀ (by positivity)).mp large)
    (fun n h => ⟨(Nat.le_self_pow (by omega : 286*K ≠ 0) _).trans_lt (hi n h),
      size n (sub h)⟩)
    (fun n h => need n (hi n h) (size n (sub h)) (prop n (sub h)))
  rw [price_box p (by positivity)] at u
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

end
end ShiftGap.Rankin.Three
