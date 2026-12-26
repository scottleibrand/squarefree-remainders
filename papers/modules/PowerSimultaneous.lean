import PowerChance

/-! Simultaneous approximation even past the distinct-draw transition.
The model has the input's height as well as its arithmetic residue. -/
namespace PowerCounts
open Representation AllMultipleQuestion Spread Finset Real
open scoped Classical
noncomputable section
variable {A B F : ℕ → Prop} {N K J k n : ℕ} {η : ℝ}

lemma combine (ha : negligible A) (hb : negligible B)
    (sub : ∀ n ≥ N, F n → A n ∨ B n) : negligible F := by
  intro ε ep
  obtain ⟨a,ap,ac⟩ := ha ε ep
  obtain ⟨b,bp,bc⟩ := hb ε ep
  refine ⟨N+a+b,by positivity,fun X xp => ?_⟩
  have s : domain X F ⊆ range N ∪ domain X A ∪ domain X B := by
    intro m h
    obtain ⟨mx,bad⟩ := mem_filter.mp h
    by_cases sm : m < N
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr sm))
    rcases sub m (by omega) bad with u|u
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mx,u⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mx,u⟩)
  have c := (card_le_card s).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_range] at c
  refine (Nat.cast_le (α:=ℝ) |>.mpr c).trans ?_
  have p : 1 ≤ (X:ℝ)^((423:ℝ)/709+ε) :=
    Real.one_le_rpow (by exact_mod_cast xp) (by positivity)
  push_cast
  unfold domain
  linarith only [ac X xp,bc X xp,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) N)]

lemma finite_family {P : ℕ → ℕ → Prop} (h : ∀ k ≥ K, negligible (P k)) (J : ℕ) :
    negligible (fun n => ∃ k ≥ K, k < J ∧ P k n) := by
  induction J with
  | zero =>
    intro ε _
    refine ⟨1,by norm_num,fun X hz => ?_⟩
    simp only [Nat.not_lt_zero,false_and,exists_false,and_false,filter_false,card_empty,
      Nat.cast_zero]
    positivity
  | succ J ih =>
    by_cases lt : J < K
    · exact negligible_mono ih (by rintro n ⟨k,hk,lt',_⟩;omega)
    refine combine (N:=0) ih (h J (by omega)) ?_
    rintro n _ ⟨k,hk,le,p⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with l|rfl
    · exact Or.inl ⟨_,hk,l,p⟩
    exact Or.inr p

def chance (k n : ℕ) := distinctChance (Nat.log 2 n) (dimension k n)
def prediction (k n : ℕ) := profile k n * chance k n

lemma profile_unit (k n : ℕ) : 0 ≤ profile k n ∧ profile k n ≤ 1 := by
  unfold profile liftProfile
  have h := common_cycle 1
  constructor
  · unfold limitModel
    apply le_csInf
    · exact ⟨_,1,_,h,rfl⟩
    rintro _ ⟨B,T,per,rfl⟩
    exact (model_range per.1 _ _ _).1
  exact (limit_upper h ..).trans (model_range h.1 ..).2

lemma discrepancy (k n : ℕ) :
    |frequency k n - prediction k n| = |density k n - profile k n| * chance k n := by
  rw [prediction,exact_scale]
  change |density k n * chance k n - profile k n * chance k n| = _
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ chance k n from (chance_unit ..).1)]

def fullLaw : Prop := ∃ K : ℕ, 1 < K ∧ ∀ η : ℝ, 0 < η →
    negligible (fun n => ∃ k ≥ K, η < |frequency k n - prediction k n|)

theorem uniform_counts : fullLaw := by
  obtain ⟨K,kp,_,fixed⟩ := distribution
  refine ⟨K,kp,fun η ep => ?_⟩
  have half : 0 < η/2 := by positivity
  obtain ⟨A,_,ρ,rp,good⟩ := growing (η/2) half
  obtain ⟨B,_,near⟩ := many (η/2) half
  obtain ⟨M,mp⟩ := exists_nat_gt (8/(η*ρ))
  let J := A+B+M+4
  obtain ⟨L,lp⟩ := exists_nat_gt ((J:ℝ)^2 / (η/2))
  have small := finite_family (K:=K)
    (P:=fun k n => η/2 < |frequency k n - profile k n|)
    (fun k hk => fixed k hk _ half) J
  refine combine (N:=2^(L+1)) small good ?_
  rintro n big ⟨k,hk,err⟩
  have hL := Nat.le_log_of_pow_le (by decide) big
  have hp : 0 < Nat.log 2 n := by omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) big
  have dk : k-1 ≤ dimension k n ∧ dimension k n ≤ k := by
    unfold dimension;split <;> omega
  have cu : 0 ≤ chance k n ∧ chance k n ≤ 1 := chance_unit ..
  obtain ⟨pl,pu⟩ := profile_unit k n
  rcases lt_or_ge k J with early|late
  · left
    refine ⟨k,hk,early,?_⟩
    have cap : (dimension k n:ℝ)^2 ≤ η/2*Nat.log 2 n := by
      have x : (J:ℝ)^2 ≤ η/2*Nat.log 2 n := by
        rw [mul_comm,← div_le_iff₀ half]
        exact lp.le.trans (by exact_mod_cast (show L ≤ Nat.log 2 n by omega))
      exact le_trans (by gcongr;omega) x
    have gap : 1-chance k n ≤ η/2 := chance_near hp cap
    have delta : |profile k n - prediction k n| ≤ η/2 := by
      rw [prediction]
      have eq : profile k n - profile k n*chance k n = profile k n*(1-chance k n) := by ring
      rw [eq,abs_of_nonneg (mul_nonneg pl (sub_nonneg.mpr cu.2))]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr cu.2) pu).trans gap
    linarith only [err,delta,abs_sub_le (frequency k n) (profile k n) (prediction k n)]
  rw [discrepancy] at err
  unfold J at late
  rcases le_or_gt (k:ℝ) (ρ*Nat.log 2 n) with sz|out
  · right
    refine ⟨k,by omega,sz,?_⟩
    have large := err.trans_le (mul_le_of_le_one_right (abs_nonneg _) cu.2)
    have g := (near k (by omega)).1 n np
    linarith only [large,g,abs_sub_le (density k n) (8/π^2) (profile k n),
      abs_sub_comm (profile k n) (8/π^2)]
  have cost : 8 ≤ η*ρ*k := by
    rw [mul_comm _ (k:ℝ),← div_le_iff₀ (by positivity : 0 < η*ρ)]
    exact mp.le.trans (by exact_mod_cast (show M ≤ k by omega))
  have s : chance k n ≤ η := large_count hp dk.1 (by omega) out ep cost
  obtain ⟨dl,du⟩ := bounded (show 0 < k by omega) np
  have e : |density k n - profile k n| ≤ 1 := by rw [abs_le];constructor <;> linarith
  exact (err.not_ge ((mul_le_of_le_one_left cu.1 e).trans s)).elim

#print axioms uniform_counts
end
end PowerCounts
