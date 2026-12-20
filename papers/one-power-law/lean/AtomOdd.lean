import AtomProduct

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The mean of a test on one complete period appears with a
factor 1/2 if the input must also be odd. -/

def oddSet (F : ℕ → Prop) (n : ℕ) := Odd n ∧ F n
def circle (M : ℕ) (F : ℕ → Prop) :=
  (∑ n ∈ range M, flag (F n))/(M:ℝ)
def repeatsAt (M : ℕ) (F : ℕ → Prop) :=
  ∀ a b : ℕ, a ≡ b [MOD M] → (F a ↔ F b)

variable {F : ℕ → Prop}

lemma double_period (rep : repeatsAt M F) : Early.periodic (oddSet F) (2*M) := by
  intro n
  have p : 2*M+n ≡ n [MOD M] := by rw [add_comm];exact Nat.add_mul_mod_self_right ..
  have q : 2*M+n ≡ n [MOD 2] := by rw [add_comm];exact Nat.add_mul_mod_self_left ..
  unfold oddSet
  rw [rep _ _ p,Nat.odd_iff,Nat.odd_iff,show (2*M+n)%2 = n%2 from q]

theorem odd_period (mo : Odd M) (rep : repeatsAt M F) :
    Branch.freq (2*M) (oddSet F) = circle M F / 2 := by
  have eq : (Ioc 0 (2*M)).filter (oddSet F) = (range (2*M)).filter (oddSet F) := by
    ext n
    by_cases h : F n <;> simp [oddSet,h,Nat.odd_iff]
    omega
  have line (i : ℕ) : flag (oddSet F i)+flag (oddSet F (M+i)) = flag (F i) := by
    have p : M+i ≡ i [MOD M] := Nat.add_mod_left ..
    have e : Odd (M+i) ↔ ¬Odd i := by
      rw [Nat.odd_iff,Nat.odd_iff]
      have := Nat.odd_iff.mp mo
      omega
    rw [oddSet,oddSet,e,rep _ _ p]
    by_cases o : Odd i <;> simp [o]
  have sum : ∑ i ∈ range (2*M), flag (oddSet F i) = ∑ i ∈ range M, flag (F i) := by
    rw [two_mul,sum_range_add,← sum_add_distrib]
    exact sum_congr rfl fun i _ => line i
  rw [Branch.freq,Branch.count,eq,← show size ((range (2*M)).filter (oddSet F)) =
    (((range (2*M)).filter (oddSet F)).card:ℝ) from rfl, ← flag_sum,sum,circle,
    Nat.cast_mul,Nat.cast_ofNat,div_div,mul_comm (M:ℝ)]

lemma ratio_small (M : ℕ) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (M:ℝ)/X ≤ ε := by
  have up := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (M/ε))
  filter_upwards [eventually_gt_atTop 0,up] with X xp large
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ ep).mp large

theorem odd_error (mo : Odd M) (rep : repeatsAt M F) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |Branch.freq X (oddSet F) - circle M F / 2| ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,ratio_small (2*M) ep] with X xp le
  rw [← odd_period mo rep]
  exact (Early.discrepancy (double_period rep) (by have := mo.pos; positivity) xp).trans le

end
end LocalLaw
