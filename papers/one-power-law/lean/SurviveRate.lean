import SurviveUniform
import PairErdos
import PeriodicSample

/-! Under the short-period sparsity assumption, the failures away from a
single periodic set satisfy a power saving. No assumption excludes covers. -/
namespace ShiftGap.Envelope
open Finset Real Orders Rankin Filter PairBound
open scoped Classical
noncomputable section

variable {ε : ℝ}

theorem residual_many (hyp : sparse) (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ globalCount (fun n => ¬Obstruction n ∧ fewPowers η n) (3/5+ε) := by
  obtain ⟨s,hs,γ,gp,gap⟩ := separate hyp
  have ok : margin allPrimes (fun n => ¬Obstruction n) (γ/2) := by
    filter_upwards [gap.uniform hs gp] with j bd
    exact fun n _ no t ht _ _ => bd n no t ht
  obtain ⟨d,dp,c⟩ := margin_count ep (by positivity : 0 < γ/2) ok
  refine ⟨d,dp,c.mono ?_⟩
  rintro n ⟨no,odd,h⟩
  exact ⟨no,by rw [pass_eq odd];exact h⟩

theorem residual_rate (hyp : sparse) (ep : 0 < ε) :
    globalCount Residual (3/5+ε) := by
  obtain ⟨η,h,c⟩ := residual_many hyp ep
  exact c.mono (fun _ bad => ⟨bad.2.2,failure_few h bad.1 bad.2.1⟩)

def core (n : ℕ) : Prop := Odd n ∧ Obstruction n
lemma core_period (hyp : sparse) : ∃ M : ℕ, 0 < M ∧ Early.periodic core M := by
  obtain ⟨D,dp,R,_,exactly⟩ := periodic_obstruction hyp
  refine ⟨2*D,by positivity,fun n => ?_⟩
  simp only [core,exactly,Nat.odd_iff]
  rw [Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_right]

lemma between {F : ℕ → Prop} (lo : ∀ n, Odd n → UniversalFailure n → F n)
    (hi : ∀ n, F n → Odd n ∧ Fails n) (X : ℕ) :
    Branch.count X core ≤ Branch.count X F ∧
    Branch.count X F ≤ Branch.count X core + Branch.count X Residual := by
  constructor
  · apply card_le_card
    intro n hn
    obtain ⟨a,b⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨a,lo n b.1 (obs_failure b.2)⟩
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨a,b⟩ := mem_filter.mp hn
  obtain ⟨odd,bad⟩ := hi _ b
  by_cases ob : Obstruction n
  · exact mem_union_left _ (mem_filter.mpr ⟨a,odd,ob⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨a,odd,bad,ob⟩)

/-- Both conventions on the exponent zero give the same rational main term. -/
theorem asymptotic (hyp : sparse) :
    ∃ A M : ℕ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ F : ℕ → Prop, (∀ n, Odd n → UniversalFailure n → F n) →
      (∀ n, F n → Odd n ∧ Fails n) → ∀ X : ℕ, 0 < X →
      |(Branch.count X F:ℝ) - (A:ℝ)/M*X| ≤ C*(X:ℝ)^(3/5+ε) := by
  obtain ⟨M,mp,per⟩ := core_period hyp
  refine ⟨Branch.count M core,M,mp,fun ε ep => ?_⟩
  obtain ⟨C,cp,bd⟩ := residual_rate hyp ep
  refine ⟨C+M,by positivity,fun F lo hi X xp => ?_⟩
  obtain ⟨a,b⟩ := between lo hi X
  have al : (Branch.count X core:ℝ) ≤ Branch.count X F := by exact_mod_cast a
  have bh : (Branch.count X F:ℝ) ≤ (Branch.count X core:ℝ) + Branch.count X Residual :=
    by exact_mod_cast b
  have ex : (Branch.count X Residual:ℝ) ≤ C*(X:ℝ)^(3/5+ε) :=
    bd X xp _ (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
  have diff := Early.discrepancy per mp xp
  have p : 0 < (X:ℝ) := by positivity
  rw [le_div_iff₀ p,← abs_of_pos p,← abs_mul,sub_mul,Branch.freq,div_mul_cancel₀ _ p.ne',
    Branch.freq,abs_le] at diff
  have big : (1:ℝ) ≤ (X:ℝ)^(3/5+ε) :=
    one_le_rpow (by exact_mod_cast xp) (by positivity)
  have add := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) M) big
  have nn : 0 ≤ C*(X:ℝ)^(3/5+ε) := by positivity
  rw [abs_le,add_mul]
  constructor <;> linarith

end
end ShiftGap.Envelope
