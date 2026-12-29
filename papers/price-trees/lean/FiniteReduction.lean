import Selected

/-! A general finite-alphabet obstruction. This layer is conditional
on the availability of local comparison trials. The clock resolution
must be chosen *before* the number of copies. -/

namespace Ties
open Finset Filter
noncomputable section

def PersistentMass (μ : Word → ℝ) :=
  ∃ c > 0, ∀ n, c ≤ ∑ w ∈ level n, μ w

/-- The trial assumptions are quantitative, uniform over all finite
horizons. In particular they do not posit any limit or nonexistence
of equal prices. -/
def TrialInput (p μ : Word → ℝ) :=
  ∀ D : ℕ, ∃ B J K : ℕ, ∀ m n : ℕ, 0 < m → ∃ L : ℕ, ∃ c > 0,
    ∀ W : Finset Word, Spaced W L →
    (∀ w ∈ W, Nonempty (Copies p w n B D m)) →
    ∃ V : Finset Word, W ⊆ V ∧ ∃ (P : Trials V m)
      (obs : ∀ v : ↥V, v.val ∈ W → Observation P v J K),
        ∀ (v : ↥V) (e : v.val ∈ W),
          c * μ v.val ≤ (obs v e).start * (obs v e).charge

theorem infinite_rates {p μ : Word → ℝ}
    (mass : PersistentMass μ) (input : TrialInput p μ) : ¬ finiteRates p := by
  intro hp
  obtain ⟨d,h⟩ := copies hp
  obtain ⟨B,J,K,test⟩ := input d
  obtain ⟨m,hm,pos⟩ := ((enough_bits J K).and (eventually_gt_atTop 0)).exists
  obtain ⟨n,hn⟩ := h m
  obtain ⟨L,c,hc,run⟩ := test m n pos
  obtain ⟨a,ha,H⟩ := mass
  obtain ⟨l,hl⟩ := exists_nat_gt ((Fintype.card (PairIndex m K):ℝ)*2/(c*a))
  let W := layers L l
  obtain ⟨V,sub,P,obs,scale⟩ := run W (layers_spaced L l) (fun w _ => hn B w)
  have charge := selected P sub hm (fun w => c*μ w) obs scale
  rw [←mul_sum] at charge
  have big := (div_lt_iff₀ (mul_pos hc ha)).mp hl
  have lower := mul_le_mul_of_nonneg_left (layers_heavy μ H L l) hc.le
  unfold W at charge
  linarith

theorem no_finite_rules {p μ : Word → ℝ}
    (mass : PersistentMass μ) (input : TrialInput p μ)
    {A : Type} [Fintype A] (state : Word → A) (ratio : A → Bool → ℝ)
    (step : ∀ w b, p (w ++ [b]) = p w * ratio (state w) b) : False := by
  let e := Fintype.equivFin (A × Bool)
  exact infinite_rates mass input
    ⟨_,(fun i => ratio (e.symm i).1 (e.symm i).2),(fun w b => e (state w,b)),
      fun w b => by simpa using step w b⟩

#print axioms infinite_rates
#print axioms no_finite_rules
end
end Ties
