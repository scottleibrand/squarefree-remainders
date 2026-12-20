import AtomApprox

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Convert the finite band bound to an upper density statement for
actual squarefree successes. -/

def test (B T : ℕ) (z ε : ℝ) (n : ℕ) := |model B T 1 n-z| ≤ ε
def cluster (z ε : ℝ) (n : ℕ) := Odd n ∧ |actual 1 n - z| ≤ ε

lemma freq_band (B T : ℕ) (z ε : ℝ) (dp : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, |Branch.freq X (oddSet (test B T z ε)) -
      freq B T allIdx z ε / 2| ≤ δ := by
  have rep : repeatsAt (modulus B) (test B T z ε) := by
    intro a b eq
    rw [test,test,Representation.periodic eq]
  have h := odd_error (Nat.coprime_two_left.mp (modulus_odd B)) rep dp
  have eq : circle (modulus B) (test B T z ε) = freq B T allIdx z ε := by
    simp only [circle,freq,test,band,score_eq]
  rwa [eq] at h

lemma freq_cover {F G H : ℕ → Prop} (X : ℕ)
    (s : ∀ n, F n → G n ∨ H n) :
    Branch.freq X F ≤ Branch.freq X G + Branch.freq X H := by
  apply (freq_excess X F G).trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply size_mono
  intro n hn
  obtain ⟨h,f,no⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,(s n f).resolve_left no⟩

lemma no_cluster (d : diffuse allIdx z) : ¬ mass z := by
  rintro ⟨c,cp,h⟩
  obtain ⟨ε,ep,D,small⟩ := d (c/2) (by positivity)
  obtain ⟨J,bd⟩ := approx (by decide : 0 < 1) (show 0 < ε/24 by positivity)
    (show 0 < c/4 by positivity)
  let B := max D J
  let T := (modulus B).totient
  have per : cycle B T := common_cycle B
  have v := small B (le_max_left ..) T per
  obtain ⟨N,w⟩ := eventually_atTop.mp ((bd B (le_max_right ..) T per).and
    (freq_band B T z ε (show 0 < c/4 by positivity)))
  obtain ⟨X,ge,xp,lo⟩ := h (ε/2) (by positivity) N
  have hit : c ≤ Branch.freq X (cluster z (ε/2)) :=
    (le_div_iff₀ (by positivity : (0:ℝ) < X)).mpr (by
      unfold Branch.count
      refine lo.trans_eq ?_
      congr 2
      ext n
      simp [cluster])
  have cov : Branch.freq X (cluster z (ε/2)) ≤
      Branch.freq X (oddSet (test B T z ε)) + Branch.freq X (deviate B T 1 (ε/24)) := by
    apply freq_cover
    rintro n ⟨o,ne⟩
    by_cases m : |actual 1 n - model B T 1 n| ≤ 12*(ε/24)
    · left
      refine ⟨o,?_⟩
      unfold test
      rw [abs_le] at ne m ⊢
      constructor <;> linarith
    exact Or.inr ⟨o,lt_of_not_ge m⟩
  obtain ⟨u,r⟩ := w X ge
  linarith only [v,cp,cov,hit,u,(abs_le.mp r).2]

end
end LocalLaw
