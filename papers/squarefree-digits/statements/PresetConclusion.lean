import PresetAssemble
import PresetWords
import SwitchSharp

/-! The uniform prescribed-bit conclusion. The square-modulus input is
spelled out in PresetSieve, and the external height input in PackSource. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {b₀ : ℕ} {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

open Real

def conclusion (P : ℕ → ℕ → Prop) :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ (H : ℕ) (s u : Finset ℕ),
    J ≤ H → s ⊆ slots H → u ⊆ slots H → Disjoint u s → P H s.card →
    |((accepted s u).card:ℝ) - (8/π^2)*2^s.card| ≤ η*2^s.card

theorem fixed (caps : Switch.Caps) (sv : Window b₀ a) (ap : 0 < a) :
    conclusion (dense b₀ a) := by
  intro η ep
  obtain ⟨J,h⟩ := uniform caps sv ap ep
  refine ⟨J,?_⟩
  intro H s u big sf su d freq
  rw [← assignment]
  exact h H s _ big (max_word sf su d) freq

lemma restrict {P Q : ℕ → ℕ → Prop} (v : conclusion P)
    (implies : ∀ H f, Q H f → P H f) : conclusion Q := by
  intro η ep
  obtain ⟨J,h⟩ := v η ep
  exact ⟨J,fun H s u big sf su d ok => h H s u big sf su d (implies H s.card ok)⟩

theorem forty (caps : Switch.Caps) (sv : Sieve 4) {ε : ℝ} (ep : 0 < ε) :
    conclusion (fun H f => (2/5 + ε)*H ≤ f) := by
  obtain ⟨a,z⟩ := exists_nat_gt ((3:ℝ)/(5*ε))
  have ap := Nat.cast_pos.mp (lt_trans (by positivity : 0 < (3:ℝ)/(5*ε)) z)
  rw [div_lt_iff₀ (by positivity : 0 < 5*ε)] at z
  refine restrict (fixed caps (of_sieve sv ap) ap) ?_
  intro H f h
  have e : (2*(a:ℝ)+3)*H ≤ 5*a*(f:ℝ) := by
    have v := mul_le_mul_of_nonneg_right z.le (Nat.cast_nonneg (α:=ℝ) H)
    have t := mul_le_mul_of_nonneg_left h (show 0 ≤ 5*(a:ℝ) by positivity)
    linarith only [v,t]
  unfold dense
  norm_num
  exact_mod_cast e

theorem half (caps : Switch.Caps) (sv : Sieve 4) : conclusion (fun H f => H ≤ 2*f) := by
  refine restrict (fixed caps (of_sieve sv (by decide : 0 < 6)) (by decide : 0 < 6)) ?_
  intro H f h
  unfold dense
  omega

theorem answer (src : Pack.Source.SharpHigherAbc) (sv : Sieve 4) :
    conclusion (fun H f => H ≤ 2*f) ∧
    ∀ ε : ℝ, 0 < ε → conclusion (fun H f => (2/5 + ε)*H ≤ f) := by
  have rem : Defect.RemInput := fun B {_} dp => Pack.budget (Pack.from_sharp src) B dp
  exact ⟨half (Switch.caps rem.cap) sv,fun _ ep => forty (Switch.caps rem.cap) sv ep⟩

#print axioms half
#print axioms forty
#print axioms answer
end
end Preset
