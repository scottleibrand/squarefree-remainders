import AtomEnergy

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A large activation probability produces a well-balanced mark
after restricting to alternate exponents. -/

lemma giant_variance (h : giant p) : 1/8 ≤ variance (labels altIdx) p := by
  have pp := h.1.1.pos
  have near : (p:ℝ)^2 < 2*(period p:ℝ) := by exact_mod_cast h.2
  have le : (period p:ℝ) ≤ (p:ℝ)^2 := by
    have v := size_mono (label_sub h.1 allIdx)
    rw [all_size h.1] at v
    simpa [size] using v
  have eq := alt_size h.1 (even_period h)
  have a : 1/4 ≤ prob (labels altIdx) p := by
    rw [prob,le_div_iff₀ (by positivity)]
    linarith
  have b : prob (labels altIdx) p ≤ 1/2 := by
    rw [prob,div_le_iff₀ (by positivity)]
    linarith
  unfold variance
  nlinarith

lemma rich_alt (hb : unbounded) : rich altIdx := by
  have build (n : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, giant p) ∧
      n/8 ≤ energy (labels altIdx) S := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp [energy]⟩
    | succ n ih =>
      obtain ⟨S,g,b⟩ := ih
      obtain ⟨p,hp,large⟩ := hb (S.sup id)
      have out : p ∉ S := fun h => hp.not_ge (le_sup (f:=id) h)
      refine ⟨insert p S,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|v
        · exact large
        exact g q v
      rw [energy,sum_insert out,Nat.cast_succ]
      unfold energy at b
      linarith only [b,giant_variance large]
  intro H
  obtain ⟨n,hi⟩ := exists_nat_gt (8*H)
  obtain ⟨S,g,b⟩ := build n
  exact ⟨S,fun p hp => ⟨(g p hp).1,alt_agree (even_period (g p hp))⟩,
    le_trans (by linarith only [hi] : H ≤ (n:ℝ)/8) b⟩

def freq (B T : ℕ) (c : ℕ → Prop) (z ε : ℝ) :=
  (∑ n ∈ range (modulus B), band z ε (score B T c n))/(modulus B:ℝ)

def diffuse (c : ℕ → Prop) (z : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ,
    ∀ B ≥ D, ∀ T, cycle B T → freq B T c z ε ≤ τ

lemma freq_le (B T : ℕ) (c : ℕ → Prop) (z ε : ℝ) : freq B T c z ε ≤ 1 := by
  have := modulus_pos B
  rw [freq,div_le_one (by positivity)]
  refine (sum_le_sum (s:=range (modulus B)) fun n _ => flag_le_one _).trans_eq ?_
  simp

theorem diffuse_rich {c : ℕ → Prop} (r : rich c) (h : c 0) (zp : 0 < z) :
    diffuse c z := by
  intro τ tp
  obtain ⟨J,cj,big⟩ := r (hurdle z τ)
  obtain ⟨ε,ep,sm⟩ := small_radius J (labels c) zp
  refine ⟨ε,ep,J.sup id,?_⟩
  intro B bd T per
  have sub : J ⊆ primes B :=
    fun p hp => prime_mem.mpr ⟨(cj p hp).1,(le_sup (f:=id) hp).trans bd⟩
  have mp := modulus_pos B
  rw [freq,div_le_iff₀ (by positivity)]
  exact small_mass sub (fun p hp => label_sub (cj p hp).1 c)
    (fun p hp => score_cells (sub hp) (cj p hp).2 h per) sm ep zp tp big

end
end LocalLaw
