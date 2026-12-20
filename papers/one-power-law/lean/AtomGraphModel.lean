import AtomGraph

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

def awake (B n : ℕ) :=
  (primes B).filter (fun p => n%p^2 ∈ labels allIdx p)

def phases (n : ℕ) :=
  fun p => if h : ∃ i, symbol p i = n%p^2 then Classical.choose h else 0

lemma chosen (hp : p ∈ awake B n) : symbol p (phases n p) = n%p^2 := by
  have ex : ∃ i, symbol p i = n%p^2 := by
    obtain ⟨i,_,h⟩ := mem_image.mp (mem_filter.mp hp).2
    exact ⟨i,h⟩
  rw [phases,dite_eq_left ex]
  exact Classical.choose_spec ex

lemma avoiding (B n i : ℕ) : passesAt (primes B) allIdx n i ↔
    ∀ p ∈ awake B n, ¬ i ≡ phases n p [MOD period p] := by
  constructor
  · intro h p hp same
    have pr := (mem_filter.mp hp).1
    exact h.2 p pr (((symbol_eq (prime_mem.mp pr).1).mpr same).trans (chosen hp))
  intro h
  refine ⟨trivial,?_⟩
  intro p pr eq
  have ap := (prime_mem.mp pr).1
  have hp : p ∈ awake B n := mem_filter.mpr
    ⟨pr,eq ▸ (label_mem ap (all_agree p) i).mpr trivial⟩
  exact h p hp ((symbol_eq ap).mp (eq.trans (chosen hp).symm))

theorem graph_model (per : cycle B T) (n : ℕ) :
    model B T 1 n = graphCount (awake B n) period (phases n) T / T := by
  have pos : ∀ i ∈ awake B n, 0 < period i :=
    fun i hi => (finOrder (prime_mem.mp (mem_filter.mp hi).1).1).orderOf_pos
  have dv : (awake B n).lcm period ∣ T :=
    lcm_dvd fun i hi => div_period (mem_filter.mp hi).1 per
  rw [← graph_answer _ _ _ _ pos dv,← score_eq,score,portion,avoidCount]
  simp_rw [avoiding]
  rw [flag_sum,size]

end
end LocalLaw
