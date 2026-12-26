import FullLinesBound
import SlopeLines

/-! Test all odd prime rows between B and X. Every square hit above B
on a positive remainder at most X is detected by one of these rows. -/
namespace FullScreen
open Finset Filter FullStatement Slope TowellStatement
open TowellAllStatement (pool)
open scoped Classical
noncomputable section
variable {B X : ℕ}

def rows (B X : ℕ) := (pool X).filter (fun p => B < p)

lemma primes (B X : ℕ) : ∀ p ∈ rows B X, p.Prime ∧ 2 < p :=
  fun _ m => (TowellComparison.pool_mem.mp (mem_filter.mp m).1).2

lemma above (B X : ℕ) : ∀ p ∈ rows B X, B < p := fun _ m => (mem_filter.mp m).2

lemma visible (bp : 2 ≤ B) (X : ℕ) : displays (free B) (rows B X) X := by
  intro n S _ top lo _
  have complete := TowellComparison.complete_labels X n S lo top
  ext s
  rw [clear,kept,mem_filter,mem_filter]
  refine and_congr_right fun hs => ?_
  constructor
  · rintro ok ⟨p,gt,pr,dv⟩
    have z := (complete p s).mpr ⟨pr,bp.trans_lt gt,hs,dv⟩
    obtain ⟨u,e⟩ := mem_filter.mp z
    have m : p ∈ rows B X := mem_filter.mpr ⟨(mem_product.mp u).1,gt⟩
    exact ok p m (mem_filter.mpr ⟨mem_product.mpr ⟨m,hs⟩,e⟩)
  intro freeAt p m hit
  have z : (p,s) ∈ observed (pool X) S n :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp m).1,hs⟩,(mem_filter.mp hit).2⟩
  obtain ⟨pr,_,_,dv⟩ := (complete p s).mp z
  exact freeAt ⟨p,above B X p m,pr,dv⟩

/-- Once the reciprocal-order tail costs at most half the tolerated
loss, the exceptional count has the same power estimate as before. -/
theorem lines {B : ℕ} {δ a ε : ℝ} (bp : 2 ≤ B) (d : 0 < δ) (sm : a < 1)
    (tail : tailBound B ((1-a)/2)) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      ∀ W : ℕ, δ*L ≤ (W:ℝ) → W ≤ L → ∀ S : Finset ℕ, line S W →
        Probe.band (shortfall (free B) a W S) L ≤ C*((2:ℝ)^L)^(28/43+ε) := by
  have tiny := line_tail_for (fun P => ∀ p ∈ P, B < p) d (decay sm tail _)
  exact lines_for (rows B) (primes B) (visible bp)
    (tiny.mono fun L z W sz => z W sz _ (primes B (2^(L+1))) (above B _)) ep

#print axioms visible
#print axioms lines

end
end FullScreen
