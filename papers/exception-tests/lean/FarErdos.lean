import FarBlock

/-! Erdős problem 11 with exponent zero allowed. The independent-prime main term is the mean of two consecutive failure densities. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


def failure (n : ℕ) := Odd n ∧ UniversalFailure n
def exceptions (L X : ℕ) := ((Ioc (2^L) X).filter failure).card

lemma partition (L X : ℕ) : exceptions L X = block L X 1 + block L X 3 := by
  let W := Ioc (2^L) X
  have eq : W.filter failure = W.filter (omits 1) ∪ W.filter (omits 3) := by
    ext n
    simp only [mem_filter,mem_union,failure,omits,Nat.odd_iff]
    constructor
    · rintro ⟨a,b,c⟩
      rcases (show n%4=1 ∨ n%4=3 by omega) with x|x
      · exact .inl ⟨a,x,c⟩
      · exact .inr ⟨a,x,c⟩
    rintro (⟨a,b,c⟩|⟨a,b,c⟩) <;> exact ⟨a,by omega,c⟩
  have dis : Disjoint (W.filter (omits 1)) (W.filter (omits 3)) := by
    apply disjoint_left.mpr
    intro n a b
    have := (mem_filter.mp a).2.1
    have := (mem_filter.mp b).2.1
    omega
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

def mean (L : ℕ) := (Early.α L+Early.α (L+1))/2

theorem combined {γ : ℝ} (gp : 1 < γ) (ok : Compare 1 γ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
    |(exceptions L X:ℝ) - (X-2^L:ℕ)*mean L| ≤ C*(X:ℝ)^B := by
  obtain ⟨C,cp,h⟩ := residues gp ok
  refine ⟨C+C,by positivity,?_⟩
  filter_upwards [h] with X step
  intro L lp lx hi
  have a := step L lp lx hi 1 1 L (.inl ⟨rfl,rfl,rfl⟩)
  have b := step L lp lx hi 3 0 (L+1) (.inr ⟨rfl,rfl,rfl⟩)
  rw [partition,Nat.cast_add,mean,add_mul C]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem erdos_count (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
    |((((Ioc (2^L) X).filter fun n => Odd n ∧
        ∀ e : ℕ, 2^e < n → ¬ Squarefree (n-2^e)).card:ℝ)
      - (X-2^L:ℕ)*((Early.α L+Early.α (L+1))/2))| ≤ C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨γ,gp,ok⟩ := uniform ep
  have e (L X : ℕ) : ((Ioc (2^L) X).filter fun n => Odd n ∧
      ∀ e : ℕ, 2^e < n → ¬ Squarefree (n-2^e)) = (Ioc (2^L) X).filter failure := by
    ext n
    simp only [mem_filter,failure,UniversalFailure]
  simp_rw [e]
  exact combined gp ok

end
end PairBound.Law.Far
