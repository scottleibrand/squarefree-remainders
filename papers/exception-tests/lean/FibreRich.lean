import FibreBudget

/-! An explicit distribution condition on the sample. For use with a published prime estimate, and also with elementary samples. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def drawn (S : ℕ → Prop) (X m a : ℕ) :=
  (Ioc 0 X).filter (fun n => S n ∧ n ≡ a [MOD m])

def rich (S : ℕ → Prop) := ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop,
    ∀ m a : ℕ, 36 ∣ m → 0 < m → m^8 ≤ 2^L → a < m → a.Coprime m →
      size L (1-δ)/(m:ℝ) ≤ (drawn S (2^L) m a).card

def losses (S : ℕ → Prop) (c L : ℕ) := (Ioc 0 (2^L)).filter (target S c)
def part (S : ℕ → Prop) (c L : ℕ) (s : Finset ℕ) := (losses S c L).filter (holds c L s)

lemma residues (hs : permitted s) (S : ℕ → Prop) (c L : ℕ) :
    (∑ a ∈ G c L s, (drawn S (2^L) (M s) a).card) ≤ (part S c L s).card := by
  have d : Set.PairwiseDisjoint ↑(G c L s) (drawn S (2^L) (M s)) := by
    intro a ha b hb e
    refine disjoint_left.mpr ?_
    intro n hn hm
    have z := (mem_filter.mp hn).2.2.symm.trans (mem_filter.mp hm).2.2
    exact e (z.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hb).1))
  rw [← card_biUnion d]
  apply card_le_card
  intro n hn
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hn
  obtain ⟨hx,sample,eq⟩ := mem_filter.mp h
  have u : holds c L s n := by
    unfold holds
    rw [show n%M s = a from Eq.trans eq (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1))]
    exact ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,sample,lose hs u (mem_Ioc.mp hx).2⟩,u⟩

lemma mod_limit (hs : s ∈ menu T) (lt : (36*T^2)^8 ≤ X) : (M s)^8 ≤ X := by
  rw [M,mod_eq]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 36
    (Nat.pow_le_pow_left (mem hs).2.2.le 2)) 8).trans lt

def plenty (S : ℕ → Prop) (L T : ℕ) (ε : ℝ) := ∀ m a : ℕ, 36 ∣ m → 0 < m →
    m ≤ 36*T^2 → a < m → a.Coprime m →
    size L (1-ε)/(m:ℝ) ≤ (drawn S (2^L) m a).card

lemma first_at (dist : plenty S L T ε) (c : ℕ) :
    size L (1-ε) * mass c L T ≤ ∑ n ∈ losses S c L, votes c L T n := by
  unfold votes mass
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro s hs
  have ps := (mem hs).1
  have eq : size L (1-ε)*((G c L s).card/(M s:ℝ)) =
      ∑ _ ∈ G c L s, size L (1-ε)/(M s:ℝ) := by rw [sum_const,nsmul_eq_mul];ring
  rw [eq,sum_boole]
  have e : ∑ a ∈ G c L s, size L (1-ε)/(M s:ℝ) ≤
      ∑ a ∈ G c L s, ((drawn S (2^L) (M s) a).card:ℝ) :=
    sum_le_sum fun a ha => dist (M s) a (dvd_mul_right ..) (pos ps)
      (by rw [M,mod_eq];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem hs).2.2.le _)) (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2.2.1
  rw [← Nat.cast_sum] at e
  exact e.trans (Nat.cast_le.mpr (residues ps S c L))

theorem ample_sample (r : rich S) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, (36*T^2)^8 ≤ 2^L → plenty S L T ε := by
  filter_upwards [r ε ep] with L dist
  exact fun T h m a d mp le => dist m a d mp ((Nat.pow_le_pow_left le 8).trans h)

theorem first (r : rich S) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, (36*T^2)^8 ≤ 2^L → ∀ c : ℕ,
      size L (1-ε) * mass c L T ≤ ∑ n ∈ losses S c L, votes c L T n := by
  filter_upwards [ample_sample r ep] with L dist
  exact fun T lt c => first_at (dist T lt) c

end
end ShiftGap.Price.Fibre
