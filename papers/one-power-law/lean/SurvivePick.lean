import SurviveLift
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

/-! Select the flexible classes dealt with on this level of a period.
Projection of any remaining flexible class must preserve the given witness. -/
namespace ResidueFloor
open Finset
open scoped Classical
noncomputable section

def safe (m a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) : Prop :=
  ∀ i ∈ S, ¬x ≡ a i [MOD m i]

def slots (p N : ℕ) (m a : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  (range p).filter (fun j => safe m a S (x+N*j))

def lower (N : ℕ) (m : ℕ → ℕ) := fun i => N.gcd (m i)

def active (N t : ℕ) (m a : ℕ → ℕ) (F : Finset ℕ) :=
  F.filter (fun i => t ≡ a i [MOD lower N m i])

variable {m a : ℕ → ℕ} {S F : Finset ℕ} {p N t x : ℕ}

lemma many_slots (pr : Nat.Prime p) (h : ∀ i ∈ S, Flex p N (m i)) :
    p - S.card ≤ (slots p N m a S x).card := by
  let bad := (range p).filter (fun j => ¬safe m a S (x+N*j))
  have ex (j : ℕ) (hj : j ∈ bad) : ∃ i ∈ S, x+N*j ≡ a i [MOD m i] := by
    have z := (mem_filter.mp hj).2
    unfold safe at z
    push Not at z
    exact z
  choose! f mem hit using ex
  have le : bad.card ≤ S.card := by
    apply card_le_card_of_injOn f (fun i hi => mem i hi)
    intro i hi j hj eq
    have z := hit i hi
    rw [eq] at z
    exact (h _ (mem j hj)).one pr (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) (z.trans (hit j hj).symm)
  have d : (slots p N m a S x).card + bad.card = p :=
    (card_filter_add_card_filter_not ..).trans (card_range p)
  omega

lemma active_slot (pr : Nat.Prime p) (hx : x < N) (h : ∀ i ∈ S, Flex p N (m i))
    (avoid : safe m a S t) (live : ∀ i ∈ S, t ≡ a i [MOD lower N m i]) :
    1 ≤ (slots p N m a S x).card := by
  apply card_pos.mpr
  by_cases ok : safe m a S x
  · exact ⟨0,mem_filter.mpr ⟨mem_range.mpr pr.pos,by simpa using ok⟩⟩
  unfold safe at ok
  push Not at ok
  obtain ⟨i,hi,blocked⟩ := ok
  have u : x ≡ t [MOD N.gcd (m i)] :=
    (blocked.of_dvd (Nat.gcd_dvd_right ..)).trans (live i hi).symm
  obtain ⟨j,hj,eq⟩ := (h i hi).meet pr hx u
  refine ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,?_⟩⟩
  intro r hr e
  have z : x+N*j ≡ t [MOD N.gcd (m r)] :=
    (e.of_dvd (Nat.gcd_dvd_right ..)).trans (live r hr).symm
  exact avoid _ hr (((h i hi).join (h r hr) pr eq z).symm.trans e)

def debit (p : ℕ) (F : Finset ℕ) := min F.card (p-1)

theorem pick (pr : Nat.Prime p) (h : ∀ i ∈ F, Flex p N (m i)) (avoid : safe m a F t) :
    ∃ T ⊆ F, active N t m a F ⊆ T ∧ debit p F ≤ T.card ∧
      ∀ x < N, p-debit p F ≤ (slots p N m a T x).card := by
  let A := active N t m a F
  have sub : A ⊆ F := filter_subset ..
  rcases le_or_gt A.card (debit p F) with low|high
  · obtain ⟨T,aT,bT,size⟩ := exists_subsuperset_card_eq sub low
      (show debit p F ≤ F.card from min_le_left _ _)
    refine ⟨T,bT,aT,size.ge,fun x _ => ?_⟩
    rw [← size]
    exact many_slots pr (fun i hi => h _ (bT hi))
  have e : p-debit p F = 1 := by
    have d := card_le_card sub
    have k := pr.two_le
    unfold debit at high ⊢
    omega
  refine ⟨A,sub,Subset.rfl,high.le,fun x hx => ?_⟩
  rw [e]
  exact active_slot pr hx (fun i hi => h _ (sub hi))
    (fun i hi => avoid i (sub hi)) (fun i hi => (mem_filter.mp hi).2)

end
end ResidueFloor
