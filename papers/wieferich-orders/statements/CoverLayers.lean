import CoverLoss
import SurviveUniform

/-! Group periods by their largest prime factor. A high layer must pay for every value of its prime in an irredundant cover. -/
namespace ShiftGap.Strip
open Finset Orders Envelope Filter Real
open scoped Classical Topology
noncomputable section

variable {s t : Finset ℕ} {p q r n b i j k B K L N : ℕ} {δ a : ℝ}

def peak (q : ℕ) := if h : (period q).primeFactors.Nonempty then
    (period q).primeFactors.max' h else 0

def layer (s : Finset ℕ) (r : ℕ) := s.filter (fun q => peak q = r)
def trim (s : Finset ℕ) (B : ℕ) := s.filter (fun q => peak q ≤ B)

lemma peak_nonempty (hq : Allowed q) : (period q).primeFactors.Nonempty := by
  apply Nat.nonempty_primeFactors.mpr
  have pos : 0 < period q := (finOrder hq).orderOf_pos
  have ne : period q ≠ 1 := fun e => not_unit hq (dvd_of_eq e)
  omega

lemma peak_spec (hq : Allowed q) : (peak q).Prime ∧ peak q ∣ period q := by
  have h : peak q ∈ (period q).primeFactors := by
    rw [peak,dite_eq_left (peak_nonempty hq)]
    exact max'_mem ..
  exact ⟨Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h⟩

lemma peak_ge (hq : Allowed q) (hr : r.Prime) (hd : r ∣ period q) :
    r ≤ peak q := by
  rw [peak,dite_eq_left (peak_nonempty hq)]
  exact le_max' _ _ (hr.mem_primeFactors hd (finOrder hq).orderOf_pos.ne')

lemma peak_ordinary (hq : Allowed q) (w : ¬ W q) : peak q = q :=
  le_antisymm (bound hq _ (peak_spec hq).1 (peak_spec hq).2)
    (peak_ge hq hq.1 (self_factor hq w))

lemma top_active (hs : Good s) (hr : r.Prime) (top : ∀ p ∈ s, peak p ≤ r) :
    active s r = layer s r := by
  ext q
  simp only [active,layer,mem_filter]
  apply and_congr_right
  intro mem
  exact ⟨fun hd => le_antisymm (top q mem) (peak_ge (hs q mem) hr hd),
    fun eq => eq ▸ (peak_spec (hs q mem)).2⟩

lemma layer_bound (hs : Good s) (hr : r.Prime) (top : ∀ p ∈ s, peak p ≤ r) :
    (active s r).card ≤ (if r ∈ normal s then 1 else 0) + (layer (special s) r).card := by
  rw [top_active hs hr top]
  have sub : layer s r ⊆ (if r ∈ normal s then {r} else ∅) ∪ layer (special s) r := by
    intro q hq
    obtain ⟨mem,eq⟩ := mem_filter.mp hq
    by_cases hw : W q
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,hw⟩,eq⟩)
    have qr := (peak_ordinary (hs _ mem) hw).symm.trans eq
    rw [← qr]
    have h : q ∈ normal s := mem_filter.mpr ⟨mem,hw⟩
    exact mem_union_left _ (by simp [h])
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  split <;> simp

theorem collision (hs : Good s) (hc : minimal s n) (mem : q ∈ s)
    (top : ∀ p ∈ s, peak p ≤ peak q) :
    peak q ≤ (if peak q ∈ normal s then 1 else 0) + (layer (special s) (peak q)).card := by
  obtain ⟨hr,hd⟩ := peak_spec (hs _ mem)
  exact (multiplicity hs hc hr mem hd).trans (layer_bound hs hr top)

theorem confine (hs : Good s) (hc : Covers s n)
    (few : ∀ r : ℕ, r.Prime → B < r → (layer (special s) r).card + 1 < r) :
    Covers (trim s B) n := by
  obtain ⟨t,sub,ht⟩ := reduce hc
  have gt : Good t := fun _ h => hs _ (sub h)
  have within : t ⊆ trim s B := by
    intro p hp
    obtain ⟨q,hq,top⟩ := exists_max_image t peak ⟨p,hp⟩
    refine mem_filter.mpr ⟨sub hp,(top p hp).trans ?_⟩
    by_contra! big
    have lo := collision gt ht hq top
    have hi := few _ (peak_spec (gt _ hq)).1 big
    have le : (layer (special t) (peak q)).card ≤ (layer (special s) (peak q)).card :=
      card_le_card (filter_subset_filter _ (filter_subset_filter W sub))
    split at lo <;> omega
  intro e
  obtain ⟨q,hq,h⟩ := ht.1 e
  exact ⟨q,within hq,h⟩

end
end ShiftGap.Strip
