import BoxInteger

namespace Protected
open Finset Real
noncomputable section

abbrev Mark := ℕ × ℕ × ℕ
def Mark.safe (m : Mark) (x : ℕ) :=
  m.2.2 < m.1 ∧ digit m.1 m.2.1 x ≠ m.2.2
def Mark.blocks (m : Mark) (d a : ℕ) :=
  m.1 ∈ d.primeFactors ∧ m.2.1 < d.factorization m.1 ∧ digit m.1 m.2.1 a = m.2.2

theorem find_reason {x d a : ℕ} (hd : d ≠ 0) (h : ¬x ≡ a [MOD d]) :
    ∃ m : Mark, Mark.safe m x ∧ Mark.blocks m d a := by
  rw [match_iff hd] at h
  push Not at h
  obtain ⟨p,hp,k⟩ := h
  rw [digits_iff] at k
  push Not at k
  obtain ⟨i,hi,u⟩ := k
  exact ⟨(p,i,digit p i a),⟨Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos,u⟩,hp,hi,rfl⟩

def atPrime (M : Finset Mark) (p : ℕ) := M.filter (fun m => m.1 = p)
def atDigit (M : Finset Mark) (p i : ℕ) :=
  (atPrime M p).filter (fun m => m.2.1 = i)

def marks (M : Finset Mark) (p : ℕ) : Axis :=
  ⟨fun i => (atDigit M p i).image (fun m => m.2.2), (atPrime M p).card⟩

lemma digit_card {M : Finset Mark} (p k : ℕ) :
    ∑ i ∈ range k, ((marks M p).bans i).card ≤ (marks M p).cost := by
  refine (sum_le_sum (fun i _ => card_image_le (s := atDigit M p i)
    (f := fun m => m.2.2))).trans ?_
  let U := (atPrime M p).filter (fun m => m.2.1 < k)
  have h (i : ℕ) (hi : i ∈ range k) : atDigit M p i = U.filter (fun m => m.2.1 = i) := by
    ext m
    simp only [atDigit,U,mem_filter]
    exact ⟨fun ⟨e,r⟩ => ⟨⟨e,r.symm ▸ mem_range.mp hi⟩,r⟩,fun ⟨⟨e,_⟩,r⟩ => ⟨e,r⟩⟩
  rw [sum_congr rfl (fun i hi => congrArg Finset.card (h i hi))]
  have e := sum_fiberwise_of_maps_to (s := U) (t := range k) (g := fun m => m.2.1)
    (fun m hm => mem_range.mpr (mem_filter.mp hm).2) (fun _ => (1:ℕ))
  simp at e
  exact e.le.trans (card_le_card (filter_subset _ _))

lemma marks_legal {M : Finset Mark} {x : ℕ} (s : ∀ m ∈ M, Mark.safe m x) {p : ℕ} (hp : p.Prime) :
    Legal (marks M p) p := by
  refine ⟨fun i => ?_,digit_card p⟩
  have f (j) (h : j ∈ (marks M p).bans i) : j < p ∧ digit p i x ≠ j := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨t,rfl⟩ := mem_filter.mp hm
    obtain ⟨u,rfl⟩ := mem_filter.mp t
    exact s m u
  have sub : (marks M p).bans i ⊆ range p := fun _ h => mem_range.mpr (f _ h).1
  refine ⟨sub,?_⟩
  apply lt_of_lt_of_eq _ (card_range p)
  apply card_lt_card
  exact ⟨sub,fun h => (f _ (h (mem_range.mpr (show digit p i x < p from Nat.mod_lt _ hp.pos)))).2 rfl⟩

lemma protect_mark {x n d a : ℕ} {M : Finset Mark}
    (cleanX : ∀ p ∈ past n, clean (marks M p) p n x)
    {m : Mark} (hm : m ∈ M) (k : Mark.blocks m d a) (small : d < n) :
    ¬x ≡ a [MOD d] := by
  intro bad
  obtain ⟨p,i,u⟩ := k
  have nz := (Nat.mem_primeFactors.mp p).2.2
  have le := (i.trans (Nat.factorization_lt _ nz)).trans small
  apply cleanX _ (sub_past small p) _ le
  rw [digit_eq i (bad.of_dvd (component _ nz)),u]
  exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_filter.mpr ⟨hm,rfl⟩,rfl⟩,rfl⟩

#print axioms protect_mark
end
end Protected
