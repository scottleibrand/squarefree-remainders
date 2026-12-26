import LayerBlocks

/-! For each fixed upper part, a union bound over the possible large
squares is cheap relative to the number of available completions. -/
namespace BinaryLayer
open Finset SwapCounts
open scoped Classical
noncomputable section
variable {a b d n H k L r P : ℕ} {u : Finset ℕ}

def regular (L j : ℕ) (s : Finset ℕ) :=
  j ≤ (bottom L s).card ∧ (bottom L s).card + j ≤ L
def struck (L P n : ℕ) (s : Finset ℕ) :=
  ∃ p < P, 2^(L+1) ≤ p^2 ∧ value s ≡ n [MOD p^2]

lemma fixed_cost (F : Family) (h : ∀ s ∈ F, upper L s = u ∧ struck L P n s) : F.card ≤ P := by
  let S := fun p : ℕ => F.filter fun s => 2^(L+1) ≤ p^2 ∧ value s ≡ n [MOD p^2]
  have sub : F ⊆ (range P).biUnion S := by
    intro s hs
    obtain ⟨p,lt,big,eq⟩ := (h s hs).2
    exact mem_biUnion.mpr ⟨p,mem_range.mpr lt,mem_filter.mpr ⟨hs,big,eq⟩⟩
  have at_most_one (p) (_ : p ∈ range P) : (S p).card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨sf,big,x⟩ := mem_filter.mp hs
    obtain ⟨tf,_,y⟩ := mem_filter.mp ht
    exact unique_low big ((h s sf).1.trans (h t tf).1.symm) x y
  simpa only [card_range,mul_one] using
    (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ at_most_one)

def hitRegular (a b d r H k n : ℕ) :=
  (layer H k).filter fun s => regular (a*r) (b*r) s ∧ struck (a*r) (2^(d*r)) n s

lemma one_bucket (blk : Block a b d) (le : a*r ≤ H) (u : Finset ℕ) (k n : ℕ) :
    2^r * (bucket (a*r) u (hitRegular a b d r H k n)).card ≤
      (bucket (a*r) u (layer H k)).card := by
  let F := bucket (a*r) u (hitRegular a b d r H k n)
  rcases F.eq_empty_or_nonempty with empty|⟨s,hs⟩
  · change 2^r * F.card ≤ _
    simp only [empty,card_empty,mul_zero,Nat.zero_le]
  have ct : F.card ≤ 2^(d*r) := by
    apply fixed_cost (L:=a*r) (u:=u) (n:=n)
    intro t ht
    obtain ⟨x,y⟩ := mem_filter.mp ht
    exact ⟨y,(mem_filter.mp x).2.2⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp hs
  obtain ⟨ls,⟨lo,hi⟩,_⟩ := mem_filter.mp mem
  have total := choices le ls
  rw [eq] at total
  exact (Nat.mul_le_mul_left _ ct).trans ((payoff blk lo hi).trans total)

theorem typical (blk : Block a b d) (le : a*r ≤ H) (k n : ℕ) :
    2^r * (hitRegular a b d r H k n).card ≤ H.choose k := by
  let U := (layer H k).image (upper (a*r))
  have fiber (F : Family) (sub : F ⊆ layer H k) :
      F.card = ∑ u ∈ U, (bucket (a*r) u F).card :=
    card_eq_sum_card_fiberwise (f:=upper (a*r))
      (show Set.MapsTo (upper (a*r)) F U from fun _ h => mem_image_of_mem _ (sub h))
  rw [← layer_card,fiber _ (show hitRegular a b d r H k n ⊆ layer H k from filter_subset ..),
    fiber _ (Subset.refl (layer H k)),mul_sum]
  exact sum_le_sum fun u _ => one_bucket blk le u k n

#print axioms typical
end
end BinaryLayer
