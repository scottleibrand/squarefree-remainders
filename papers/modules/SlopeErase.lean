import SlopeBand

/-! Legal reflected shifts correspond to successful erasures when the
remainder is squarefree. The short intervals cost their entire length. -/
namespace Slope
open Finset BinaryLayer Spread EdgeLaw Terminal TerminalStatement
open scoped Classical
noncomputable section
variable {R : ℕ → Prop}
variable {h k K n q W : ℕ} {s : Finset ℕ} {a δ : ℝ}

lemma erase_ok (xs : s ∈ layer h (k+1)) (np : 0 < n) :
    ((kept R (minus s (start h n s) (width h n s)) n).card:ℝ) ≤
      size (part h (marked R h k n) s) := by
  have u : kept R (minus s (start h n s) (width h n s)) n ⊆
      (part h (marked R h k n) s).image value := by
    intro y hy
    obtain ⟨m,ok⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    let e := start h n s + i
    obtain ⟨r,_,low⟩ := window hi
    have m : e ∈ s := filled h s r
    have eq : value (s.erase e) = value s - 2^e := by
      have w : 2^e + value (s.erase e) = value s := add_sum_erase s _ m
      omega
    refine mem_image.mpr ⟨s.erase e,?_,eq⟩
    have belong : belongs h s (s.erase e) := by
      refine ⟨erase_subset ..,?_⟩
      rw [sdiff_erase_self m]
      exact singleton_subset_iff.mpr r
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨layer_mem.mpr
      ⟨(erase_subset ..).trans (layer_mem.mp xs).1,?_⟩,?_⟩,?_⟩,belong⟩
    · rw [card_erase_of_mem m,(layer_mem.mp xs).2];omega
    · change value s - n < 2^e at low
      omega
    · rwa [eq]
  exact Nat.cast_le.mpr ((card_le_card u).trans card_image_le)

lemma row (xs : s ∈ layer h (k+1)) (odd : Odd n) (ap : 0 < a) (al : a ≤ 1)
    (dp : 0 < δ) (fit : k+1 ≤ h) (thin : h-k ≤ K) (ok : prepared R a δ h K n) :
    a * size (part h (viable h k n) s) ≤ size (part h (marked R h k n) s) + δ*h := by
  have np := Odd.pos odd
  have r := mul_le_mul_of_nonneg_left (room xs n) ap.le
  apply r.trans
  by_cases wide : δ*h ≤ (width h n s:ℝ)
  · have test := ok.2 (k+1) fit (by omega) s xs (start h n s)
      ((start_le ..).trans (run_le ..)) _ (width_le ..) wide (fun _ hi => (window hi).2.1)
    have pass : a * (width h n s:ℝ) ≤ ((kept R (minus s (start h n s) (width h n s)) n).card:ℝ) := by
      apply le_of_not_gt
      intro l
      refine test ⟨odd,?_,l⟩
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have le := (window hi).2.2
      omega
    exact (pass.trans (erase_ok (R:=R) xs np)).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_of_le_one_left (by positivity) al).trans
    ((le_of_not_ge wide).trans (le_add_of_nonneg_left (size_nonneg _)))

#print axioms erase_ok
#print axioms row
end
end Slope
