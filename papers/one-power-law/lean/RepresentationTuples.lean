import RepresentationQuestion
import SpreadRate

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

lemma make_inj : Function.Injective make := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simpa [make] using h

lemma tuples_sum (L j : ℕ) (g : List ℕ → ℝ) :
    ∑ w ∈ tuples L (j+1), g w = ∑ i ∈ range L, ∑ w ∈ tuples L j, g ((1+i)::w) := by
  rw [tuples,sum_image make_inj.injOn,sum_product]
  rfl

lemma tuples_card (L j : ℕ) : (tuples L j).card = L^j := by
  induction j with
  | zero => simp [tuples]
  | succ j ih => rw [tuples,card_image_of_injOn make_inj.injOn,card_product,card_range,
      ih,pow_succ']

lemma tuples_size (L j : ℕ) : size (tuples L j) = (L:ℝ)^j :=
  by rw [size,tuples_card,Nat.cast_pow]

@[simp] lemma shift_nil : shift [] = 0 := by simp [shift]
@[simp] lemma shift_cons (e : ℕ) (w : List ℕ) : shift (e::w) = 2^e + shift w := by
  simp [shift]

lemma mem_tuples : w ∈ tuples L j ↔ w.length = j ∧ ∀ e ∈ w, 0 < e ∧ e ≤ L := by
  induction j generalizing w with
  | zero => simp [tuples]; aesop
  | succ j ih =>
    rw [tuples]
    constructor
    · intro h
      obtain ⟨⟨i,t⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hw⟩ := mem_product.mp hm
      obtain ⟨len,e⟩ := ih.mp hw
      have := mem_range.mp hi
      change ((1+i)::t).length = j+1 ∧ ∀ a ∈ (1+i)::t, 0 < a ∧ a ≤ L
      refine ⟨by simp [len],?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · omega
      exact e _ h
    rintro ⟨len,h⟩
    cases w with
    | nil => simp at len
    | cons i w =>
      have hi := h i List.mem_cons_self
      refine mem_image.mpr ⟨⟨i-1,w⟩,mem_product.mpr ⟨mem_range.mpr (by omega),
        ih.mpr ⟨by simpa using len,fun _ ht => h _ (List.mem_cons_of_mem _ ht)⟩⟩,?_⟩
      simp only [make, List.cons.injEq, and_true]
      omega

lemma tuples_mono (le : L ≤ B) (j : ℕ) : tuples L j ⊆ tuples B j := by
  intro w h
  obtain ⟨len,b⟩ := mem_tuples.mp h
  exact mem_tuples.mpr ⟨len,fun i hi => ⟨(b i hi).1,(b i hi).2.trans le⟩⟩

lemma size_shift (h : w ∈ tuples L j) :
    shift w ≤ j*2^L ∧ Even (shift w) := by
  induction j generalizing w with
  | zero => simp [tuples] at h;subst w;simp
  | succ j ih =>
    rw [tuples] at h
    obtain ⟨⟨i,t⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hw⟩ := mem_product.mp hm
    obtain ⟨bound,eo⟩ := ih hw
    have le := mem_range.mp hi
    change shift ((1+i)::t) ≤ _ ∧ Even (shift ((1+i)::t))
    rw [shift_cons,Nat.succ_mul,add_comm (j*2^L)]
    exact ⟨Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) bound,
      (even_two.pow_of_ne_zero (by omega)).add eo⟩

end
end Representation
