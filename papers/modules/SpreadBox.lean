import SpreadPlan

/-! Use disjoint blocks of positive exponents. Decreasing order makes
each representation canonical and the preliminary shifts inexpensive. -/
namespace Spread.Binary
open Finset Real Filter ShiftGap
open scoped Classical
noncomputable section
variable {L j : ℕ} {w : List ℕ}

def value (w : List ℕ) := (w.map (fun i => 2^i)).sum
def bit (L j i : ℕ) := j*L+1+i
def pack (L j : ℕ) (v : ℕ × List ℕ) := bit L j v.1 :: v.2
def box (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j+1 => ((range L) ×ˢ box L j).image (pack L j)

lemma pack_inj (L j : ℕ) : Function.Injective (pack L j) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simpa [pack,bit] using h

lemma box_sum (L j : ℕ) (g : List ℕ → ℝ) :
    ∑ w ∈ box L (j+1), g w = ∑ i ∈ range L, ∑ w ∈ box L j, g (bit L j i :: w) := by
  rw [box,sum_image (pack_inj L j).injOn,sum_product]
  rfl

lemma box_card (L j : ℕ) : (box L j).card = L^j := by
  induction j with
  | zero => simp [box]
  | succ j ih => rw [box,card_image_of_injOn (pack_inj L j).injOn,card_product,card_range,
      ih,pow_succ']

lemma box_size (L j : ℕ) : size (box L j) = (L:ℝ)^j := by rw [size,box_card,Nat.cast_pow]

@[simp] theorem value_nil : value [] = 0 := by simp [value]
@[simp] theorem value_cons (e : ℕ) (w : List ℕ) : value (e::w) = 2^e + value w := by
  simp [value]

lemma bit_le {i : ℕ} (h : i < L) (j : ℕ) :
    j*L+1 ≤ bit L j i ∧ bit L j i ≤ (j+1)*L := by
  rw [bit,Nat.succ_mul]
  omega

theorem box_spec (h : w ∈ box L j) :
    w.length = j ∧ w.Pairwise (· > ·) ∧ (∀ e ∈ w, 0 < e ∧ e ≤ j*L) ∧
      value w < 2^(j*L+1) ∧ Even (value w) := by
  induction j generalizing w with
  | zero =>
    simp only [box,mem_singleton] at h
    subst w
    simp
  | succ j ih =>
    rw [box] at h
    obtain ⟨⟨i,v⟩,pair,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hv⟩ := mem_product.mp pair
    obtain ⟨len,dec,old,sm,eo⟩ := ih hv
    obtain ⟨lo,up⟩ := bit_le (mem_range.mp hi) j
    let e := bit L j i
    have ep : 0 < e := lt_of_lt_of_le (Nat.succ_pos _) lo
    change (e::v).length = _ ∧ _
    refine ⟨by simp [len],List.pairwise_cons.mpr ⟨fun t ht =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (old t ht).2) lo,dec⟩,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|inV
      · exact ⟨ep,up⟩
      exact ⟨(old t inV).1,(old t inV).2.trans ((Nat.le_succ _).trans (lo.trans up))⟩
    · change value (e::v) < _
      rw [value_cons]
      have le : value v < 2^e := sm.trans_le (Nat.pow_le_pow_right (by decide) lo)
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ up))
      change 2^e + value v < 2^(e+1)
      rw [pow_succ]
      omega
    change Even (value (e::v))
    rw [value_cons]
    exact (even_two.pow_of_ne_zero ep.ne').add eo

end
end Spread.Binary
