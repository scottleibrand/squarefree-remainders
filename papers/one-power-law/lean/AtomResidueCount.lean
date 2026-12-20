import AtomAllLimit

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A full prime period is unnecessary for bounding the tail.
Each active residue can cost at most 2X/p² when p² ≤ X. -/

variable {F G : ℕ → Prop}

def excess (X : ℕ) (F G : ℕ → Prop) := (Ioc 0 X).filter fun n => F n ∧ ¬ G n

lemma freq_excess (X : ℕ) (F G : ℕ → Prop) :
    Branch.freq X F ≤ Branch.freq X G + size (excess X F G)/X := by
  unfold Branch.freq Branch.count size
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have sub : (Ioc 0 X).filter F ⊆ (Ioc 0 X).filter G ∪ excess X F G := by
    intro n hn
    obtain ⟨h,f⟩ := mem_filter.mp hn
    by_cases g : G n
    · exact mem_union_left _ (mem_filter.mpr ⟨h,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,f,g⟩)
  exact (card_le_card sub).trans (card_union_le ..)

lemma residue_count (mp : 0 < M) (mx : M ≤ X) (S : Finset ℕ) :
    size ((Ioc 0 X).filter (fun n => n%M ∈ S)) ≤ 2*X*(size S/M) := by
  have sub : ((Ioc 0 X).filter (fun n => n%M ∈ S)).card ≤
      (S ×ˢ range (X/M+1)).card := by
    apply card_le_card_of_injOn (fun n => (n%M,n/M))
    · intro n hn
      obtain ⟨h,u⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨u,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp h).2))⟩
    intro x _ y _ eq
    have a : x%M = y%M := congrArg Prod.fst eq
    have b : x/M = y/M := congrArg Prod.snd eq
    have e := Nat.mod_add_div x M
    rw [a,b,Nat.mod_add_div] at e
    exact e.symm
  have hi := Nat.cast_le (α:=ℝ) |>.mpr sub
  rw [card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hi
  have u : 1 ≤ (X:ℝ)/M := (one_le_div (by positivity)).mpr (by exact_mod_cast mx)
  refine hi.trans ?_
  unfold size
  have le : ((X/M:ℕ):ℝ) + 1 ≤ 2*((X:ℝ)/M) := by
    linarith only [u,(Nat.cast_div_le (m:=X) (n:=M) (α:=ℝ))]
  exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (S.card:ℝ))).trans_eq
    (by ring)

lemma early_loss (h : ∀ n ∈ excess X F G, n ≤ N) :
    Branch.freq X F ≤ Branch.freq X G + N/(X:ℝ) := by
  have sub : excess X F G ⊆ Ioc 0 N := fun n hn =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,h n hn⟩
  have b := size_mono sub
  simp only [size,Nat.card_Ioc,Nat.sub_zero] at b
  exact (freq_excess X F G).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right b (by positivity)))

end
end LocalLaw
