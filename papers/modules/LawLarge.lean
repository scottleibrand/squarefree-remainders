import LawBands

/-! Sum over the two scales and up to three shifted offsets. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma select {τ : Type} (K : Finset τ) (g : ℕ → τ → Prop) (B : ℕ)
    (cover : ∀ n ∈ S, ∃ x ∈ K, g n x)
    (per : ∀ x ∈ K, ∀ V ⊆ S, (∀ n ∈ V, g n x) → V.card ≤ B) :
    S.card ≤ B*K.card := by
  rcases K.eq_empty_or_nonempty with e|h
  · have z : S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun n hn => by simpa [e] using cover n hn)
    simp [z]
  let _ : Nonempty τ := ⟨h.choose⟩
  choose! u hu ok using cover
  apply card_le_mul_card_image_of_maps_to hu
  intro x hx
  apply per x hx _ (filter_subset ..)
  intro n hn
  rw [← (mem_filter.mp hn).2]
  exact ok n (mem_filter.mp hn).1

lemma three (s : Deck k j R) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (h : ∀ n ∈ S, ∃ q r t, Trio k R z n a b c q r t) : S.card ≤ R^(423*k+9) := by
  let g (n : ℕ) (u : ℕ × ℕ) := ∃ q r t, Trio k R z n a b c q r t ∧ Levels k R u.1 u.2 q r t
  let K := range (286*k+1)
  apply (select (K ×ˢ K) g (R^(423*k+7)) _ _).trans
  · unfold K
    rw [card_product,card_range]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Deck_index s) (Deck_index s))).trans_eq
      (by rw [← sq,← pow_add])
  · intro n hn
    obtain ⟨q,r,t,v⟩ := h n hn
    have l := v.levels s
    have := l.ihi
    have := l.mhi
    exact ⟨(_, _),mem_product.mpr ⟨mem_range.mpr (by omega : Nat.log R t < 286*k+1),
      mem_range.mpr (by omega : Nat.log R (q*r) < 286*k+1)⟩,q,r,t,v,l⟩
  exact fun _ _ _ sub hit => band s (fun n hn => sz n (sub hn)) hit

def One (k R z n : ℕ) := ∃ a q, Row k R z n a q ∧ R^(423*k) < q
def Two (k R z n : ℕ) := ∃ a b q r, Duo k R z n a b q r
def Three (k R z n : ℕ) := ∃ a b c q r t, Trio k R z n a b c q r t

theorem large (s : Deck k j R) (vscale : z ≤ 709*k) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (obs : ∀ n ∈ S, Large k R z n) : S.card ≤ R^(423*k+32) := by
  let K := Icc 0 R
  have rp := s.pos
  have big := s.big
  have price : K.card ≤ R^2 := by unfold K;rw [Nat.card_Icc,Nat.sub_zero];nlinarith
  have ok {a n q} (u : Row k R z n a q) : a ∈ K :=
    mem_Icc.mpr ⟨Nat.zero_le _,u.coeff⟩
  let L := S.filter (One k R z)
  let M := S.filter (Two k R z)
  let U := S.filter (Three k R z)
  have sub : S ⊆ L ∪ M ∪ U := by
    intro n hn
    rcases obs n hn with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  have l : L.card ≤ R^(423*k+31) := by
    apply (select K (fun n a => ∃ q, Row k R z n a q ∧ R^(423*k) < q) (R^(286*k)) _ _).trans
    · apply (Nat.mul_le_mul_left _ price).trans
      rw [← pow_add];exact Nat.pow_le_pow_right rp (by omega)
    · intro n hn
      obtain ⟨a,q,u,v⟩ := (mem_filter.mp hn).2
      exact ⟨a,ok u,q,u,v⟩
    exact fun _ _ _ h => single s (fun n hn => sz n (mem_filter.mp (h hn)).1)
  have m : M.card ≤ R^(423*k+31) := by
    apply (select (K ×ˢ K) (fun n x => ∃ q r, Duo k R z n x.1 x.2 q r)
      (R^(423*k+27)) _ _).trans
    · rw [card_product]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul price price)).trans_eq (by simp only [← pow_add])
    · intro n hn
      obtain ⟨a,b,q,r,u⟩ := (mem_filter.mp hn).2
      exact ⟨(a,b),mem_product.mpr ⟨ok u.first,ok u.second⟩,q,r,u⟩
    exact fun _ _ _ h => pair s vscale (fun n hn => sz n (mem_filter.mp (h hn)).1)
  have u : U.card ≤ R^(423*k+31) := by
    apply (select (K ×ˢ K ×ˢ K) (fun n x => ∃ q r t, Trio k R z n x.1 x.2.1 x.2.2 q r t)
      (R^(423*k+9)) _ _).trans
    · rw [card_product,card_product]
      apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul price (Nat.mul_le_mul price price))).trans
      simp only [← pow_add];exact Nat.pow_le_pow_right rp (by omega)
    · intro n hn
      obtain ⟨a,b,c,q,r,t,u⟩ := (mem_filter.mp hn).2
      exact ⟨(a,b,c),mem_product.mpr ⟨ok u.first,mem_product.mpr ⟨ok u.second,ok u.third⟩⟩,q,r,t,u⟩
    exact fun _ _ _ h => three s (fun n hn => sz n (mem_filter.mp (h hn)).1)
  apply ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add l m)) u))).trans
  rw [pow_succ' R (423*k+31)]
  have t := Nat.mul_le_mul_right (R^(423*k+31)) (by omega : 3 ≤ R)
  omega

end
end PairBound.Law
