import LawBin

/-! Charge each pair by the product qr and a divisor of that product.
This avoids a third family of size intervals. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma Deck_cap (s : Deck k j R) : tauCap (R^(709*k)) R := by
  obtain ⟨u,e,h⟩ := s.setup
  exact fun d dp dx => h.tau d dp (dx.trans (Nat.pow_le_pow_right s.pos (by omega)))

lemma Deck_index (s : Deck k j R) : 286*k+1 ≤ R := by
  obtain ⟨u,e,h⟩ := s.setup
  have := h.index_bound
  omega

lemma band (s : Deck k j R) (sz : ∀ n ∈ S, n ≤ R^(709*k))
    (u : ∀ n ∈ S, ∃ q r t, Trio k R z n a b c q r t ∧ Levels k R i m q r t) :
    S.card ≤ R^(423*k+7) := by
  rcases S.eq_empty_or_nonempty with empty|⟨g,hg⟩
  · simp [empty]
  choose! x y v obs lev using u
  have big := s.big
  have rp := s.pos
  have kp := s.kp
  let U := R^span k i m
  let key n := (x n*y n,v n/U)
  obtain ⟨il,ih,ml,mh,_⟩ := lev g hg
  have maps (n) (hn : n ∈ S) : key n ∈ Icc 1 (R^(m+1)) ×ˢ range (R^(i+1)/U+1) := by
    have w := obs n hn
    exact mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos w.first.prime.pos w.second.prime.pos,(lev n hn).qhi⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (lev n hn).thi))⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^3) ?_).trans
  · have up : R^(i+1)/U ≤ R^(i+1-span k i m) := by
      apply Nat.div_le_of_le_mul
      unfold U
      rw [← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    have cap : R^(i+1)/U+1 ≤ R^(i+1-span k i m+1) := by
      rw [pow_succ' R (i+1-span k i m)]
      have t := Nat.mul_le_mul_right (R^(i+1-span k i m)) (show 2 ≤ R by omega)
      have p : 0 < R^(i+1-span k i m) := by positivity
      omega
    rw [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by unfold span;omega)
  rintro ⟨d,l⟩ hd
  let T := S.filter fun n => key n = (d,l)
  have sub : T ⊆ S := filter_subset ..
  have on (n) (hn : n ∈ T) : x n*y n = d ∧ v n/U = l := Prod.mk.inj (mem_filter.mp hn).2
  have dm := mem_Icc.mp (mem_product.mp hd).1
  have di (n) (hn : n ∈ T) : x n ∈ d.divisors := Nat.mem_divisors.mpr
    ⟨⟨y n,(on n hn).1.symm⟩,by omega⟩
  apply (card_le_mul_card_image_of_maps_to di (bill 13 R) ?_).trans
  · have cap := Deck_cap s d (by omega) (dm.2.trans (Nat.pow_le_pow_right rp (by omega)))
    have u : bill 13 R ≤ R^2 := by
      rw [bill,show (13+2)^2*(2*R) = 450*R by ring,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul u cap).trans_eq (pow_succ R 2).symm
  intro q hq
  let V := T.filter fun n => x n = q
  have vt : V ⊆ T := filter_subset ..
  have eq (n) (hn : n ∈ V) : x n = q ∧ y n = d/q := by
    have e : x n = q := (mem_filter.mp hn).2
    refine ⟨e,?_⟩
    rw [← e,← (on n (vt hn)).1,Nat.mul_div_cancel_left _ (obs n (sub (vt hn))).first.prime.pos]
  apply bin s (z:=z) (q:=q) (r:=d/q) (a:=a) (b:=b) (c:=c) (i:=i) (m:=m) (l:=l) (v:=v)
    (fun n hn => sz n (sub (vt hn))) _ _ (fun n hn => (on n (vt hn)).2)
  · intro n hn
    rw [← (eq n hn).2,← (eq n hn).1]
    exact obs n (sub (vt hn))
  intro n hn
  rw [← (eq n hn).2,← (eq n hn).1]
  exact lev n (sub (vt hn))

end
end PairBound.Law
