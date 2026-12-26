import CoverFraction

/-! A finite averaging argument controls the reciprocal-order tail whenever
the infimum of the surviving fractions is positive. -/
namespace ShiftGap.Envelope
open Finset Real Rankin
noncomputable section
open scoped Classical

variable {s t : Finset ℕ} {q : ℕ}

theorem extend (hs : Good s) (pr : Allowed q) (ne : q ∉ s) (n r : ℕ) :
    ∃ m, m ≡ n [MOD modulus s] ∧ Hit q m r := by
  have cop : (q^2).Coprime (modulus s) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have d : q ≠ p := by rintro rfl;contradiction
    exact ((Nat.coprime_primes pr.1 (hs p hp).1).mpr d).pow 2 2
  obtain ⟨m,hm,hn⟩ := Nat.chineseRemainder cop (2^r) n
  exact ⟨m,hn,hm.symm⟩

lemma popular (I : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ r ∈ range d, (I.card:ℝ)*(1/d) ≤
      ((I.filter (fun i => (1+i)%d=r)).card:ℝ) := by
  apply exists_le_of_sum_le ⟨0,mem_range.mpr hd⟩
  have sm := sum_fiberwise_of_maps_to (s:=I) (t:=range d) (g:=fun i => (1+i)%d)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hd)) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at sm
  rw [sum_const,card_range,nsmul_eq_mul,sm]
  exact le_of_eq (by field_simp)

theorem improve (hs : Good s) (pr : Allowed q) (ne : q ∉ s) (n : ℕ) :
    ∃ m, fraction (insert q s) m + fraction s n * density q ≤ fraction s n := by
  let d := period q
  let N := d*cycle s
  let I := left s n N
  have dp : 0 < d := (finOrder pr).orderOf_pos
  have np : 0 < N := Nat.mul_pos dp (cycle_pos hs)
  obtain ⟨r,hr,big⟩ := popular I dp
  obtain ⟨m,he,hit⟩ := extend hs pr ne n r
  let A := left (insert q s) m N
  let H := I.filter (fun i => (1+i)%d=r)
  have sub : A ⊆ I := by
    intro i hi
    change i ∈ left s n N
    rw [← same_left he]
    obtain ⟨le,test⟩ := left_mem.mp hi
    exact left_mem.mpr ⟨le,fun p hp => test p (mem_insert_of_mem hp)⟩
  have dis : Disjoint A H := by
    rw [disjoint_left]
    intro i ha hh
    have eq : 1+i ≡ r [MOD period q] :=
      (show (1+i)%d=r from (mem_filter.mp hh).2).trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
    exact (left_mem.mp ha).2 q (mem_insert_self ..)
      (Nat.ModEq.trans ((periodic pr).mpr eq) hit)
  have small : (A.card:ℝ) + H.card ≤ I.card := by
    exact_mod_cast (card_union_of_disjoint dis).symm.trans_le
      (card_le_card (union_subset sub (filter_subset ..)))
  refine ⟨m,?_⟩
  have eq : cycle (insert q s) = N := prod_insert ne
  have a : (N:ℝ)*fraction (insert q s) m = A.card := by
    rw [fraction,eq,mul_div_cancel₀ _ (by positivity)]
    rfl
  have b : (N:ℝ)*fraction s n = I.card := (whole hs n d).symm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [mul_add,← mul_assoc,a,b]
  exact (add_le_add le_rfl big).trans small

theorem budget (hs : Good s) (ht : Good t) (dis : Disjoint s t) (n : ℕ) :
    θ + θ*(∑ q ∈ t, density q) ≤ fraction s n := by
  induction t using Finset.induction_on generalizing s n with
  | empty => simpa using lower hs n
  | @insert p t ne ih =>
    have hp := ht p (mem_insert_self ..)
    have ns : p ∉ s := fun h => disjoint_left.mp dis h (mem_insert_self ..)
    obtain ⟨m,better⟩ := improve hs hp ns n
    have valid : Good (insert p s) := by
      intro q hq
      rcases mem_insert.mp hq with eq|old
      · exact eq ▸ hp
      exact hs q old
    have nd : Disjoint (insert p s) t := by
      rw [disjoint_left]
      intro q hq hit
      rcases mem_insert.mp hq with eq|old
      · exact ne (eq ▸ hit)
      exact disjoint_left.mp dis old (mem_insert_of_mem hit)
    have recurs := ih valid (fun q hq => ht q (mem_insert_of_mem hq)) nd m
    rw [sum_insert ne]
    have dh : 0 ≤ density p := by unfold density;positivity
    linarith [mul_le_mul_of_nonneg_right (lower hs n) dh]

theorem small_tail (pos : 0 < θ) {δ : ℝ} (small : 0 < δ) :
    ∃ s, Good s ∧ ∀ t, Good t → Disjoint s t → (∑ q ∈ t, density q) ≤ δ := by
  obtain ⟨s,n,hs,low⟩ := choose (lt_add_of_pos_right θ (mul_pos pos small))
  refine ⟨s,hs,fun t ht dis => ?_⟩
  apply le_of_mul_le_mul_left _ pos
  linarith [budget hs ht dis n]

theorem mass_bound (ht : Good t) :
    θ*(∑ q ∈ t, density q) ≤ 1 := by
  have hs : Good ∅ := by simp [Good]
  have le := budget hs ht (by simp) 0
  linarith [frac_le hs 0,nonneg]

end
end ShiftGap.Envelope
