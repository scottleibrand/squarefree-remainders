import TripleTransfer
import StefBoxes

namespace TripleCount
open Real Finset
open StefPrime (eps telescope Valid)
noncomputable section

lemma restrict {S T : Finset ℕ} {f : ℕ → ℝ} {w : ℝ} (h : Free w S f) (sub : T ⊆ S) :
    Free w T f := fun _ a _ b _ c => h _ (a.trans sub) _ (b.trans sub) _ (c.trans sub)

/-- Charge the first log interval once for each of at most two primes.
No global bound on the number of prime factors is required. -/
lemma sumEps {d : ℝ} (hd : 0 < d) (S : Finset ℕ)
    (gap : Free d S (fun i => log i)) (y : ℝ) (h : d ≤ y)
    (lo : ∀ p ∈ S, y ≤ log p) : ∑ p ∈ S, eps p ≤ 4/(d*y) := by
  classical
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    have py := hd.trans_le h
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty];positivity
    let z := S.inf' ne (fun i => log i)
    have yz : y ≤ z := le_inf' _ _ lo
    let B := S.filter fun i : ℕ => log i < z+d
    have data (i : ℕ) (hi : i ∈ B) : i ∈ S ∧ z ≤ log i ∧ log i < z+d :=
      ⟨(mem_filter.mp hi).1,inf'_le _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    obtain ⟨a,ha,e⟩ := exists_mem_eq_inf' ne (fun i => log i)
    have za : z = log a := e
    have ma : a ∈ B := mem_filter.mpr ⟨ha,by linarith⟩
    have cb : B.card ≤ 2 := by
      have one : (B.erase a).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨ia,ib⟩ := mem_erase.mp hi
        obtain ⟨ja,jb⟩ := mem_erase.mp hj
        by_contra ij
        obtain ⟨si,li,ui⟩ := data i ib
        obtain ⟨sj,lj,uj⟩ := data j jb
        have bad := gap {a} (singleton_subset_iff.mpr ha) {i} (singleton_subset_iff.mpr si)
          {j} (singleton_subset_iff.mpr sj) (by simp [ia.symm]) (by simp [ja.symm]) (by simp [ij])
        simp only [sum_singleton, le_abs] at bad
        rcases bad with (r|r)|(r|r)|(r|r) <;> linarith
      rw [card_erase_of_mem ma] at one
      omega
    have pz := py.trans_le yz
    have small : ∑ i ∈ B, eps i ≤ 2*(1/z^2) := by
      calc
        _ ≤ ∑ _i ∈ B, 1/z^2 := by
          apply sum_le_sum
          intro i hi
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pz.le (data i hi).2.1 2)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cb) (by positivity)
    have sub : S \ B ⊂ S := ⟨sdiff_subset,fun k => (mem_sdiff.mp (k ha)).2 ma⟩
    have rest := ih _ sub (restrict gap sub.1) (z+d) (by linarith) (by
      intro i hi
      obtain ⟨is,ib⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun lt => ib (mem_filter.mpr ⟨is,lt⟩))
    rw [← sum_sdiff (show B ⊆ S from filter_subset _ _)]
    have mono := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (mul_pos hd py) (mul_le_mul_of_nonneg_left yz hd.le)
    have aux := telescope hd (h.trans yz)
    simp only [div_eq_mul_inv] at aux mono small rest ⊢
    linarith only [aux,mono,small,rest]

lemma safeBox {d : ℝ} {S : Finset ℕ} (gap : Free d S fun i => log i)
    (pr : ∀ p ∈ S, Valid p) (small : ∑ p ∈ S, eps p ≤ d/16)
    (f : ℕ → ℝ) (hf : ∀ p ∈ S, f p ∈ Set.Ioc (StefPrime.left p) (StefPrime.right p)) :
    Free (d/2) S f := by
  have err : ∑ p ∈ S, |log p-f p| ≤ d/4 := by
    apply (sum_le_sum (fun p hp => (pr p hp).error _ (hf p hp))).trans
    rw [← mul_sum]
    linarith
  have h := perturb gap err
  rwa [show d-2*(d/4)=d/2 by ring] at h
end
end TripleCount
#print axioms TripleCount.sumEps
#print axioms TripleCount.safeBox
