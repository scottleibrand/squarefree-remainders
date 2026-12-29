import DeltaLocal
import DeltaEuler

/-! A finite Euler majorant for the reciprocal sum. The product includes
every exponent vector that can occur up to x, also when p = x. -/
noncomputable section
open Real Finset ArithmeticFunction
namespace DeltaOrder

lemma factors {n x : ℕ} (hn : 0 < n) (hnx : n ≤ x) :
    ∏ p ∈ x.primesLE, p ^ n.factorization p = n := by
  have sub : n.primeFactors ⊆ x.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hnx,
      Nat.prime_of_mem_primeFactors hp⟩
  refine Eq.trans (prod_subset sub ?_).symm (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  intro p hp hno
  have : ¬p ∣ n := fun h => hno
    (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,h,hn.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd this,pow_zero]

variable {f : ArithmeticFunction ℝ}

lemma reciprocal_prod (hf : Admissible f) {n x : ℕ} (hn : 0 < n) (hnx : n ≤ x) :
    ∏ p ∈ x.primesLE, localTerm f p (n.factorization p) = f n / (n:ℝ) := by
  have eq := factors hn hnx
  have mul := hf.mult.map_prod (fun p => p ^ n.factorization p) x.primesLE
  have hcop : (↑x.primesLE : Set ℕ).Pairwise (Function.onFun Nat.Coprime
      (fun p => p ^ n.factorization p)) := by
    intro p hp q hq hne
    exact (((Nat.coprime_primes (Nat.mem_primesLE.mp hp).2
      (Nat.mem_primesLE.mp hq).2).mpr hne).pow_left _).pow_right _
  have h := mul hcop
  rw [eq] at h
  simp only [localTerm,prod_div_distrib,← h,← Nat.cast_pow,← Nat.cast_prod,eq]

lemma euler_majorant (hf : Admissible f) (x : ℕ) :
    (∑ n ∈ Icc 1 x, f n / (n:ℝ)) ≤
    ∏ p ∈ x.primesLE, ∑ k ∈ range (x+2), localTerm f p k := by
  rw [prod_sum]
  let e := fun (n p : ℕ) (_ : p ∈ x.primesLE) => n.factorization p
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
  · intro m hm n hn h
    obtain ⟨hm₀,hmx⟩ := mem_Icc.mp hm
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hn
    refine Eq.trans (factors hm₀ hmx).symm (Eq.trans ?_ (factors hn₀ hnx))
    exact prod_congr rfl fun p hp => congrArg (fun k => p^k)
      (congrArg (fun a => a p hp) h)
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hn
    refine mem_pi.mpr fun p _ => mem_range.mpr ?_
    exact (Nat.factorization_lt p (by omega : n ≠ 0)).trans_le (by omega)
  · intro n hn
    obtain ⟨hn₀,hnx⟩ := mem_Icc.mp hn
    dsimp only [e]
    rw [prod_attach x.primesLE (fun p => localTerm f p (n.factorization p)),reciprocal_prod hf hn₀ hnx]
  · exact fun _ _ _ => prod_nonneg fun _ _ => local_nn hf _ _

theorem reciprocal_bound (hf : Admissible f) (x : ℕ) :
    (∑ n ∈ Icc 1 x, f n / (n:ℝ)) ≤
      exp ((∑ p ∈ x.primesLE, f p / (p:ℝ)) + 72) := by
  refine (euler_majorant hf x).trans ?_
  have h := prod_le_prod₀ (s:=x.primesLE)
    (fun p _ => sum_nonneg (s:=range (x+2)) (fun k _ => local_nn hf p k))
    (fun p hp => local_upper hf (Nat.mem_primesLE.mp hp).2 x)
  rw [← Real.exp_sum, sum_add_distrib, ← mul_sum] at h
  refine h.trans (exp_le_exp.mpr (add_le_add le_rfl ?_))
  have hh : x.primesLE = (x+1).primesBelow := by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesBelow,Nat.lt_succ_iff]
  rw [hh]
  linarith [inv_sq (x+1)]

#print axioms reciprocal_bound
end DeltaOrder
