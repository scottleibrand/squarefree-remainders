import OddRunRestrict
import OddRunWidth
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Find a missed point whose parity discards at least one even row. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {ι : Type*} {S : Finset ι} {m b₀ : ι → ℕ} {w : ℕ}

lemma alternate (miss : avoids S m b₀ w) (even : ∃ i ∈ S, 2 ∣ m i) :
    ∃ y, avoids S m b₀ y ∧ ∃ i ∈ S, 2 ∣ m i ∧ b₀ i%2 ≠ y%2 := by
  by_cases e : ∃ i ∈ S, 2 ∣ m i ∧ b₀ i%2 ≠ w%2
  · exact ⟨w,miss,e⟩
  have agree (i) (hi : i ∈ S) (h : 2 ∣ m i) : b₀ i%2 = w%2 := by
    by_contra v; exact e ⟨i,hi,h,v⟩
  let O := S.filter fun i => ¬2 ∣ m i
  let c := ∏ i ∈ O, m i
  have odd : ¬2 ∣ c := by
    intro d
    obtain ⟨i,hi,t⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff m).mp d
    exact (mem_filter.mp hi).2 t
  have ne : w%2 ≠ (w+c)%2 := by omega
  refine ⟨w+c,?_,?_⟩
  · intro i hi h
    by_cases dv : 2 ∣ m i
    · exact ne ((agree i hi dv).symm.trans ((h.of_dvd dv).symm))
    have div : m i ∣ c := dvd_prod_of_mem m (show i ∈ O from mem_filter.mpr ⟨hi,dv⟩)
    have eq : w+c ≡ w [MOD m i] := by
      simpa using Nat.ModEq.add_left w (Nat.modEq_zero_iff_dvd.mpr div)
    exact miss i hi (eq.symm.trans h)
  obtain ⟨i,hi,dv⟩ := even
  exact ⟨i,hi,dv, by rwa [agree i hi dv]⟩

lemma drops {i : ι} (mem : i ∈ S) (dv : 2 ∣ m i) (ne : b₀ i%2 ≠ w%2) :
    i ∉ retained S m b₀ 2 (w%2) ∧ (retained S m b₀ 2 (w%2)).card < S.card := by
  have out : i ∉ retained S m b₀ 2 (w%2) := by
    intro h
    exact ne ((retained_phase h dv).trans (Nat.mod_mod ..))
  exact ⟨out,card_lt_card ⟨retained_sub ..,fun e => out (e mem)⟩⟩

def levels (S : Finset ι) (m : ι → ℕ) (a : ℕ) : Prop :=
  ∃ j, j+(S.filter fun i => 2^(j+1) ∣ m i).card ≤ a

lemma down (h : levels S m (a+1)) {i : ι} (mem : i ∈ S) (dv : 2 ∣ m i)
    (ne : b₀ i%2 ≠ w%2) :
    levels (retained S m b₀ 2 (w%2)) (fun i => reducePeriod 2 (m i)) a := by
  let T := retained S m b₀ 2 (w%2)
  have sub : T ⊆ S := retained_sub ..
  obtain ⟨j,cost⟩ := h
  cases j with
  | zero =>
    refine ⟨0,?_⟩
    have inc : (T.filter fun k => 2^(0+1) ∣ reducePeriod 2 (m k)) ⊂
        S.filter fun k => 2^(0+1) ∣ m k := by
      constructor
      · intro k hk
        obtain ⟨h,t⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨sub h,dvd_trans t (reduce_divides ..)⟩
      intro l
      exact (drops mem dv ne).1
        (mem_filter.mp (l (mem_filter.mpr ⟨mem, by simpa using dv⟩))).1
    have b := card_lt_card inc
    change 0+(T.filter fun k => 2^(0+1) ∣ reducePeriod 2 (m k)).card ≤ a
    omega
  | succ j =>
    refine ⟨j,?_⟩
    have inc : (T.filter fun k => 2^(j+1) ∣ reducePeriod 2 (m k)) ⊆
        S.filter fun k => 2^(j+1+1) ∣ m k := by
      intro k hk
      obtain ⟨h,t⟩ := mem_filter.mp hk
      have two : 2 ∣ m k := dvd_trans (dvd_pow_self _ (by omega : j+1 ≠ 0))
        (dvd_trans t (reduce_divides ..))
      apply mem_filter.mpr
      refine ⟨sub h,?_⟩
      rw [reducePeriod,ite_eq_left two] at t
      rw [pow_succ',← Nat.mul_div_cancel' two]
      exact Nat.mul_dvd_mul_left _ t
    have e := card_le_card inc
    change j+(T.filter fun k => 2^(j+1) ∣ reducePeriod 2 (m k)).card ≤ a
    omega

#print axioms alternate
#print axioms down
end OddRun
