import FarErdos

/-! The smallest product of distinct odd primes whose squares can block the first L tests. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

def covers (L : ℕ) (s : Finset ℕ) := Envelope.Good s ∧ ∃ n, ∀ i < L, Blocks s n (1+i)

lemma possible (L : ℕ) : ∃ d, ∃ s, covers L s ∧ P s = d := by
  obtain ⟨s,good,_,h⟩ := min_spec L
  exact ⟨P s,s,⟨good,h⟩,rfl⟩

def least (L : ℕ) := Nat.find (possible L)
theorem spec (L : ℕ) : ∃ s, covers L s ∧ P s = least L := Nat.find_spec (possible L)

lemma bound (h : covers L s) : least L ≤ P s :=
  Nat.find_min' _ ⟨s,h,rfl⟩

lemma pos (L : ℕ) : 0 < least L := by
  obtain ⟨s,h,e⟩ := spec L
  rw [← e]
  exact prod_pos (fun q hq => (h.1 q hq).1.pos)

lemma mono (h : L ≤ B) : least L ≤ least B := by
  obtain ⟨s,⟨pr,n,v⟩,e⟩ := spec B
  exact (bound (s:=s) ⟨pr,n,fun i hi => v i (hi.trans_le h)⟩).trans_eq e

lemma never (L n : ℕ) : ¬Rankin.cheap Rankin.powers L (least L) n := by
  rintro ⟨s,hs,low,u⟩
  exact low.not_ge (bound ⟨hs,n,u⟩)

lemma progression (L : ℕ) :
    ∃ a : ℕ, ∀ n : ℕ, n ≡ a [MOD 4*(least L)^2] →
    n%4 = 1 ∧ ∀ i < L, 2^(1+i) < n → ¬Squarefree (n-2^(1+i)) := by
  obtain ⟨s,⟨pr,b,v⟩,e⟩ := spec L
  have two : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (pr q hq)).pow_right _)
  have cop : Nat.Coprime 4 (modulus s) := two.pow_left 2
  obtain ⟨a,ha,hm⟩ := Nat.chineseRemainder cop 1 b
  refine ⟨a,?_⟩
  intro n hn
  rw [← e,← mod_eq] at hn
  obtain ⟨u,w⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr hn
  refine ⟨u.trans ha,fun i hi lt free => ?_⟩
  obtain ⟨p,hp,hit⟩ := v i hi
  have div : p^2 ∣ modulus s := dvd_prod_of_mem (fun q => q^2) hp
  have eq := Nat.ModEq.trans hit ((w.trans hm).symm.of_dvd div)
  exact Nat.squarefree_iff_prime_squarefree.mp free p (pr p hp).1
    (by rw [← pow_two];exact (Nat.modEq_iff_dvd' lt.le).mp eq)

theorem lower (L : ℕ) : 1 / (2*(least L:ℝ)^2) ≤ α L := by
  obtain ⟨s,⟨pr,b,v⟩,e⟩ := spec L
  have cop : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (pr q hq)).pow_right _)
  obtain ⟨a,ha,hm⟩ := Nat.chineseRemainder cop 1 b
  let n := a%D s
  have eq : n ≡ a [MOD D s] := Nat.mod_modEq ..
  obtain ⟨u,w⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr eq
  have odd := Nat.odd_iff.mpr (show n%2=1 from u.trans ha)
  have hit : thru L s n := by
    refine ⟨odd,fun i hi => ?_⟩
    obtain ⟨p,hp,h⟩ := v i hi
    have div : p^2 ∣ modulus s := dvd_prod_of_mem (fun q => q^2) hp
    exact ⟨p,hp,Nat.ModEq.trans h ((w.trans hm).symm.of_dvd div)⟩
  have big : 1 ≤ (sample L s).card := card_pos.mpr ⟨n,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨odd.pos,(Nat.mod_lt _ (D_pos pr)).le⟩,hit⟩⟩
  have de : (D s:ℝ) = 2*(least L:ℝ)^2 := by rw [D,mod_eq,e];push_cast;rfl
  rw [← de]
  exact (div_le_div_of_nonneg_right (show (1:ℝ) ≤ (sample L s).card by exact_mod_cast big)
    (Nat.cast_nonneg (D s))).trans (rate_le L pr)

end
end ShiftGap.Price
