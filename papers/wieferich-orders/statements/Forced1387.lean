import ProjectedRows

/-! Necessary conditions on the incomplete 390-digit Cunningham entry. -/
namespace FuturePair.Order73
open ShiftGap Orders Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def target : ℕ := (2^1387 - 1) / ((2^19-1)*(2^73-1))

theorem supplies {p : ℕ} (h : eligible p 1387) :
    p^2 ∣ target ∧ p ≡ 1 [MOD 2774] := by
  have factor : (2^1387-1:ℕ) = ((2^19-1)*(2^73-1))*target := by decide +kernel
  have dv := Reverse.square h.1 (dvd_of_eq h.2.2.2)
  rw [factor] at dv
  have cop : p.Coprime ((2^19-1)*(2^73-1)) :=
    Nat.coprime_mul_iff_right.mpr ⟨removeEarlier h (by decide) (by decide),
      removeEarlier h (by decide) (by decide)⟩
  refine ⟨(cop.pow_left 2).dvd_of_dvd_mul_left dv,?_⟩
  have order := ord_dvd h.1
  rw [← Spread.Binary.period_eq ⟨h.1,h.2.1⟩,h.2.2.2] at order
  have hi := h.1.2
  obtain ⟨k,hk⟩ := h.1.1.odd_of_ne_two (by omega)
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 1387) (by omega) order

theorem remainder {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 1387) :
    ∃ h : ℕ, target = modulus s * h ∧ h ≡ 1 [MOD 2774] ∧ h ≡ 7 [MOD 8] := by
  have dv : modulus s ∣ target :=
    Nat.modEq_zero_iff_dvd.mp (sameClass (fun p hp => (rows p hp).1)
      (fun p hp => Nat.modEq_zero_iff_dvd.mpr (supplies (rows p hp)).1))
  obtain ⟨h,e⟩ := dv
  have one := Reverse.prodOne s (fun p hp => (supplies (rows p hp)).2)
  have eight : modulus s ≡ 1 [MOD 8] := by
    have aux (T : Finset ℕ) (sub : T ⊆ s) : modulus T ≡ 1 [MOD 8] := by
      induction T using Finset.induction_on with
      | empty => simp [modulus,Nat.ModEq]
      | @insert p t ht ih =>
        have hp := sub (mem_insert_self p t)
        have sq : p^2 ≡ 1 [MOD 8] := by
          have a := (rows p hp).1
          have ge := a.2
          obtain ⟨k,hk⟩ := a.1.odd_of_ne_two (by omega)
          have pp : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
          change p^2 % 8 = 1%8
          rw [pow_two,Nat.mul_mod]
          rcases pp with r|r|r|r <;> rw [r]
        have tail := ih (fun q hq => sub (mem_insert_of_mem hq))
        unfold modulus at *
        rw [prod_insert ht]
        simpa using sq.mul tail
    exact aux s (by exact fun _ hx => hx)
  refine ⟨h,e,?_,?_⟩
  · have u := one.mul_right h
    rw [← e,one_mul] at u
    exact u.symm.trans (by decide +kernel : target ≡ 1 [MOD 2774])
  · have u := eight.mul_right h
    rw [← e,one_mul] at u
    exact u.symm.trans (by decide +kernel : target ≡ 7 [MOD 8])

theorem small {s : Finset ℕ} {n B : ℕ} (rows : ∀ p ∈ s, eligible p 1387)
    (count : n ≤ s.card) (pos : 0 < B)
    (tooBig : target < (B^2)^n) : ∃ p ∈ s, p < B := by
  by_contra! h
  obtain ⟨k,eq,_,_⟩ := remainder rows
  have dv : modulus s ∣ target := ⟨k,eq⟩
  have lb : (B^2)^s.card ≤ modulus s := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => Nat.pow_le_pow_left (h p hp) _
  exact (not_le_of_gt tooBig) (((Nat.pow_le_pow_right (by positivity) count).trans lb).trans
    (Nat.le_of_dvd (by decide +kernel) dv))

theorem thresholdA {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 1387) (c : 11 ≤ s.card) :
    ∃ p ∈ s, p < 2^59 := small rows c (by decide) (by decide +kernel)

theorem thresholdB {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 1387) (c : 9 ≤ s.card) :
    ∃ p ∈ s, p < 2^72 := small rows c (by decide) (by decide +kernel)

#print axioms supplies
#print axioms remainder
#print axioms thresholdA
#print axioms thresholdB
end FuturePair.Order73

namespace FuturePair.Order73
open ShiftGap Orders Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The residual must be large, even if it is composite. -/
theorem residualSize {h : ℕ} (dv : h ∣ target)
    (one : h ≡ 1 [MOD 2774]) (seven : h ≡ 7 [MOD 8]) : 2^20 ≤ h := by
  have a : h ≡ 2775 [MOD 1387] := (one.of_dvd (by decide : 1387 ∣ 2774)).trans (by decide)
  have b : h ≡ 2775 [MOD 8] := seven.trans (by decide)
  have e : h % 11096 = 2775 := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 1387 8)).mp ⟨a,b⟩
  have test : ∀ i ∈ range 95, ¬ 2775 + 11096*i ∣ target := by decide +kernel
  by_contra! small
  have no := test (h/11096) (mem_range.mpr (by omega))
  rw [← e,Nat.mod_add_div] at no
  exact no dv

theorem pair {s : Finset ℕ} {L A B n : ℕ}
    (rows : ∀ p ∈ s, eligible p 1387) (base : ∀ p ∈ s, L ≤ p)
    (count : n+1 ≤ s.card) (pa : 0<A) (pb : 0<B)
    (one : target < (A^2)^(n+1)*2^20)
    (two : target < L^2*(B^2)^n*2^20) :
    ∃ p ∈ s, p < A ∧ ∃ q ∈ s, q ≠ p ∧ q < B := by
  obtain ⟨h,eq,a,b⟩ := remainder rows
  have hi := residualSize (show h ∣ target from ⟨_,eq.trans (Nat.mul_comm _ _)⟩) a b
  have lower (T : Finset ℕ) (m K : ℕ) (pos : 0<K) (c : m ≤ T.card) (all : ∀ p ∈ T, K ≤ p) :
      (K^2)^m ≤ modulus T := by
    apply (Nat.pow_le_pow_right (by positivity : 0<K^2) c).trans
    rw [← prod_const]
    exact prod_le_prod fun p hp => Nat.pow_le_pow_left (all p hp) _
  obtain ⟨p,hp,lo⟩ : ∃ p ∈ s, p<A := by
    by_contra! hn
    exact (not_le_of_gt one) ((Nat.mul_le_mul (lower s _ _ pa count hn) hi).trans_eq eq.symm)
  refine ⟨p,hp,lo,?_⟩
  by_contra! hn
  have large := lower (s.erase p) n B pb (by rw [card_erase_of_mem hp];omega)
    (fun q hq => hn q (mem_erase.mp hq).2 (mem_erase.mp hq).1)
  have factor : p^2 * modulus (s.erase p) = modulus s := mul_prod_erase s (fun x => x^2) hp
  have low := (Nat.mul_le_mul (Nat.pow_le_pow_left (base p hp) 2) large).trans_eq factor
  exact (not_le_of_gt two) ((Nat.mul_le_mul low hi).trans_eq eq.symm)

theorem pairA {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 1387) (count : 11 ≤ s.card) :
    ∃ p ∈ s, p < 2^58 ∧ ∃ q ∈ s, q ≠ p ∧ q < 2^59 :=
  pair (n:=10) rows (fun p hp => (rows p hp).2.2.1) count (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem pairB {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 1387)
    (base : ∀ p ∈ s, 2^64 ≤ p) (count : 9 ≤ s.card) :
    ∃ p ∈ s, p < 2^71 ∧ ∃ q ∈ s, q ≠ p ∧ q < 2^72 :=
  pair (n:=8) rows base count (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms residualSize
#print axioms pairA
#print axioms pairB
end FuturePair.Order73
