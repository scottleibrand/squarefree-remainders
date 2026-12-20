import FibreBase

/-! Shifting the exponent window by one through six steps makes the obstruction at 3 compatible with any prescribed reduced class. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound Law.Far
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma turn (hc : c.Coprime 36) (n : ℕ) :
    ∃ i < 6, n.Coprime 9 → 2^(1+i)*c ≡ n [MOD 9] := by
  have table : ∀ a b : Fin 9, a.val.Coprime 9 → b.val.Coprime 9 →
      ∃ t : Fin 6, 2^(1+t.val)*a.val ≡ b.val [MOD 9] := by decide +kernel
  by_cases ok : n.Coprime 9
  · have g : c%9 ≡ c [MOD 9] := Nat.mod_mod ..
    have h : n%9 ≡ n [MOD 9] := Nat.mod_mod ..
    obtain ⟨t,ht⟩ := table ⟨c%9,Nat.mod_lt _ (by decide)⟩ ⟨n%9,Nat.mod_lt _ (by decide)⟩
      (unit_mod g (hc.of_dvd_right (by decide))) (unit_mod h ok)
    exact ⟨t.val,t.isLt,fun _ => (g.symm.mul_left _).trans (ht.trans h)⟩
  exact ⟨0,by decide,fun e => (ok e).elim⟩

lemma divide (hp : 0 < m) (u : a.Coprime m) (n : ℕ) :
    ∃ b : ℕ, a*b ≡ n [MOD m] := by
  have h := Nat.ModEq.pow_totient u
  have p := Nat.totient_pos.mpr hp
  have eq : a*a^(m.totient-1) ≡ 1 [MOD m] := by
    rw [← pow_succ',Nat.sub_add_cancel p]
    exact h
  exact ⟨a^(m.totient-1)*n,by rw [← mul_assoc];simpa using eq.mul_right n⟩

lemma align (hs : permitted s) (i n c : ℕ) :
    ∃ a < M s, a ≡ c [MOD 36] ∧ 2^i*a ≡ n [MOD modulus s] := by
  have two : Nat.Coprime 2 (modulus s) :=
    Nat.Coprime.prod_right (fun q hq => (coprime_two (hs.1 q hq)).pow_right _)
  obtain ⟨v,hv⟩ := divide (mod_pos hs.1) (two.pow_left i) n
  have cop := relatively hs
  let a := Nat.chineseRemainder cop c v
  exact ⟨a.val,Nat.chineseRemainder_lt_mul cop _ _ (by decide) (mod_pos hs.1).ne',
    a.property.1,(a.property.2.mul_left _).trans hv⟩

lemma pull (hs : permitted s) (a9 : a ≡ c [MOD 36])
    (at9 : n.Coprime 9 → 2^(1+i)*c ≡ n [MOD 9])
    (eq : 2^(1+i)*a ≡ n [MOD modulus s])
    (hp : p ∈ insert 3 s) (hit : Hit p n (1+i+j)) : Hit p a j := by
  have pr : Allowed p := by
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨Nat.prime_three,by decide⟩
    exact hs.1 p h
  have cop := ((coprime_two pr).pow_left (1+i)).pow_right 2
  have h : 2^(1+i)*a ≡ n [MOD p^2] := by
    rcases mem_insert.mp hp with rfl|u
    · have z := unit_mod (Nat.ModEq.symm hit) ((coprime_two pr).pow (1+i+j) 2)
      exact ((a9.of_dvd (by decide : 9 ∣ 36)).mul_left _).trans (at9 z)
    exact eq.of_dvd (dvd_prod_of_mem (fun q => q^2) u)
  unfold Hit at *
  rw [pow_add] at hit
  exact Nat.ModEq.cancel_left_of_coprime cop.symm (hit.trans h.symm)

end
end ShiftGap.Price.Fibre
