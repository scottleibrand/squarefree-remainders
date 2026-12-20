import LinkModel

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

open Price
def hits (c L : ℕ) := (Ioc (2^L) (2^(L+1))).filter (Fibre.target Squarefree c)

lemma sound (hc : c.Coprime 36) (yes : admissible c L (emit 2 (A c L) (primes T) n))
    (lo : 2^L < n) (hi : n ≤ 2^(L+1)) (nt : n ≤ T) :
    Fibre.target Squarefree c n := by
  obtain ⟨a,b,f,g⟩ := yes
  have eq : n ≡ c [MOD 36] := by
    have m2 := (member (p:=2) (P:=primes T) (n:=n)
      (show c%4 ∈ pad c L by simp [pad])).mp
    have m3 := (member (p:=3) (P:=primes T) (n:=n)
      (show c%9 ∈ pad c L by simp [pad])).mp
    rw [show (2:ℕ)^2 = 4 by decide,Nat.mod_mod] at m2
    rw [show (3:ℕ)^2 = 9 by decide,Nat.mod_mod] at m3
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 9)).mp
      ⟨(m2 a).2.symm.trans (Nat.mod_mod ..),(m3 b).2.symm.trans (Nat.mod_mod ..)⟩
  have odd := Nat.coprime_two_left.mp
    ((unit_mod eq hc).of_dvd_right (show 2 ∣ 36 by decide)).symm
  refine ⟨?_,eq,odd,?_⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp dv
    rw [← pow_two] at dv
    have v := (dvd_pow_self p (by decide : 2 ≠ 0)).trans dv
    have lt : 2 < p := lt_of_le_of_ne hp.two_le (by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr v))
    apply f
    exact ⟨p,lt,(member (pad0 c L)).mpr ⟨covers le_rfl p hp
      ((Nat.le_of_dvd (by omega) v).trans nt),(Nat.modEq_iff_dvd' (Nat.zero_le n)).mpr
        (by simpa using dv)⟩⟩
  intro e le clean
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (le.trans_le hi)
  obtain ⟨p,_,hit⟩ := g e (by omega)
  obtain ⟨hp,hv⟩ := (member (inpad c (show e ≤ L by omega))).mp hit
  exact Nat.squarefree_iff_prime_squarefree.mp clean p (primes_ok T p hp)
    (by rw [← pow_two];exact (Nat.modEq_iff_dvd' le.le).mp hv)

lemma count_le (hc : c.Coprime 36) (xt : 2^(L+1) ≤ T) :
    total 2 (A c L) (primes T) (2^L+1) (range (2^L)) (pay c L) ≤ ((hits c L).card:ℝ) := by
  let good (i : ℕ) := admissible c L (emit 2 (A c L) (primes T) (2^L+1+i))
  change (∑ i ∈ range (2^L), if good i then (1:ℝ) else 0) ≤ _
  rw [sum_boole]
  norm_cast
  apply card_le_card_of_injOn (fun i => 2^L+1+i)
  · intro i h
    obtain ⟨r,y⟩ := mem_filter.mp h
    have m := mem_range.mp r
    have a : (2:ℕ)^(L+1) = 2^L+2^L := by rw [pow_succ',two_mul]
    change 2^L+1+i ∈ hits c L
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,sound hc y (by omega) (by omega) (by omega)⟩
  exact fun _ _ _ _ v => Nat.add_left_cancel v

lemma cap (lp : 3 ≤ L) (a : ℕ) (ha : a ∈ pad c L) : a ≤ 2^L := by
  have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lp
  simp only [pad,mem_insert] at ha
  rcases ha with rfl|rfl|rfl|h
  all_goals first | omega | exact legal (by omega) h

lemma small {γ : ℝ} (gp : 1 < γ) (lp : 3 ≤ L) (lx : 2^L ≤ X) :
    ((pad c L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ)^γ := by
  have h := Nat.le_log_of_pow_le (by decide) lx
  have m : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
  have a : (pad c L).card ≤ 3*Nat.log 2 X := by
    unfold pad
    have := card_insert_le (c%9) (insert (c%4) (insert 1 (cuts L)))
    have := card_insert_le (c%4) (insert 1 (cuts L))
    have := card_insert_le 1 (cuts L)
    have := number L
    omega
  exact le_trans (by exact_mod_cast a : ((pad c L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ))
    (mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le m gp.le))
      (by norm_num))

end
end PairBound.Law.Link
