import PowerStatement
import PowerSimultaneous

namespace PowerStatement
open PowerCounts Real Representation
open scoped Classical
noncomputable section

def identify (k n : ℕ) : {w : List ℕ // admissible k n w} ≃ ↥(choices k n) :=
  Equiv.subtypeEquivRight (fun _ => choice.symm)

theorem card (k n : ℕ) : U k n = count k n := by
  rw [U,Nat.card_congr (identify k n),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem sparse : sparseLaw := by
  intro η ep
  obtain ⟨K,kp,ρ,rp,h⟩ := growing η ep
  refine ⟨K,kp,min ρ 1,by positivity,min_le_right ..,negligible_mono h ?_⟩
  rintro n ⟨k,hk,le,bad⟩
  rw [card] at bad
  exact ⟨k,hk,le.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
    (Nat.cast_nonneg _)),bad⟩

theorem abundant : plenty := by
  obtain ⟨K,kp,ρ,rp,ru,h⟩ := sparse (4/π^2) (by positivity)
  refine ⟨K,kp,ρ,rp,ru,negligible_mono h ?_⟩
  rintro n ⟨k,hk,le,bad⟩
  have kh : k ≤ H n := by
    exact_mod_cast le.trans (mul_le_of_le_one_left (by positivity) ru)
  have dh : d k n ≤ H n := by unfold d; split <;> omega
  have den : 0 < ((H n).choose (d k n):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos dh)
  have lt := (div_lt_iff₀ den).mpr bad
  refine ⟨k,hk,le,?_⟩
  have eq : (8:ℝ)/π^2 = 4/π^2+4/π^2 := by ring
  exact lt_of_lt_of_le (by linarith only [lt,eq]) (neg_le_abs _)

theorem approximation : law := by
  obtain ⟨K,kp,per,_⟩ := distribution
  obtain ⟨J,jp,err⟩ := uniform_counts
  refine ⟨max K J,lt_of_lt_of_le kp (le_max_left ..),profile,?_,?_,?_⟩
  · intro η ep
    obtain ⟨B,h⟩ := per η ep
    refine ⟨4*modulus B,mul_pos (by decide) (modulus_pos B),
      finiteProfile B (modulus B).totient,fun k hk n hn =>
        ⟨period hn ..,h B le_rfl _ (common_cycle _) k ((le_max_left ..).trans hk) n hn⟩⟩
  · intro η ep
    obtain ⟨L,_,good⟩ := many η ep
    exact ⟨L,fun k hk => (good k hk).1⟩
  intro η ep
  refine negligible_mono (err η ep) ?_
  rintro n ⟨k,le,bad⟩
  rw [card] at bad
  exact ⟨k,(le_max_right ..).trans le,bad⟩

theorem result : conclusion := by
  refine ⟨fun k n => Finite.of_injective _ (identify k n).injective,?_,sparse,abundant,approximation⟩
  intro m odd k
  simp only [card,count_twice odd,count_shift odd,and_self]

#print axioms result
end
end PowerStatement
