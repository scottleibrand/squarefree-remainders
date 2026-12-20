import FibrePrime

/-! A fully formalized sample. A direct lower bound counts squarefree integers in reduced classes with a small even modulus. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def line (X m a : ℕ) := (Ioc 0 X).filter (fun n => n ≡ a [MOD m])

lemma line_bounds (X a : ℕ) (mp : 0 < m) :
    X/(m:ℝ)-1 ≤ (line X m a).card ∧ (line X m a).card ≤ X/(m:ℝ)+1 := by
  have e : (line X m a).card = (WeightedGap.ap 1 X m a).card := by
    symm
    apply card_bij (fun i _ => 1+i)
    · intro i hi
      obtain ⟨h,f⟩ := mem_filter.mp hi
      have := mem_range.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
    · exact fun _ _ _ _ => Nat.add_left_cancel
    intro n hn
    obtain ⟨h,f⟩ := mem_filter.mp hn
    have := mem_Ioc.mp h
    exact ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show 1+(n-1)=n by omega]⟩,by omega⟩
  rw [e]
  exact WeightedGap.apBounds 1 X m a mp

lemma oneline (mp : 0 < m) (pp : 0 < p)
    (hx : A ⊆ line X m a) (co : a.Coprime m) (div : ∀ n ∈ A, p^2 ∣ n) :
    (A.card:ℝ) ≤ X/(m:ℝ)*wt p + 1 := by
  by_cases h : A.Nonempty
  · obtain ⟨n,hn⟩ := h
    have np := unit_mod (mem_filter.mp (hx hn)).2 co
    have d := (np.of_dvd_left (div n hn)).symm
    obtain ⟨b,u,v⟩ := Nat.chineseRemainder d a 0
    have sub : A ⊆ line X (m*p^2) b := by
      intro x h
      obtain ⟨r,e⟩ := mem_filter.mp (hx h)
      exact mem_filter.mpr ⟨r,(Nat.modEq_and_modEq_iff_modEq_mul d).mp
        ⟨e.trans u.symm,(Nat.modEq_zero_iff_dvd.mpr (div x h)).trans v.symm⟩⟩
    have l := (line_bounds X b (show 0 < m*p^2 by positivity)).2
    rw [Nat.cast_mul,Nat.cast_pow,div_mul_eq_div_div] at l
    rw [wt,one_div,← div_eq_mul_inv]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans l
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,wt]
  positivity

lemma discarded (mp : 0 < m) (dv : 36 ∣ m) (co : a.Coprime m)
    (hx : A ⊆ line X m a) (bad : ∀ n ∈ A, ¬Squarefree n) :
    (A.card:ℝ) ≤ X/(m:ℝ)*(1/2) + X.sqrt := by
  have u : ∀ n ∈ A, ∃ p ∈ Ioc 2 X.sqrt, p^2 ∣ n := by
    intro n hn
    obtain ⟨rng,eq⟩ := mem_filter.mp (hx hn)
    have h := bad n hn
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,pr,d⟩ := h
    have lo : 2 < p := by
      by_contra! miss
      have e := le_antisymm miss pr.two_le
      subst p
      have c := (unit_mod eq co).of_dvd_left (dvd_trans (dvd_mul_right ..) d)
      exact (Nat.prime_two.coprime_iff_not_dvd.mp c) (dvd_trans (by decide : 2 ∣ 36) dv)
    have hi : p ≤ X.sqrt := le_of_not_gt fun gt =>
      (Nat.sqrt_lt.mp gt).not_ge ((Nat.le_of_dvd (mem_Ioc.mp rng).1 d).trans (mem_Ioc.mp rng).2)
    exact ⟨p,mem_Ioc.mpr ⟨lo,hi⟩,by rw [sq];exact d⟩
  apply (union (Ioc 2 X.sqrt) (fun p n => p^2 ∣ n) (fun p => X/(m:ℝ)*wt p+1) u
    (fun p hp B sub v => oneline mp (by have := (mem_Ioc.mp hp).1;omega)
      (sub.trans hx) co v)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  apply add_le_add _ (by exact_mod_cast Nat.sub_le X.sqrt 2)
  have e := tail 2 X.sqrt (by decide)
  norm_num at e
  exact mul_le_mul_of_nonneg_left e (by positivity)

end
end ShiftGap.Price.Fibre
