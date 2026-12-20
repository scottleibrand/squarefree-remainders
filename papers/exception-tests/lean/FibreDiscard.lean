import FibreSigns
import FibreQuarter

/-! Use small prime squares directly. For a large prime square, group the integers by their complementary factors. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma small_sq (mp : 0 < m) (co : a.Coprime m)
    (hx : A ⊆ line X m a)
    (hit : ∀ n ∈ A, ∃ p ∈ Ioc 2 B, p^2 ∣ n) :
    (A.card:ℝ) ≤ X/(m:ℝ)*(1/2) + B := by
  apply (union (Ioc 2 B) (fun p n => p^2 ∣ n) (fun p => X/(m:ℝ)*wt p+1) hit
    (fun p hp S sub v => oneline mp (by have := (mem_Ioc.mp hp).1;omega)
      (sub.trans hx) co v)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  apply add_le_add _ (by exact_mod_cast Nat.sub_le B 2)
  have e := tail 2 B (by decide)
  norm_num at e
  exact mul_le_mul_of_nonneg_left e (by positivity)

lemma large_sq (mp : 0 < m) (hX : X.sqrt ≤ 8*m) (co : a.Coprime m)
    (hx : A ⊆ line X m a) (b : X ≤ B^3)
    (hit : ∀ n ∈ A, ∃ p > B, p^2 ∣ n) :
    (A.card:ℝ) ≤ B*(17*m.divisors.card : ℝ) := by
  have pr (n) (hn : n ∈ A) :
      ∃ k ∈ Ioc 0 B, ∃ p, 0 < p ∧ p ≤ X.sqrt ∧ n = k*p^2 := by
    obtain ⟨p,hi,k,rfl⟩ := hit n hn
    obtain ⟨lo,le⟩ := mem_Ioc.mp (mem_filter.mp (hx hn)).1
    have u : p^2 ≤ X := (Nat.le_of_dvd lo (dvd_mul_right ..)).trans le
    have kp : 0 < k := Nat.pos_of_mul_pos_left lo
    have g : k ≤ B := by
      by_contra! z
      have s : B^2*B < p^2*k := Nat.mul_lt_mul_of_lt_of_lt
        (Nat.pow_lt_pow_left hi (by decide)) z
      rw [← pow_succ] at s
      exact s.not_ge (le.trans b)
    exact ⟨k,mem_Ioc.mpr ⟨kp,g⟩,p,by omega,Nat.le_sqrt.mpr (by rwa [← sq]),mul_comm ..⟩
  have e : (B:ℝ)*(17*m.divisors.card) =
      ∑ _ ∈ Ioc 0 B, (17*(m.divisors.card:ℝ)) := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  rw [e]
  apply union (Ioc 0 B) (fun k n => ∃ p, 0 < p ∧ p ≤ X.sqrt ∧ n = k*p^2) _ pr
  intro k _ S sub ok
  let R := (Ioc 0 X.sqrt).filter fun p => k*p^2 ≡ a [MOD m]
  have ss : S ⊆ R.image (fun p => k*p^2) := by
    intro n hn
    obtain ⟨p,l,h,rfl⟩ := ok n hn
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,h⟩,(mem_filter.mp (hx (sub hn))).2⟩,rfl⟩
  apply (Nat.cast_le.mpr ((card_le_card ss).trans card_image_le)).trans
  exact root_count (k:=k) mp hX co (fun _ h => mem_Ioc.mp (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)

theorem square_third (mp : 0 < m) (dv : 36 ∣ m) (co : a.Coprime m)
    (bp : 0 < B) (b : X ≤ B^3) (cap : 76*m*B*m.divisors.card ≤ X) :
    (X:ℝ)/(4*m) ≤ (drawn Squarefree X m a).card := by
  rcases le_or_gt X.sqrt (8*m) with hX|hX
  · let A := (line X m a).filter fun n => ¬Squarefree n
    let f := fun n => ∃ p ∈ Ioc 2 B, p^2 ∣ n
    have d := small_sq mp co (A:=A.filter f) (X:=X) (B:=B)
      ((filter_subset ..).trans (filter_subset ..)) (fun _ h => (mem_filter.mp h).2)
    have l : ((A.filter fun n => ¬f n).card:ℝ) ≤ B*(17*(m.divisors.card:ℝ)) := by
      apply large_sq mp hX co ((filter_subset ..).trans (filter_subset ..)) b
      intro n hn
      obtain ⟨h,miss⟩ := mem_filter.mp hn
      obtain ⟨r,bad⟩ := mem_filter.mp h
      rw [Nat.squarefree_iff_prime_squarefree] at bad
      push Not at bad
      obtain ⟨p,pp,g⟩ := bad
      have e : p^2 ∣ n := by rwa [sq]
      refine ⟨p,?_,e⟩
      by_contra! le
      have big : 2 < p := by
        by_contra! no
        have eq := le_antisymm no pp.two_le
        subst p
        have z := (unit_mod (mem_filter.mp r).2 co).of_dvd_left (dvd_trans (dvd_mul_right ..) g)
        exact (Nat.prime_two.coprime_iff_not_dvd.mp z) (dvd_trans (by decide : 2 ∣ 36) dv)
      exact miss ⟨p,mem_Ioc.mpr ⟨big,le⟩,e⟩
    have w : ((A.filter f).card:ℝ)+(A.filter fun n => ¬f n).card = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=A) f
    have eq : ((line X m a).filter Squarefree) = drawn Squarefree X m a := by
      ext n
      simp only [line,drawn,mem_filter]
      tauto
    have v : ((drawn Squarefree X m a).card:ℝ) + A.card = (line X m a).card := by
      rw [← eq]
      exact_mod_cast card_filter_add_card_filter_not (s:=line X m a) Squarefree
    have low := (line_bounds X a mp).1
    have one : 1 ≤ (m.divisors.card:ℝ) := by
      exact_mod_cast card_pos.mpr ⟨m,Nat.mem_divisors.mpr ⟨dvd_refl m,mp.ne'⟩⟩
    have lim : 19*(B:ℝ)*m.divisors.card ≤ X/(4*(m:ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [show 19*(B:ℝ)*m.divisors.card*(4*m) = 76*m*B*m.divisors.card by ring]
      exact_mod_cast cap
    rw [mul_comm (4:ℝ),div_mul_eq_div_div] at lim ⊢
    nlinarith only [lim,w,v,d,l,low,show 1 ≤ (B:ℝ) by exact_mod_cast bp,one]
  exact fourth mp dv co (four_bound (by rw [sq];exact Nat.le_sqrt.mp hX.le) mp)

end
end ShiftGap.Price.Fibre
