import StefCountOrder

/- Arithmetic endpoint for three distinct divisors. The von Mangoldt
double count and prime supply adapt the pair proof in StefIntegers,
StefAttach and StefSupply. No density estimate is assumed here. -/
namespace TripleCount
open Finset ArithmeticFunction Real
def Sparse (A : ℝ) (n : ℕ) : Prop :=
  ∀ d e f : ℕ, d ∣ n → e ∣ n → f ∣ n → d < e → e < f → A * d ≤ f

theorem hereditary {A : ℝ} {n m : ℕ} (h : Sparse A n) (hm : m ∣ n) : Sparse A m :=
  fun d e f hd he hf => h d e f (dvd_trans hd hm) (dvd_trans he hm) (dvd_trans hf hm)

noncomputable def exceptions (A : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (Sparse A)

theorem mem {n N : ℕ} {A : ℝ} :
    n ∈ exceptions A N ↔ (0 < n ∧ n ≤ N) ∧ Sparse A n := by
  classical
  simp [exceptions]

/-- The integer transfer, including the prime powers and Chebyshev's constant. -/
theorem mass (N : ℕ) (A : ℝ) :
    ∑ n ∈ exceptions A N, log (n:ℝ) ≤
      (Real.log 4+4)*N * ∑ m ∈ exceptions A N, (1:ℝ)/m := by
  classical
  let S := exceptions A N
  let D := S.sigma Nat.divisors
  let T := S.sigma (fun m => Ioc 0 ⌊(N:ℝ)/m⌋₊)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 / z.2,z.2⟩
  have back : ∀ z ∈ D, (f z).1 * (f z).2 = z.1 := by
    intro z hz
    exact Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn f D := by
    rintro ⟨n,d⟩ hn ⟨m,e⟩ hm h
    have h1 := back _ hn
    rw [h, back _ hm] at h1
    have h2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    change d = e at h2
    change m = n at h1
    subst m; subst e; rfl
  have sub : D.image f ⊆ T := by
    intro y hy
    obtain ⟨⟨n,d⟩,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hd⟩ := mem_sigma.mp hz
    obtain ⟨⟨hp,hN⟩,hs⟩ := mem.mp hn
    have dd := (Nat.mem_divisors.mp hd).1
    have pd := Nat.pos_of_dvd_of_pos dd hp
    have pm := Nat.div_pos (Nat.le_of_dvd hp dd) pd
    have dn := Nat.div_mul_cancel dd
    apply mem_sigma.mpr
    refine ⟨mem.mpr ⟨⟨pm, (Nat.div_le_self n d).trans hN⟩, hereditary hs ⟨d,dn.symm⟩⟩, ?_⟩
    apply mem_Ioc.mpr
    refine ⟨pd, Nat.le_floor ?_⟩
    change (d:ℝ) ≤ N / ((n/d : ℕ) : ℝ)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (dn.le.trans hN)
  calc
    _ = ∑ z ∈ D, (vonMangoldt z.2 : ℝ) := by
      unfold D S
      rw [sum_sigma]
      simp only [vonMangoldt_sum]
    _ = ∑ z ∈ D.image f, (vonMangoldt z.2 : ℝ) := by rw [sum_image inj]
    _ ≤ ∑ z ∈ T, (vonMangoldt z.2 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ m ∈ S, Chebyshev.psi ((N:ℝ)/m) := by unfold T; rw [sum_sigma]; rfl
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      refine (Chebyshev.psi_le_const_mul_self (show 0 ≤ (N:ℝ)/m by positivity)).trans ?_
      exact le_of_eq (by ring)

/-- No square-root cutoff. Charge log(N/n) directly to N/n. -/
theorem transfer (N : ℕ) (A : ℝ) :
    (exceptions A N).card * Real.log (N:ℝ) ≤
    (Real.log 4+5)*N * ∑ m ∈ exceptions A N, (1:ℝ)/m := by
  classical
  let S := exceptions A N
  have cost : ∑ n ∈ S, (Real.log (N:ℝ) - Real.log (n:ℝ)) ≤
      (N:ℝ) * ∑ n ∈ S, (1:ℝ)/n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨⟨hp,hl⟩,_⟩ := mem.mp hn
    have hp' : 0 < N := hp.trans_le hl
    rw [← Real.log_div (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)/n by positivity)
    rw [← mul_div_assoc, mul_one]
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at cost
  unfold S at cost
  linarith [mass N A]

/-- A separated prime gives two copies. A triple straddling the
copies has endpoints too far apart, irrespective of the middle one. -/
theorem attach {A : ℝ} {p m : ℕ} (ha : 1 < A) (hp : p.Prime)
    (hm : 0 < m) (h : Sparse A m) (far : A*m ≤ p) :
    Sparse A (p*m) := by
  intro d e f hd he hf de ef
  have pd := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp.pos hm)
  have pm : m < p := by
    have : (m:ℝ) < p := lt_of_lt_of_le (by nlinarith [show (0:ℝ)<m by positivity]) far
    exact_mod_cast this
  have small : ∀ z : ℕ, z ∣ p*m → 0 < z → z < p → z ∣ m := by
    intro z hz pos lt
    rcases StefCount.split hp hz with k|⟨a,_,rfl⟩
    · exact k
    · exact False.elim (lt.not_ge (Nat.le_of_dvd pos (dvd_mul_right p a)))
  have large : ∀ z : ℕ, z ∣ p*m → m < z → ∃ b, b ∣ m ∧ z = p*b := by
    intro z hz lt
    exact (StefCount.split hp hz).resolve_left fun k => lt.not_ge (Nat.le_of_dvd hm k)
  by_cases fm : f ≤ m
  · exact h d e f (small d hd pd (by omega)) (small e he (by omega) (by omega))
      (small f hf (by omega) (by omega)) de ef
  obtain ⟨c,hc,rfl⟩ := large f hf (by omega)
  by_cases dm : d ≤ m
  · have fp := Nat.le_of_dvd (pd.trans (de.trans ef)) (dvd_mul_right p c)
    exact (mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ m by exact_mod_cast dm)
      (by linarith : 0 ≤ A)).trans (far.trans (by exact_mod_cast fp))
  obtain ⟨a,ha',rfl⟩ := large d hd (by omega)
  obtain ⟨b,hb,rfl⟩ := large e he (by omega)
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a b c ha' hb hc ((Nat.mul_lt_mul_left hp.pos).mp de)
    ((Nat.mul_lt_mul_left hp.pos).mp ef)) (by positivity)

open StefCount (unique candidates enough)
theorem lower {A : ℝ} (N : ℕ) (S : Finset ℕ) (P : ℕ → Finset ℕ)
    (ha : 1 < A) (base : ∀ m ∈ S, 0 < m ∧ Sparse A m)
    (good : ∀ m ∈ S, ∀ p ∈ P m, p.Prime ∧ A*m ≤ p ∧ p*m ≤ N) :
    ∑ m ∈ S, (P m).card ≤ (exceptions A N).card := by
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.2*z.1
  have spec : ∀ z ∈ S.sigma P, 0 < z.1 ∧ z.2.Prime ∧ z.1 < z.2 ∧
      f z ∈ exceptions A N := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sigma.mp hz
    obtain ⟨hm,hs⟩ := base _ h1
    obtain ⟨hp,far,hN⟩ := good _ h1 _ h2
    have hlt : (z.1:ℝ) < z.2 := lt_of_lt_of_le
      (by nlinarith [show (0:ℝ)<z.1 by positivity]) far
    exact ⟨hm,hp,by exact_mod_cast hlt,mem.mpr ⟨⟨Nat.mul_pos hp.pos hm,hN⟩,attach ha hp hm hs far⟩⟩
  have inj : Set.InjOn f (S.sigma P) := by
    rintro ⟨m,p⟩ hx ⟨n,q⟩ hy he
    obtain ⟨hm,hp,h1,_⟩ := spec _ hx
    obtain ⟨hn,hq,h2,_⟩ := spec _ hy
    obtain ⟨a,b⟩ := unique hp hq hm hn h1 h2 he
    change m=n at a
    change p=q at b
    subst m; subst p; rfl
  rw [← card_sigma, ← card_image_iff.mpr inj]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (spec x hx).2.2.2

theorem produce {A : ℝ} {N : ℕ} (ha : 1 < A) (S : Finset ℕ)
    (base : ∀ m ∈ S, 0 < m ∧ Sparse A m)
    (big : ∀ m ∈ S, 128 ≤ (N:ℝ)/m)
    (small : ∀ m ∈ S, A*m * Real.log N ≤ (N:ℝ)/m/4) :
    (N:ℝ)/4 * (∑ m ∈ S, (1:ℝ)/m) ≤ (exceptions A N).card * Real.log N := by
  have count := lower N S (candidates A N) ha base (by
    intro m hm p hp
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hn,hprime⟩ := Nat.mem_primesLE.mp hp1
    have mp := (base m hm).1
    refine ⟨hprime,le_of_not_ge (fun h => hp2 (mem_Ioc.mpr ⟨hprime.pos,Nat.le_floor h⟩)),?_⟩
    have h := (Nat.le_floor_iff (by positivity)).mp hn
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mp h)
  have hn : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have c : (∑ m ∈ S, ((candidates A N m).card:ℝ)) ≤ (exceptions A N).card := by
    exact_mod_cast count
  apply le_trans _ (mul_le_mul_of_nonneg_right c hn)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro m hm
  rw [show (N:ℝ)/4*(1/m) = (N:ℝ)/m/4 by ring]
  exact enough ha (base m hm).1 (big m hm) (small m hm)

end TripleCount
#print axioms TripleCount.transfer
#print axioms TripleCount.attach
#print axioms TripleCount.produce
