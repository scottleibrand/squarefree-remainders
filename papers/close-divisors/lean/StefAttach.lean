import StefIntegers
open Finset
namespace StefCount
theorem split {p d m : ℕ} (hp : p.Prime) (hd : d ∣ p*m) :
    d ∣ m ∨ ∃ a, a ∣ m ∧ d = p*a := by
  obtain ⟨k,h⟩ := hd
  have : p ∣ d*k := ⟨m,h.symm⟩
  rcases hp.dvd_mul.mp this with hd|hk
  · obtain ⟨a,rfl⟩ := hd
    rw [mul_assoc] at h
    exact Or.inr ⟨a, ⟨k, Nat.mul_left_cancel hp.pos h⟩,rfl⟩
  · obtain ⟨a,rfl⟩ := hk
    rw [mul_left_comm] at h
    exact Or.inl ⟨a, Nat.mul_left_cancel hp.pos h⟩

theorem attach {A : ℝ} {p m : ℕ} (ha : 1 < A) (hp : p.Prime)
    (hm : 0 < m) (h : Sparse A m) (far : A*m ≤ p) :
    Sparse A (p*m) := by
  intro d e hd he hlt
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hp.pos hm)
  have pm : m < p := by
    have : (m:ℝ) < p := lt_of_lt_of_le (by nlinarith [show (0:ℝ)<m by positivity]) far
    exact_mod_cast this
  rcases split hp hd with h1|⟨a,h1,rfl⟩ <;> rcases split hp he with h2|⟨b,h2,rfl⟩
  · exact h d e h1 h2 hlt
  · have hd' : (d:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h1
    have he' : (p:ℝ) ≤ ↑(p*b) := by
      exact_mod_cast Nat.le_of_dvd (pos.trans hlt) (dvd_mul_right p b)
    exact (mul_le_mul_of_nonneg_left hd' (by linarith)).trans (far.trans he')
  · have h3 := Nat.le_of_dvd pos (dvd_mul_right p a)
    exact False.elim ((not_lt_of_ge (Nat.le_of_dvd hm h2)) (pm.trans (h3.trans_lt hlt)))
  · have h3 := h a b h1 h2 ((Nat.mul_lt_mul_left hp.pos).mp hlt)
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Unique representation by a prime larger than its cofactor. -/
theorem unique {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : 0 < m) (hn : 0 < n) (h1 : m < p) (h2 : n < q)
    (eq : p*m=q*n) : m=n ∧ p=q := by
  have hd : p ∣ q*n := ⟨m,eq.symm⟩
  have he : q ∣ p*m := ⟨n,eq⟩
  have pq : p=q := by
    rcases hp.dvd_mul.mp hd with a | a
    · exact ((Nat.dvd_prime hq).mp a).resolve_left hp.ne_one
    rcases hq.dvd_mul.mp he with b|b
    · exact (((Nat.dvd_prime hp).mp b).resolve_left hq.ne_one).symm
    have := Nat.le_of_dvd hn a
    have := Nat.le_of_dvd hm b
    omega
  subst q
  exact ⟨Nat.mul_left_cancel hp.pos eq,rfl⟩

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
end StefCount
#print axioms StefCount.split
#print axioms StefCount.attach
#print axioms StefCount.unique
#print axioms StefCount.lower
