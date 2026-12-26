import HoleLimit

/-! Two incompatible demands in the r=73 layer. Numeric factors here are
    just integers. Neither large primality tests nor table completeness
    are assumptions of these lemmas. -/
namespace FuturePair.Order73
open ShiftGap Orders Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def eligible (p d : ℕ) := Allowed p ∧ W p ∧ 2^52 ≤ p ∧ period p = d

theorem removeEarlier {p d j : ℕ} (hp : eligible p d) (jp : 0 < j) (jl : j < d) :
    p.Coprime (2^j-1) := by
  apply hp.1.1.coprime_iff_not_dvd.mpr
  intro h
  have dv : ord p ∣ j := ord_iff.mpr
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr h).symm
  rw [← Spread.Binary.period_eq ⟨hp.1,hp.2.1⟩,hp.2.2.2] at dv
  exact (not_le_of_gt jl) (Nat.le_of_dvd jp dv)

theorem split {p a b : ℕ} (pp : p.Prime) (cop : a.Coprime b) (dv : p^2 ∣ a*b) :
    p^2 ∣ a ∨ p^2 ∣ b := by
  by_cases h : p ∣ a
  · exact .inl (((cop.of_dvd_left h).pow_left 2).dvd_of_dvd_mul_right dv)
  exact .inr (((pp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left dv)

theorem prune {p d a b : ℕ} (hp : eligible p d) (cop : a.Coprime b)
    (lo : 0 < a) (hi : a < (2^52)^2) (dv : p^2 ∣ a*b) : p^2 ∣ b :=
  (split hp.1.1 cop dv).resolve_left (fun e => (not_le_of_gt hi)
    ((Nat.pow_le_pow_left hp.2.2.1 2).trans (Nat.le_of_dvd lo e)))

theorem space {s : Finset ℕ} {N d k : ℕ}
    (rows : ∀ p ∈ s, eligible p d ∧ p^2 ∣ N)
    (pos : 0 < N) (low : N < ((2^52)^2)^k) : s.card < k := by
  have dv : modulus s ∣ N := Nat.modEq_zero_iff_dvd.mp
    (sameClass (fun p h => (rows p h).1.1)
      (fun p h => Nat.modEq_zero_iff_dvd.mpr (rows p h).2))
  have bound : ((2^52)^2)^s.card ≤ modulus s := by
    rw [← prod_const]
    exact prod_le_prod fun p h => Nat.pow_le_pow_left (rows p h).1.2.2.1 _
  by_contra! le
  exact (not_le_of_gt low) ((Nat.pow_le_pow_right (by decide) le).trans
    (bound.trans (Nat.le_of_dvd pos dv)))

def A : ℕ := 6133*136949*38780813*58775221
def B : ℕ := 1253161372513*2028060820549
def C : ℕ := 7478729532148619498488246736669596024822401213952522393810174428571727381212897321771966671712556463119595187059324587993
def E : ℕ := 4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441

theorem at2044 {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 2044) :
    s.card ≤ 5 := by
  have each (p : ℕ) (h : p ∈ s) : p^2 ∣ C ∨ p^2 ∣ E := by
    have hp := rows p h
    have fact : 2^2044-1 ∣ (2^1022-1)*(2^292-1)*(2^28-1)*(A*(B*(C*E))) := by decide +kernel
    have dv := (Reverse.square hp.1 (dvd_of_eq hp.2.2.2)).trans fact
    have cop : p.Coprime ((2^1022-1)*(2^292-1)*(2^28-1)) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨removeEarlier hp (by decide) (by decide),removeEarlier hp (by decide) (by decide)⟩,
        removeEarlier hp (by decide) (by decide)⟩
    have z := (cop.pow_left 2).dvd_of_dvd_mul_left dv
    have y := prune hp (by decide +kernel) (by decide) (by decide) z
    have x := prune hp (by decide +kernel) (by decide) (by decide) y
    exact split hp.1.1 (by decide +kernel) x
  have c : (s.filter fun p => p^2 ∣ C).card < 4 := by
    apply space (N:=C) (d:=2044) _ (by decide) (by decide +kernel)
    exact fun p h => ⟨rows p (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have e : (s.filter fun p => ¬p^2 ∣ C).card < 3 := by
    apply space (N:=E) (d:=2044) _ (by decide) (by decide +kernel)
    exact fun p h => ⟨rows p (mem_filter.mp h).1,
      (each p (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2⟩
  have := card_filter_add_card_filter_not (s:=s) (fun p => p^2 ∣ C)
  omega

def F : ℕ := 3241201*5665531*1005823201
def G : ℕ := 24375654323161
def H : ℕ := 75585758834018224531
def I : ℕ := 8395287354754937404878748093233887467947014370925681
def J : ℕ := 669559867434606018941015472077107140949909693581198373032969138811

theorem at2190 {s : Finset ℕ} (rows : ∀ p ∈ s, eligible p 2190) :
    s.card ≤ 2 := by
  have each (p : ℕ) (h : p ∈ s) : p^2 ∣ I ∨ p^2 ∣ J := by
    have hp := rows p h
    have fact : 2^2190-1 ∣ (2^1095-1)*(2^730-1)*(2^438-1)*(2^30-1)*(F*(G*(H*(I*J)))) := by decide +kernel
    have dv := (Reverse.square hp.1 (dvd_of_eq hp.2.2.2)).trans fact
    have cop : p.Coprime ((2^1095-1)*(2^730-1)*(2^438-1)*(2^30-1)) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨removeEarlier hp (by decide) (by decide),removeEarlier hp (by decide) (by decide)⟩,
        removeEarlier hp (by decide) (by decide)⟩,removeEarlier hp (by decide) (by decide)⟩
    have z := (cop.pow_left 2).dvd_of_dvd_mul_left dv
    have y := prune hp (by decide +kernel) (by decide) (by decide) z
    have x := prune hp (by decide +kernel) (by decide) (by decide) y
    have w := prune hp (by decide +kernel) (by decide) (by decide) x
    exact split hp.1.1 (by decide +kernel) w
  have small : (s.filter fun p => p^2 ∣ I).card < 2 := by
    apply space (N:=I) (d:=2190) _ (by decide) (by decide +kernel)
    exact fun p h => ⟨rows p (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have other : (s.filter fun p => ¬p^2 ∣ I).card < 2 := by
    apply Reverse.obstruction (N:=J) (B:=2^52) (m:=2190) _ (by decide) (by decide) (by decide +kernel)
    · intro p h
      obtain ⟨mem,neg⟩ := mem_filter.mp h
      have hp := rows p mem
      have dv := ord_dvd hp.1
      rw [← Spread.Binary.period_eq ⟨hp.1,hp.2.1⟩,hp.2.2.2] at dv
      refine ⟨hp.1,hp.2.2.1,?_,(each p mem).resolve_left neg⟩
      exact ((Nat.modEq_iff_dvd' hp.1.1.one_lt.le).mpr dv).symm
    · intro h pos low eq y sy
      have cap : J / ((2^52)^2)^2 < 2190 := by decide +kernel
      have he : h = 1 := by
        unfold Nat.ModEq at eq
        rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt low cap),Nat.mod_eq_of_lt (by decide : 1<2190)] at eq
      rw [he,mul_one] at sy
      have res : J%4=3 := by decide +kernel
      rw [sy,pow_two,Nat.mul_mod] at res
      have := Nat.mod_lt y (by decide : 0<4)
      rcases (show y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 by omega) with e|e|e|e <;> rw [e] at res <;> contradiction
  have := card_filter_add_card_filter_not (s:=s) (fun p => p^2 ∣ I)
  omega

#print axioms at2044
#print axioms at2190
end FuturePair.Order73
