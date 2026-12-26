import PairMirrorGeometry
import PairTranslateSmall

/-! The congruence h u² ≡ m (mod v²) is unchanged when the two
summands are on opposite sides of the observation. Both of the
small-v arguments can therefore take the same input. -/
namespace PairMirror
open Finset PairEnergy PairLifts
open scoped Classical
noncomputable section
variable {X U V m v Q Z : ℕ} {S : Finset (ℕ × ℕ)}

private theorem fibers (valid : ∀ p ∈ S, Row X U V m p.1 p.2) :
    S.card = ∑ v ∈ primes V, (slice S v).card := by
  have maps : Set.MapsTo Prod.snd S (primes V) :=
    fun p hp => prime_mem.mpr ⟨mem_Ioc.mp (valid p hp).boxV, (valid p hp).vp⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro v _
  exact (card_image_of_injOn fun _ a _ b e => Prod.ext e
    ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)).symm

private theorem jobs (valid : ∀ p ∈ S, Row X U V m p.1 p.2) (v : ℕ) :
    ∃ h : ℕ → ℕ, ∀ x ∈ slice S v, h x ∈ Icc 1 (X/U^2) ∧
      (h x:ZMod (v^2))*x^2 = (m:ZMod (v^2)) := by
  choose! h eq using fun x hx => (valid (x,v) (in_slice.mp hx)).multiplier
  exact ⟨h, eq⟩

private theorem unit_m (r : Row X U V m Q v) : IsUnit (m:ZMod (v^2)) :=
  (ZMod.isUnit_iff_coprime m _).mpr ((r.vp.coprime_iff_not_dvd.mpr r.free).symm.pow_right _)

theorem low (valid : ∀ p ∈ S, Row X U V m p.1 p.2)
    (big : 2 ≤ V) (short : 4*U < V^2) : S.card ≤ V*(X/U^2) := by
  rw [fibers valid]
  refine le_trans (b := ∑ _ ∈ primes V, X/U^2) (sum_le_sum ?_) ?_
  · intro v hv
    obtain ⟨⟨lo,_⟩,pr⟩ := prime_mem.mp hv
    obtain ⟨h,job⟩ := jobs valid v
    have r (x) (hx : x ∈ slice S v) : Row X U V m x v := valid (x,v) (in_slice.mp hx)
    have sep (x y) (ax : x ∈ slice S v) (ay : y ∈ slice S v) (xy : x < y)
        (eq : h x = h y) : False := by
      have f := (job x ax).2
      have g := (job y ay).2
      rw [← eq] at g
      have unit := unit_m (r x ax)
      rw [← f] at unit
      have ux := (mem_Ioc.mp (r x ax).boxU).2
      have uy := (mem_Ioc.mp (r y ay).boxU).2
      exact no_collision pr (by omega) (r x ax).up (r x ax).ord xy
        ((show y+x ≤ 4*U by omega).trans_lt (short.trans_le (Nat.pow_le_pow_left lo.le _)))
        ((isUnit_of_mul_isUnit_left unit).mul_left_cancel (g.trans f.symm))
    calc
      _ ≤ (Icc 1 (X/U^2)).card := by
        apply card_le_card_of_injOn h (fun x a => (job x a).1)
        intro x a y b e
        rcases lt_trichotomy x y with l|l|l
        · exact (sep x y a b l e).elim
        · exact l
        exact (sep y x b a l e.symm).elim
      _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  · rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (prime_size V)

private theorem moment (valid : ∀ p ∈ S, Row X U V m p.1 p.2)
    (qp : 0 < Q) (gap : 8*Q^2*Z < V^2) (tiny : 2*Q ≤ V) (fits : 2*U ≤ Q*Z)
    (hv : v ∈ primes V) :
    Q*Z*(slice S v).card^4 ≤ 16384*Q*Z*(X/U^2)^2*Q^4 +
        32*(X/U^2)*Q^3*translations (v^2) Z := by
  obtain ⟨⟨lo,_⟩,pr⟩ := prime_mem.mp hv
  rcases (slice S v).eq_empty_or_nonempty with empty|⟨x,hx⟩
  · simp [empty]
  have r (u) (hu : u ∈ slice S v) : Row X U V m u v := valid (u,v) (in_slice.mp hu)
  let L := Ioc Q (2*Q)
  have size : L.card = Q := by unfold L; rw [Nat.card_Ioc]; omega
  obtain ⟨h,job⟩ := jobs valid v
  have aux (l) (hl : l ∈ L) : 1 < l ∧ Q < l ∧ l ≤ 2*Q ∧ (v^2).Coprime l := by
    obtain ⟨a,b⟩ := mem_Ioc.mp hl
    exact ⟨by omega,a,b,(pr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_left 2⟩
  have fits' (u) (hu : u ∈ slice S v) : u ∈ Icc 1 (Q*Z) :=
    mem_Icc.mpr ⟨(r u hu).up.pos,(mem_Ioc.mp (r u hu).boxU).2.trans fits⟩
  have nd (l) (hl : l ∈ L) (u) (hu : u ∈ slice S v) : l.Coprime u := by
    obtain ⟨a,b⟩ := mem_Ioc.mp hl
    have := (r u hu).ord
    exact ((r u hu).up.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  simpa only [size] using PairEnergy.result
    (gap.trans_le (Nat.pow_le_pow_left lo.le 2)) aux fits' nd (unit_m (r x hx)) job

theorem central (valid : ∀ p ∈ S, Row X U V m p.1 p.2)
    (vp : 4 ≤ V) (qp : 0 < Q) (zp : 0 < Z) (short : 8*Z ≤ V)
    (gap : 8*Q^2*(4*Z) < V^2) (tiny : 2*Q ≤ V)
    (fits : 2*U ≤ Q*(4*Z)) (cap : (X/U^2)*Q^2 ≤ Z^3) :
    S.card^4 ≤ 128^4*V^4*Z^6 := by
  rw [fibers valid]
  exact budget qp zp cap (sum_fourth translated vp (by omega : 2*(4*Z) ≤ V)
    (fun v => (slice S v).card) (fun _ hv => moment valid qp gap tiny fits hv))

#print axioms PairMirror.low
#print axioms PairMirror.central
end
end PairMirror
