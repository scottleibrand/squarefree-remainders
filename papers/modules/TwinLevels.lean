import TwinExtract
import PairLevels

/-! Summation over all nonzero signed levels in one graph. The
pure-power input concerns only the specified level, not the whole box. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure Limits (R J Z : ℕ) : Prop where
  large : 32 ≤ R
  log : regions J ≤ R
  tau : tauCap Z R

structure Positions (p : ι → Point) (S : Finset ι) (J : ℕ) : Prop where
  vp : ∀ i ∈ S, 0 < (p i).v
  small : bounded (xy ∘ p) S J
  one : Set.InjOn (xy ∘ p) ↑S

def sparse_pure (p : ι → Point) (S : Finset ι) (n : ℕ) (F : Fn) : Prop :=
  ∀ K : ℤ, K ≠ 0 → Pure n F K → ∀ T ⊆ S,
    (∀ i ∈ T, F (xy (p i)) = K) → T.card ≤ 2

lemma Positions.sub (l : Positions p S J) (s : T ⊆ S) : Positions p T J :=
  ⟨fun i hi => l.vp i (s hi),fun i a j b => l.small i (s a) j (s b),
    fun _ a _ b => l.one (s a) (s b)⟩

lemma sparse_pure.sub (l : sparse_pure p S n F) (s : T ⊆ S) : sparse_pure p T n F :=
  fun K k h U hu => l K k h U (hu.trans s)

lemma small_level (b : Limits R J Z) (a : Positions p S J) (hf : Hom n F)
    (np : 0 < n) (d : n ≤ 4) (reg : sparse_pure p S n F) (kn : K ≠ 0)
    (ks : K.natAbs ≤ Z) (level : ∀ i ∈ S, F (xy (p i)) = K) :
    S.card ≤ R^10 := by
  have rp := b.large
  by_cases u : Pure n F K
  · exact (reg K kn u S (Subset.refl _) level).trans
      ((show 2 ≤ R by omega).trans (Nat.le_self_pow (by decide) _))
  have pos : 0 < R := by omega
  apply (thue_all hf np u kn a.vp a.small a.one level).trans
  have l : 1+n^2 ≤ R :=
    (Nat.add_le_add_left (Nat.pow_le_pow_left d 2) 1).trans (by omega)
  have t := b.tau _ (Int.natAbs_ne_zero.mpr kn) ks
  calc
    _ ≤ R*R^n*R^(n+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul l (Nat.pow_le_pow_left b.log _)) (Nat.pow_le_pow_left t _)
    _ = R^(n+1+(n+1)) := by rw [← pow_succ' R n,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)

theorem divisor_levels (b : Limits R J Z) (a : Positions p S J) (hf : Hom n F)
    (np : 0 < n) (d : n ≤ 4) (reg : sparse_pure p S n F) (nn : N ≠ 0)
    (ns : N.natAbs ≤ Z) (dv : ∀ i ∈ S, F (xy (p i)) ∣ N) :
    S.card ≤ R^12 := by
  have maps (i) (hi : i ∈ S) : F (xy (p i)) ∈ signed N.natAbs := onlist nn (dv i hi)
  apply (card_le_mul_card_image_of_maps_to maps (R^10) ?_).trans
  · have le : 2 ≤ R := le_trans (by decide) b.large
    have card := (signed_card _).trans (Nat.mul_le_mul le
      (b.tau _ (Int.natAbs_ne_zero.mpr nn) ns))
    exact (Nat.mul_le_mul_left _ card).trans_eq (by ring)
  intro k hk
  let U := S.filter fun i => F (xy (p i)) = k
  have sub : U ⊆ S := filter_subset ..
  rcases U.eq_empty_or_nonempty with e|⟨i,hi⟩
  · change U.card ≤ _
    simp [e]
  have kd : k ∣ N := by rw [← (mem_filter.mp hi).2]; exact dv _ (sub hi)
  exact small_level b (a.sub sub) hf np d (reg.sub sub) (ne_zero_of_dvd_ne_zero nn kd)
    ((Int.natAbs_le_of_dvd_ne_zero kd nn).trans ns) (fun _ q => (mem_filter.mp q).2)

end PairBound.Twins
