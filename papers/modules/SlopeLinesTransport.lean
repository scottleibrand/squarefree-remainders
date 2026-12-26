import SlopeLinesBase
import SlopeModelBase
import ProbeSymmetry

/-! The number of surviving shifts is an incidence statistic. Translation,
reflection and multiplication by a unit preserve its entire finite law. -/
namespace Slope
open Finset TowellStatement
open scoped Classical
noncomputable section
variable {P S I : Finset ℕ} {a b : ℕ → ℕ} {q p W : ℕ}

lemma clear_index (inj : Set.InjOn a I) (P : Finset ℕ) (X : Labels) :
    (clear P (I.image a) X).card =
      (I.filter fun i => ∀ p ∈ P, (p,a i) ∉ X).card := by
  symm
  apply card_bij (fun i _ => a i)
  · intro i hi
    obtain ⟨m,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ m,v⟩
  · intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  intro s hs
  obtain ⟨m,v⟩ := mem_filter.mp hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  exact ⟨i,mem_filter.mpr ⟨hi,v⟩,rfl⟩

lemma prob_aligned (ia : Set.InjOn a I) (ib : Set.InjOn b I)
    (rows : ∀ p ∈ P, Probe.matched I a b p) (x : ℝ) :
    prob P (I.image a) x = prob P (I.image b) x := by
  apply Probe.model_aligned rows
  intro X Y same
  have eq : (I.filter fun i => ∀ p ∈ P, (p,a i) ∉ X) =
            (I.filter fun i => ∀ p ∈ P, (p,b i) ∉ Y) := by
    apply filter_congr
    intro i hi
    exact forall_congr' fun p => forall_congr' fun _ => not_congr (same p i hi)
  rw [low,low,clear_index ia,clear_index ib,eq]

lemma scaled_rows (pr : p.Prime ∧ 2 < p) (I : Finset ℕ) (q : ℕ) :
    Probe.matched I (fun i => 2^i) (fun i => 2^(q+i)) p := by
  have pp := pr.1.pos
  have co : Nat.Coprime (2^q) (p^2) :=
    ((Nat.coprime_primes Nat.prime_two pr.1).mpr pr.2.ne).pow q 2
  let σ (t : ℕ) := 2^q * t % p^2
  have step (t : ℕ) : σ t ≡ 2^q * t [MOD p^2] := Nat.mod_modEq _ _
  refine ⟨σ,fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
  · intro t ht u hu eq
    have e : 2^q * t ≡ 2^q * u [MOD p^2] := eq
    exact (Nat.ModEq.cancel_left_of_coprime co.symm e).eq_of_lt_of_lt
      (mem_range.mp ht) (mem_range.mp hu)
  intro t _ i _
  dsimp only
  rw [pow_add]
  exact ⟨fun h => (h.mul_left _).trans (step t).symm,
    fun h => Nat.ModEq.cancel_left_of_coprime co.symm (h.trans (step t))⟩

lemma moving_inj (I : Finset ℕ) (q : ℕ) : Set.InjOn (fun i => 2^(q+i) : ℕ → ℕ) I :=
  fun _ _ _ _ e => Nat.add_left_cancel (Nat.pow_right_injective (by decide : 2 ≤ 2) e)

lemma line_prob (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) (shape : line S W) (x : ℝ) :
    prob P S x = prob P (Probe.powers W) x := by
  obtain ⟨A,q,_,form⟩ := shape
  have ia : Set.InjOn (fun i => 2^i : ℕ → ℕ) (Ioc 0 W) :=
    fun _ _ _ _ e => Nat.pow_right_injective (by decide : 2 ≤ 2) e
  have ib := moving_inj (Ioc 0 W) q
  symm
  apply (prob_aligned ia ib (fun p h => scaled_rows (pr p h) _ q) x).trans
  rcases form with rfl | ⟨le,rfl⟩
  · apply prob_aligned ib _ (fun p hp => Probe.translated (pr p hp).1.pos _ _ _)
    intro i hi j hj eq
    exact ib hi hj (Nat.add_left_cancel eq)
  apply prob_aligned ib _ (fun p hp => Probe.reflected (pr p hp).1.pos le)
  intro i hi j hj eq
  have li := le i hi
  have lj := le j hj
  apply ib hi hj
  dsimp only at eq ⊢
  omega

lemma line_info (shape : line S W) : S.card ≤ W ∧ ∀ s ∈ S, Even s := by
  obtain ⟨A,q,ev,form⟩ := shape
  have even (i : ℕ) (hi : i ∈ Ioc 0 W) : Even (2^(q+i) : ℕ) := by
    have ip := (mem_Ioc.mp hi).1
    exact even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
  rcases form with rfl | ⟨_,rfl⟩
  · refine ⟨card_image_le.trans (by simp),fun s hs => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact ev.add (even i hi)
  refine ⟨card_image_le.trans (by simp),fun s hs => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact even_iff_two_dvd.mpr (Nat.dvd_sub (even_iff_two_dvd.mp ev)
    (even_iff_two_dvd.mp (even i hi)))

#print axioms prob_aligned
#print axioms line_prob
#print axioms line_info

end
end Slope
