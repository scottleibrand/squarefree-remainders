import FarLast

/-! Transfer each parity-restricted block count to the fixed-length density. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


def block (L X j : ℕ) := ((Ioc (2^L) X).filter (omits j)).card

lemma total_eq (h : shape j b M L) (tp : 2 ≤ T) (hi : X ≤ 2^(L+1)) (xt : X ≤ T) :
    total 2 (mask 1 (rangeSet L)) (primes T) (2^L+1) (range (X-2^L)) (oneClass j b M) =
      (block L X j:ℝ) := by
  have e : block L X j = ((range (X-2^L)).filter (fun i => omits j (2^L+1+i))).card := by
    symm
    apply card_bij (fun i _ => 2^L+1+i)
    · intro i hi
      obtain ⟨g,f⟩ := mem_filter.mp hi
      have := mem_range.mp g
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
    · exact fun _ _ _ _ v => Nat.add_left_cancel v
    intro n hn
    obtain ⟨g,f⟩ := mem_filter.mp hn
    have := mem_Ioc.mp g
    exact ⟨n-(2^L+1),mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rwa [show 2^L+1+(n-(2^L+1))=n by omega]⟩,by omega⟩
  rw [total,e,← sum_boole]
  apply sum_congr rfl
  intro i hi'
  have m := mem_range.mp hi'
  exact class_correct h tp (by omega) (by omega) (by omega)

lemma shifts (lp : 2 ≤ L) (a : ℕ) (ha : a ∈ rangeSet L) : a ≤ 2^L := by
  have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lp
  simp only [rangeSet,mem_insert] at ha
  rcases ha with rfl|rfl|h
  · omega
  · omega
  exact legal (by omega) h

lemma cardinal {γ : ℝ} (gp : 1 < γ) (lp : 2 ≤ L) (lx : 2^L ≤ X) :
    ((rangeSet L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ)^γ := by
  have h := Nat.le_log_of_pow_le (by decide) lx
  have m : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
  have a : (rangeSet L).card ≤ 3*Nat.log 2 X := by
    unfold rangeSet
    have := card_insert_le 1 (insert 3 (cuts L))
    have := card_insert_le 3 (cuts L)
    have := number L
    omega
  exact le_trans (by exact_mod_cast a : ((rangeSet L).card:ℝ) ≤ 3*(Nat.log 2 X:ℝ))
    (mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le m gp.le))
      (by norm_num))

theorem residues {γ : ℝ} (gp : 1 < γ) (ok : Compare 1 γ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
      ∀ j b M : ℕ, shape j b M L →
      |(block L X j:ℝ) - (X-2^L:ℕ)*(Early.α M/2)| ≤ C*(X:ℝ)^B := by
  obtain ⟨C,cp,h⟩ := ok 3 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X step xp
  intro L lp lx hi j b M mode
  have mp : 1 ≤ M := by unfold shape at mode;omega
  apply le_of_tendsto ((tendsto_const_nhds (x:=(block L X j:ℝ))).sub
    ((tendsto_const_nhds (x:=((X-2^L:ℕ):ℝ))).mul ((limit mp).div_const 2))).abs
  filter_upwards [eventually_ge_atTop X] with T xt
  have e := step (primes T) (rangeSet L) (2^L+1) (X-2^L) (oneClass j b M) (primes_ok T)
    (fun a ha => by rw [pow_one];exact (shifts lp a ha).trans lx)
    (cardinal gp lp lx) (fun a ha => Nat.lt_succ_of_le (shifts lp a ha))
    (by omega) (Nat.sub_le ..) (oneClass_le _ _ _)
  rwa [total_eq mode (xp.trans xt) hi xt,mode.model (xp.trans xt)] at e

end
end PairBound.Law.Far
