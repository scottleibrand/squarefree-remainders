import FormSmall
import Mathlib.Data.Finset.Max

/-! Real partition for any homogeneous binary form, with no height
hypothesis on the coefficients. The multiplier w also permits weight
zero in a class of collinear vectors. -/
namespace Binary
open Finset

def regions (J : ℕ) := 4*(32*J+1)
def factor (d : ℕ) := if d = 0 then 1 else 2

lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; split <;> decide

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn} {n B J w U : ℕ}

def bounded (p : ι → Vec) (S : Finset ι) (J : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, (wedge (p i) (p j)).natAbs < 2^J

theorem arch (hf : Hom n F)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (hit : ∀ i ∈ S, w*(F (p i)).natAbs ≤ B)
    (cap : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T,
      factor n*w*(F (p i-p j)).natAbs ≤ B) → T.card ≤ U) :
    S.card ≤ U*(regions J)^n := by
  induction n generalizing S F w B with
  | zero =>
    rw [pow_zero,mul_one]
    apply cap S (Subset.refl S)
    intro i hi j _
    rw [const_eq hf _ (p i),show factor 0 = 1 by rfl,one_mul]
    exact hit i hi
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨i,hi,top⟩ := S.exists_max_image (fun j => (p j).2) ne
    let v := p i
    have vpos : 0 < v.2 := vp i hi
    obtain ⟨G,hg,eq⟩ := second_divide hf v
    let key (j : ι) := (height v.2 (p j).2,label J (wedge v (p j)))
    let A := Icc (0:ℤ) 3 ×ˢ labels J
    have count : A.card ≤ regions J := by
      unfold A
      rw [card_product,Int.card_Icc]
      exact Nat.mul_le_mul_left 4 (card_labels _)
    have maps (j) (hj : j ∈ S) : key j ∈ A :=
      mem_product.mpr ⟨in_height (vp j hj) (top j hj),in_labels (small i hi j hj)⟩
    rw [pow_succ,← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ count)
    apply card_le_mul_card_image_of_maps_to maps
    rintro ⟨a,c⟩ _
    let T := S.filter (fun j => key j = (a,c))
    have sub : T ⊆ S := filter_subset ..
    have h (j) (hj : j ∈ T) : height v.2 (p j).2 = a :=
      congrArg Prod.fst (mem_filter.mp hj).2
    have l (j) (hj : j ∈ T) : label J (wedge v (p j)) = c :=
      congrArg Prod.snd (mem_filter.mp hj).2
    let M := if c.1 = J then 0 else 2^c.1
    have lower (j) (hj : j ∈ T) : M ≤ (wedge v (p j)).natAbs := by
      unfold M
      split
      · exact Nat.zero_le _
      · exact (at_scale (l j hj) (by assumption)).1
    have red (j) (hj : j ∈ T) :
        w*M*(G (p j)).natAbs ≤ 2*B*v.2.natAbs^(n+1) := by
      have top' : (p j).2 ≤ v.2 := top j (sub hj)
      have pos := vp j (sub hj)
      exact shrink (eq (p j)) (hit i hi) (hit j (sub hj)) (by omega) (lower j hj)
    apply ih hg (fun j hj => vp j (sub hj))
      (fun j hj k hk => small j (sub hj) k (sub hk)) red
    intro U' hu hU
    apply cap U' (hu.trans sub)
    intro j hj k hk
    have bj := hu hj
    have bk := hu hk
    have d := height_diff vpos ((h j bj).trans (h k bk).symm)
    apply tight (M:=M) (by omega) vpos (eq (p j-p k)) (hit i hi) d
    rw [wedge_sub]
    by_cases r : c.1 = J
    · exact Or.inl (by rw [at_zero (small i hi j (sub bj)) (l j bj) r,
        at_zero (small i hi k (sub bk)) (l k bk) r,sub_zero])
    right
    refine ⟨by simpa [M,r] using scale_diff (l j bj) (l k bk) r,?_⟩
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (factor_pos n))).trans
      (hU j hj k hk)

end Binary
