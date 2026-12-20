import AtomAlternate

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! For even periods, the lost fractions over the alternate labels
give exactly the pre-test mass of the alternate-exponent survivors. -/

structure Split (N : ℕ) (S U : Finset ℕ) (f g : ℕ → ℝ) (v w : ℝ) : Prop where
  sub : U ⊆ S
  half : 2*size U = size S
  big : (N:ℝ) ≤ 2*size S
  inside : S ⊆ range N
  pos : 0 < size S
  regular : ∀ i ∈ range N, 0 ≤ v-f i ∧ v-f i ≤ 1/size S
  alternate : ∀ i ∈ range N, 0 ≤ w-g i ∧ w-g i ≤ 1/size S
  full : ∑ i ∈ S, (v-f i) = v
  restricted : ∑ i ∈ U, (v-f i) = w

variable {w : ℝ}

lemma common_loss (hp : giant p) (S : Finset ℕ) (T n : ℕ) (hx : i ∈ labels altIdx p) :
    loss T p (passesAt S allIdx n) i = loss T p (passesAt S altIdx n) i := by
  rw [loss,loss,portion,portion]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases eq : symbol p j = i
  · have alt := (label_mem hp.1 (alt_agree (even_period hp)) j).mp (eq.symm ▸ hx)
    simp [passesAt,alt,allIdx]
  simp [eq]

theorem splits (hp : p ∈ primes B) (hi : giant p) (per : cycle B T)
    {u : ℕ → ℕ} (sl : slice B p u) :
    ∃ v w, Split (p^2) (labels allIdx p) (labels altIdx p)
      (fun i => score B T allIdx (u i)) (fun i => score B T altIdx (u i)) v w := by
  let V := (primes B).erase p
  let h := fun c => passesAt V c (u 0)
  have sub : labels altIdx p ⊆ labels allIdx p := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (label_mem hi.1 (all_agree p) j).mpr trivial
  have cap (c : ℕ → Prop) (x) (hx : x ∈ range (p^2)) :
      0 ≤ portion T (h c) - score B T c (u x) ∧
      portion T (h c) - score B T c (u x) ≤ 1/size (labels allIdx p) := by
    have eq : score B T c (u x) = portion T (h c)-loss T p (h c) x :=
      delete_p hp sl c T hx
    rw [eq,sub_sub_cancel,all_size hi.1]
    have pos : 0 < period p := (finOrder hi.1).orderOf_pos
    exact ⟨loss_nn ..,(le_div_iff₀ (by positivity)).mpr (loss_cap hi.1 per.1 (div_period hp per) _ x)⟩
  have sz := all_size hi.1
  have pos : 0 < size (labels allIdx p) := zero_lt_one.trans_le (label_one hi.1 trivial)
  have big : ((p^2:ℕ):ℝ) ≤ 2*size (labels allIdx p) := by
    rw [sz]
    exact_mod_cast hi.2.le
  refine ⟨portion T (h allIdx),portion T (h altIdx),sub,(alt_size hi.1 (even_period hi)).trans sz.symm,
    big,label_sub hi.1 _,pos,cap _,cap _,?_,?_⟩
  · refine (sum_congr rfl (g:=fun i => loss T p (h allIdx) i) ?_).trans
      (loss_sum hi.1 (all_agree p) (fun _ _ => trivial) T)
    intro i hx
    rw [delete_p hp sl allIdx T (label_sub hi.1 _ hx)]
    exact sub_sub_cancel _ _
  refine (sum_congr rfl (g:=fun i => loss T p (h altIdx) i) ?_).trans
    (loss_sum hi.1 (alt_agree (even_period hi)) (fun _ hh => hh.1) T)
  intro i hx
  rw [delete_p hp sl allIdx T (label_sub hi.1 _ hx),← common_loss hi V T (u 0) hx]
  exact sub_sub_cancel _ _

lemma centered (s : Split N S U f g v w) (z : ℝ) :
    |2*w-v| ≤ 3 * ∑ i ∈ S, |z-f i| := by
  have eq (A : Finset ℕ) : ∑ i ∈ A, (v-f i) =
      size A * (v-z) + ∑ i ∈ A, (z-f i) := by
    rw [← sum_scale,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have t : 2*w-v = 2*(∑ i ∈ U, (z-f i)) - ∑ i ∈ S, (z-f i) := by
    linarith only [s.restricted,s.full,eq S,eq U,congrArg (fun a => a*(v-z)) s.half]
  rw [t]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have le : (∑ i ∈ U, |z-f i|) ≤ ∑ i ∈ S, |z-f i| :=
    sum_le_sum_of_subset_of_nonneg s.sub (fun _ _ _ => abs_nonneg _)
  linarith only [le,abs_sum_le_sum_abs (fun i => z-f i) U,abs_sum_le_sum_abs (fun i => z-f i) S]

end
end LocalLaw
