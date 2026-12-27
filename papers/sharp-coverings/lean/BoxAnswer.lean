import BoxCost

namespace Protected
open Real Finset
noncomputable section

lemma explain_one {I : Type} {F : Finset I} {d a : I → ℕ} {x : ℕ}
    (pos : ∀ i ∈ F, 0 < d i) (miss : Miss F d a x) :
    ∃ M : Finset Mark, Explain F d a x M ∧ M.card ≤ F.card := by
  have each (i) (hi : i ∈ F) := find_reason (pos i hi).ne' (miss i hi)
  choose! m hm using each
  refine ⟨F.image m,⟨?_,fun i hi => ⟨m i,mem_image_of_mem _ hi,(hm i hi).2⟩⟩,card_image_le⟩
  intro r hr
  obtain ⟨i,h,rfl⟩ := mem_image.mp hr
  exact (hm i h).1

/-- If h classes miss a point and a finite set of distinct moduli finishes
the cover, some finishing modulus is less than C 2^h. -/
theorem completion :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} (F : Finset I) (d a : I → ℕ) (G : Finset ℕ) (c : ℕ → ℕ),
    (∀ i ∈ F, 0 < d i) → (∃ x, Miss F d a x) → Finish F d a G c →
    (∀ q ∈ G, 1 < q) → ∃ q ∈ G, (q:ℝ) < C * 2^F.card := by
  obtain ⟨b,hb,_⟩ := available
  obtain ⟨X,_,H⟩ := price_floor hb
  refine ⟨exp X,exp_pos _,?_⟩
  intro I F d a G c pos miss fin nz
  obtain ⟨x,hx⟩ := miss
  obtain ⟨M,e,l⟩ := explain_one pos hx
  obtain ⟨q,hq,qg⟩ := H F d a G c x M e fin nz
  refine ⟨q,hq,?_⟩
  have le := (bill_le hb M).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (log_pos (by norm_num : (1:ℝ) < 2)).le)
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := nz q hq; omega)
  have h := (log_lt_iff_lt_exp qp).mp (qg.trans_le (add_le_add_right le X))
  rwa [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at h

def Covers (S : Finset ℕ) (a : ℕ → ℕ) := ∀ x : ℕ, ∃ d ∈ S, x ≡ a d [MOD d]
def Minimal (S : Finset ℕ) (a : ℕ → ℕ) :=
  (∀ d ∈ S, 1 < d) ∧ Covers S a ∧ ∀ R : Finset ℕ, R ⊂ S → ¬ Covers R a

/-- j-1 is the number of strictly smaller moduli in the system. -/
theorem jth :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℕ), Minimal S a →
      ∀ m ∈ S, (m:ℝ) < C * 2^(S.filter (· < m)).card := by
  obtain ⟨C,c,H⟩ := completion
  refine ⟨C,c,?_⟩
  intro S a h m hm
  let U := S.filter (· < m)
  have miss := h.2.2 U ⟨filter_subset ..,fun sub => (lt_irrefl m) (mem_filter.mp (sub hm)).2⟩
  unfold Covers at miss
  push Not at miss
  have cover : Finish U id a (S \ U) a := by
    intro x hx
    obtain ⟨q,hq,e⟩ := h.2.1 x
    exact ⟨q,mem_sdiff.mpr ⟨hq,fun u => hx _ u e⟩,e⟩
  obtain ⟨q,hq,z⟩ := H U id a (S \ U) a
    (fun i hi => Nat.zero_lt_of_lt (h.1 i (mem_filter.mp hi).1)) miss cover
    (fun i hi => h.1 i (mem_sdiff.mp hi).1)
  have t := mem_sdiff.mp hq
  have le : m ≤ q := le_of_not_gt fun lt => t.2 (mem_filter.mpr ⟨t.1,lt⟩)
  exact lt_of_le_of_lt (Nat.cast_le.mpr le) z

#print axioms completion
#print axioms jth
end
end Protected
