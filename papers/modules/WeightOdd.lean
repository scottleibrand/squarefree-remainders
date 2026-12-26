import WeightBits

namespace WeightCounts
open Finset WeightStatement Real
open BinaryLayer hiding possible
open scoped Classical
noncomputable section
variable {L H k : ℕ} {η : ℝ}

theorem odd_counts (H k : ℕ) :
    (odds (fun x => ¬4 ∣ x) (H+1) (k+1)).card = H.choose k := by
  have eq : odds (fun x => ¬4 ∣ x) (H+1) (k+1) = odds (fun _ => True) (H+1) (k+1) := by
    ext x
    rw [odds,odds,mem_filter,mem_filter,mem,mem,Nat.odd_iff]
    have no : x % 2 = 1 → ¬4 ∣ x := by omega
    tauto
  rw [eq,all_odd,words_count]

lemma possible_eq (L k : ℕ) : possible L k = (tally (fun x => ¬4 ∣ x) L k).card := by
  unfold possible tally
  congr 2

lemma success_eq (L k : ℕ) : successes L k = (tally Squarefree L k).card := by
  unfold successes tally
  congr 2

theorem possible_count (H k : ℕ) :
    possible (H+2) (k+1) = (H+1).choose k + H.choose k := by
  rw [possible_eq]
  exact (paired BinaryLayer.possible (H+1) (k+1)).trans
    (congrArg₂ (· + ·) (odd_counts ..) (odd_counts ..))

theorem exact : exactCounts := by
  intro L k
  refine ⟨words_count ..,?_⟩
  cases L with
  | zero => omega
  | succ L =>
    cases L with
    | zero => omega
    | succ H =>
      intro _
      cases k with
      | zero =>
        rw [possible_eq,paired BinaryLayer.possible,zero_odd,zero_odd]
        simp
      | succ k =>
        change possible (H+2) (k+1) = (H+2).choose (k+1) - H.choose (k+1)
        rw [possible_count,Nat.choose_succ_succ' (H+1) k,Nat.choose_succ_succ' H k]
        omega

lemma actual (hk : k ≤ H) :
    (odds Squarefree (H+1) (k+1)).card = (good H (H-k) (full H)).card := by
  have eq : odds Squarefree (H+1) (k+1) = (good H (H-k) (full H)).image (read H) := by
    ext x
    constructor
    · intro h
      obtain ⟨t,o⟩ := mem_filter.mp h
      obtain ⟨l,w,sq⟩ := mem.mp t
      have a : x ∈ odds (fun _ => True) (H+1) (k+1) :=
        mem_filter.mpr ⟨mem.mpr ⟨l,w,trivial⟩,o⟩
      rw [← read_all hk] at a
      obtain ⟨s,hs,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨s,mem_filter.mpr
        ⟨mem_filter.mpr ⟨hs,(complement (layer_mem.mp hs).1).1⟩,sq⟩,rfl⟩
    intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨v,sq⟩ := mem_filter.mp hs
    have a := (read_all hk) ▸
      (mem_image.mpr ⟨s,(mem_filter.mp v).1,rfl⟩ :
        read H s ∈ (layer H (H-k)).image (read H))
    obtain ⟨l,o⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem.mpr ⟨(mem.mp l).1,(mem.mp l).2.1,sq⟩,o⟩
  rw [eq]
  apply card_image_of_injOn
  intro s hs t ht
  exact read_inj H (H-k) (mem_filter.mp (mem_filter.mp hs).1).1
    (mem_filter.mp (mem_filter.mp ht).1).1

theorem odd_approx (ep : 0 < η) :
    ∃ J : ℕ, 0 < J ∧ ∀ H k : ℕ, J ≤ H →
      511*H ≤ 4608*k → 4608*k ≤ 4097*H →
      |((odds Squarefree (H+1) (k+1)).card:ℝ) - (H.choose k:ℝ)*(8/π^2)| ≤ η*H.choose k := by
  obtain ⟨K,_,bound⟩ := all_translates ninth_block ep
  refine ⟨4608*K+1,by omega,?_⟩
  intro H k big lo hi
  have hk : k ≤ H := by omega
  have interior : BinaryLayer.interior 4608 510 H (H-k) := by
    unfold BinaryLayer.interior
    constructor <;> omega
  obtain ⟨size,odd⟩ := full_info H
  have est := bound H (H-k) (full H) interior (by omega) (by omega) odd (by omega)
  have eq : viable H (H-k) (full H) = layer H (H-k) :=
    filter_true_of_mem fun _ hs => (complement (layer_mem.mp hs).1).1
  rw [eq,layer_card,Nat.choose_symm hk] at est
  rwa [actual hk]

#print axioms exact
#print axioms odd_approx
end
end WeightCounts
