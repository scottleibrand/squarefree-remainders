import ScreenDown

/-! A single comparison between sets and tuples works for both signs. -/
namespace Screen
open Finset Spread BinaryLayer Representation ScreenStatement
open JointCounts (orders order_mem forget)
open scoped Classical
noncomputable section
variable {h B k j n : ℕ} {s : Finset ℕ} {F : Finset (Finset ℕ)} {P : List ℕ → Prop}

def large (B h k n : ℕ) := (viable h k n).filter (fun t => hitAbove B (n-value t))
def up (B y : ℕ) (w : List ℕ) := hitAbove B (y+shift w)

lemma lift (sub : F ⊆ layer h j)
    (ok : ∀ s ∈ F, ∀ w : List ℕ, w.Nodup → shift w = value s → P w) :
    (j.factorial:ℝ)*size F ≤ total h j P := by
  have inc : F.biUnion orders ⊆ (tuples h j).filter P := by
    intro w hw
    obtain ⟨s,hs,p⟩ := mem_biUnion.mp hw
    have allw : w ∈ tuples h j := PlusRow.contained (Subset.refl (slots h)) j
      (mem_biUnion.mpr ⟨s,sub hs,p⟩)
    have nd := (order_mem.mp p).nodup_iff.mpr (nodup_toList _)
    have eq : shift w = value s := by
      rw [value,← forget p,List.sum_toFinset _ nd]
      rfl
    exact mem_filter.mpr ⟨allw,ok s hs w nd eq⟩
  have dis : (↑F : Set (Finset ℕ)).PairwiseDisjoint orders :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ x y => ne ((forget x).symm.trans (forget y))
  have ct : (F.biUnion orders).card = j.factorial * F.card := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ F, j.factorial := sum_congr rfl fun s hs => by
        rw [PlusRow.order_size,(layer_mem.mp (sub hs)).2]
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [total,flag_sum,size,size,← Nat.cast_mul,Nat.cast_le]
  exact ct.ge.trans (card_le_card inc)

theorem subtract (B h k n : ℕ) :
    (k.factorial:ℝ)*size (large B h k n) ≤ total h k (down B n) := by
  apply lift ((filter_subset ..).trans (filter_subset ..))
  intro t ht w nd eq
  obtain ⟨v,bad⟩ := mem_filter.mp ht
  exact ⟨nd,by rw [eq];exact (mem_filter.mp v).2,by rwa [eq]⟩

lemma extend (xs : s ∈ viable h (k+j) n) (B : ℕ) :
    (j.factorial:ℝ)*size ((large B h k n).filter (· ⊆ s)) ≤
      total h j (up B (n-value s)) := by
  let T := (large B h k n).filter (· ⊆ s)
  let f := fun t => s \ t
  have inj : Set.InjOn f T := by
    intro t ht u hu e
    have a := congrArg (fun z => s \ z) e
    simpa only [f,Finset.sdiff_sdiff_eq_self (mem_filter.mp ht).2,
      Finset.sdiff_sdiff_eq_self (mem_filter.mp hu).2] using a
  obtain ⟨a,lt⟩ := mem_filter.mp xs
  obtain ⟨sub,len⟩ := layer_mem.mp a
  have inc : T.image f ⊆ layer h j := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨m,su⟩ := mem_filter.mp ht
    have sz := (layer_mem.mp (mem_filter.mp (mem_filter.mp m).1).1).2
    exact layer_mem.mpr ⟨sdiff_subset.trans sub,by
      rw [show f t = s \ t from rfl,card_sdiff_of_subset su,len,sz,Nat.add_sub_cancel_left]⟩
  have eq : size T = size (T.image f) := by rw [size,size,card_image_of_injOn inj]
  rw [eq]
  apply lift inc
  intro u hu w _ e
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨m,su⟩ := mem_filter.mp ht
  have z : value (f t)+value t = value s := sum_sdiff su
  rw [up,e,show n-value s+value (f t)=n-value t by omega]
  exact (mem_filter.mp m).2

#print axioms subtract
#print axioms extend
end
end Screen
