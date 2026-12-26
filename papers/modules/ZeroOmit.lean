import ZeroCompress

/-! The complement turns the cutoff into a lower bound on the sum of the omitted powers. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

open DyadicEdge (root root_eq)
variable {w u d H q : ℕ} {t : Finset ℕ}

lemma reverse_test (lt : i < 2^h) (sub : s ⊆ slots (h+1))
    (z : 1+x ≡ 2*i [MOD modulus B]) :
    s ∈ screened B (h+1) k (input h i) ↔ s ∈ layer (h+1) k ∧
      2*i ≤ value (slots (h+1) \ s) ∧ test B x (slots (h+1) \ s) := by
  let F := slots (h+1)
  have val : value s + value (F\s) = value F := by rw [add_comm];exact sum_sdiff sub
  have full := WeightCounts.whole (h+1)
  have info : WeightCounts.full (h+1) + 1 = 2^(h+2) := (WeightCounts.full_info (h+1)).1
  have n : input h i + (2*i+1) = 2^(h+2) := by
    exact Nat.sub_add_cancel (by rw [pow_succ,pow_succ];omega)
  have eq : input h i + 2*i = value F + 1 := by unfold F;omega
  have cut : value s < input h i ↔ 2*i ≤ value (F\s) := by omega
  have v := (z.add_left (input h i)).trans (show input h i + 2*i ≡ value F+1
    [MOD modulus B] by rw [eq])
  rw [Nat.add_comm 1 x,← Nat.add_assoc] at v
  have zz := Nat.ModEq.add_right_cancel' 1 v
  have e := EdgeLaw.target_residue B (input h i) F
  have w := Nat.ModEq.add_left_cancel' _ (e.trans zz.symm)
  rw [screened,mem_filter,viable,mem_filter,cut,EdgeLaw.turn B _ sub,test_eq w,and_assoc]

lemma mirror (lt : i < 2^h) (fit : k+d = h+1)
    (z : 1+x ≡ 2*i [MOD modulus B]) :
    (screened B (h+1) k (input h i)).Nonempty ↔
      ∃ t ∈ page B (h+1) d x, 2*i ≤ value t := by
  constructor
  · rintro ⟨s,m⟩
    have sub := (layer_mem.mp (mem_filter.mp (mem_filter.mp m).1).1).1
    obtain ⟨l,a,b⟩ := (reverse_test lt sub z).mp m
    refine ⟨_,mem_filter.mpr ⟨layer_mem.mpr ⟨sdiff_subset,?_⟩,b⟩,a⟩
    rw [card_sdiff_of_subset sub,slots_card,(layer_mem.mp l).2];omega
  rintro ⟨t,m,w⟩
  obtain ⟨l,b⟩ := mem_filter.mp m
  obtain ⟨inc,n⟩ := layer_mem.mp l
  refine ⟨slots (h+1) \ t,(reverse_test lt sdiff_subset z).mpr ?_⟩
  rw [Finset.sdiff_sdiff_eq_self inc]
  refine ⟨layer_mem.mpr ⟨sdiff_subset,?_⟩,w,b⟩
  rw [card_sdiff_of_subset inc,slots_card,n];omega

def raise (q : ℕ) (s : Finset ℕ) := s.image (fun j => q+j)

lemma raise_val (q : ℕ) (s : Finset ℕ) : value (raise q s) = 2^q * value s := by
  have hj : Function.Injective (fun j : ℕ => q+j) := fun _ _ h => Nat.add_left_cancel h
  rw [value,raise,sum_image hj.injOn,value,mul_sum]
  simp only [pow_add]


lemma raised (B q H d y : ℕ) (s : Finset ℕ) (pos : ∀ j ∈ s, 0 < j) :
    raise q s ∈ page B (q+H) d (2^q*y) ↔ s ∈ page B H d y := by
  have hj : Function.Injective (fun j : ℕ => q+j) := fun _ _ h => Nat.add_left_cancel h
  have sub : raise q s ⊆ slots (q+H) ↔ s ⊆ slots H := by
    constructor
    · intro a j m
      have b := slots_mem.mp (a (mem_image_of_mem (fun j => q+j) m))
      exact slots_mem.mpr ⟨pos j m,by omega⟩
    intro a j m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    have b := slots_mem.mp (a hv)
    exact slots_mem.mpr (by omega)
  have sz : (raise q s).card = s.card := card_image_of_injective _ hj
  rw [page,page,mem_filter,mem_filter,layer_mem,layer_mem,sub,sz,test,test,raise_val]
  refine and_congr_right fun _ => ⟨fun a p pr o l e => a p pr o l (e.mul_left _),?_⟩
  intro a p pr o l e
  have cop := ((modulus_odd B).pow_left q).of_dvd_right (divides ⟨pr,o⟩ l)
  exact a p pr o l (Nat.ModEq.cancel_left_of_coprime cop.symm e)

#print axioms mirror
#print axioms raised

end
end NoHit
