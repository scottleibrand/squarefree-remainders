import Paths

/-! Finite balls in the binary tree and packing separated level sets. -/
namespace Ties
open Finset
noncomputable section

def level (k : ℕ) : Finset Word := univ.image (fun w : Choice k => List.ofFn w)

lemma level_mem {w : Word} {k : ℕ} : w ∈ level k ↔ w.length = k := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp
  · rintro rfl
    exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩

def nodes (k : ℕ) : Finset Word := (range (k+1)).biUnion level

lemma nodes_mem {w : Word} {k : ℕ} : w ∈ nodes k ↔ w.length ≤ k := by
  simp only [nodes,mem_biUnion,mem_range,level_mem]
  constructor
  · rintro ⟨n,hn,e⟩; omega
  · intro h; exact ⟨_,Nat.lt_succ_of_le h,rfl⟩

def ball (w : Word) (k : ℕ) := (nodes k).image (fun v => w++v)

lemma ball_size (w : Word) (k : ℕ) : #(ball w k) ≤ #(nodes k) := card_image_le

theorem ball_mem {u w : Word} {k : ℕ} :
    u ∈ ball w k ↔ w <+: u ∧ u.length ≤ w.length + k := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨List.prefix_append _ _,by rw [List.length_append]; exact Nat.add_le_add_left (nodes_mem.mp hx) _⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    rw [List.length_append] at h
    exact mem_image.mpr ⟨x,nodes_mem.mpr (by omega),rfl⟩

def Spaced (s : Finset Word) (k : ℕ) : Prop :=
  ∀ u ∈ s, ∀ w ∈ s, u ≠ w → ∀ v, v ∈ ball u k → v ∉ ball w k

def layers (k l : ℕ) := (range l).biUnion (fun i => level (i*(k+1)))

theorem layers_spaced (k l : ℕ) : Spaced (layers k l) k := by
  intro x hx y hy ne w h₁ h₂
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  have ei := level_mem.mp hi
  have ej := level_mem.mp hj
  obtain ⟨xp,xl⟩ := ball_mem.mp h₁
  obtain ⟨yp,yl⟩ := ball_mem.mp h₂
  have xv := xp.length_le
  have yv := yp.length_le
  rcases lt_trichotomy i j with lt|eq|gt
  · have h := Nat.mul_le_mul_right (k+1) lt
    rw [Nat.succ_mul] at h
    omega
  · apply ne
    rcases List.prefix_or_prefix_of_prefix xp yp with e|e
    · exact e.eq_of_length (by rw [ei,ej,eq])
    · exact (e.eq_of_length (by rw [ei,ej,eq])).symm
  · have h := Nat.mul_le_mul_right (k+1) gt
    rw [Nat.succ_mul] at h
    omega

theorem layers_heavy (f : Word → ℝ) {c : ℝ} (mass : ∀ n, c ≤ ∑ w ∈ level n, f w)
    (k l : ℕ) : l*c ≤ ∑ w ∈ layers k l, f w := by
  have disj : (↑(range l) : Set ℕ).PairwiseDisjoint (fun i => level (i*(k+1))) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    have e := (level_mem.mp hx).symm.trans (level_mem.mp hy)
    exact h (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) e)
  rw [layers,sum_biUnion disj]
  simpa using (sum_le_sum (s:=range l) (fun i _ => mass (i*(k+1))))

#print axioms layers_spaced
#print axioms layers_heavy
end
end Ties
