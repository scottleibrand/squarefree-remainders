import DyadicBill

/-! Index each parent by its single omitted exponent minus one. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement Filter
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}

open Terminal EdgeLaw TerminalStatement

def parent (h a : ℕ) := (slots (h+1)).erase (a+1)
def mass (h k i a : ℕ) := size (part (h+1) (viable (h+1) k (input h i)) (parent h a))
def mark (B T h r i a : ℕ) := model B T r (target B (input h i) (parent h a))

lemma tag (ha : a < h+1) : a+1 ∈ slots (h+1) := slots_mem.mpr ⟨by omega,ha⟩

lemma parent_mem (ha : a < h+1) : parent h a ∈ layer (h+1) h := by
  exact layer_mem.mpr ⟨erase_subset ..,by rw [parent,card_erase_of_mem (tag ha),slots_card];omega⟩

lemma parent_value (ha : a < h+1) :
    value (parent h a)+2^(a+1) = value (slots (h+1)) :=
  sum_erase_add _ (fun z : ℕ => (2:ℕ)^z) (tag ha)

lemma length (ha : a < h+1) : run (h+1) (parent h a) = a := by
  apply le_antisymm
  · by_contra! m
    have x : a+1 ∈ parent h a := filled _ _ (slots_mem.mpr ⟨by omega,m⟩)
    exact notMem_erase _ _ x
  · apply within ha.le
    intro l hl
    have := (slots_mem.mp hl).2
    exact mem_erase.mpr ⟨by omega,slots_mono ha.le hl⟩

lemma parents (h : ℕ) (f : Finset ℕ → ℝ) :
    ∑ s ∈ layer (h+1) h, f s = ∑ a ∈ range (h+1), f (parent h a) := by
  symm
  refine sum_bij (fun a _ => parent h a)
    (fun _ ha => parent_mem (mem_range.mp ha)) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb eq
    rw [← length (mem_range.mp ha),eq,length (mem_range.mp hb)]
  intro s hs
  obtain ⟨inc,len⟩ := layer_mem.mp hs
  have pos : (slots (h+1) \ s).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset inc,slots_card,len];omega
  obtain ⟨a,ha⟩ := pos
  obtain ⟨u,v⟩ := mem_sdiff.mp ha
  have := slots_mem.mp u
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero this.1.ne'
  refine ⟨a, mem_range.mpr this.2, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro j hj
    exact mem_erase.mpr ⟨by rintro rfl;contradiction,inc hj⟩
  rw [(layer_mem.mp (parent_mem this.2)).2,len]

lemma full_mass (eq : h = k+r) (ha : a ∈ starts h i) :
    mass h k i a = (a.choose r:ℝ) := by
  obtain ⟨u,v⟩ := mem_filter.mp ha
  have lt := mem_range.mp u
  have mv : value (parent h a) < input h i := by
    have a1 := parent_value lt
    have a2 := WeightCounts.whole (h+1)
    have a3 := (WeightCounts.full_info (h+1)).1
    rw [pow_succ] at a1
    rw [input,pow_succ,pow_succ]
    omega
  have e : parent h a ∈ layer (h+1) (k+r) := eq ▸ parent_mem lt
  rw [mass,group_size e,EdgeLaw.choices,ite_eq_left mv,length lt,size,layer_card]

lemma volume_sum (eq : h = k+r) (i : ℕ) :
    ∑ a ∈ range (h+1), mass h k i a = volume h k i := by
  unfold mass
  rw [← parents h (fun s => size (Terminal.part (h+1) (viable (h+1) k (input h i)) s))]
  have l := Terminal.partition (j:=r) (F:=viable (h+1) k (input h i))
    (filter_subset ..) (by omega)
  rwa [← eq] at l

lemma predict_sum (eq : h = k+r) (i B T : ℕ) :
    predict B T (h+1) k r (input h i) =
    (∑ a ∈ range (h+1), mark B T h r i a * mass h k i a) / volume h k i := by
  rw [EdgeLaw.predict,EdgeLaw.mix,← eq,parents]
  rfl

#print axioms full_mass
#print axioms predict_sum

end
end DyadicEdge
