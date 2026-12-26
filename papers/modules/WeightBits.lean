import WeightCount

/-! The complements of selected exponents are the set bits above the
units position of an odd integer. This gives an exact finite identity. -/
namespace WeightCounts
open Finset WeightStatement BinaryLayer
open scoped Classical
noncomputable section
variable {H k t : ℕ} {s : Finset ℕ} {P : ℕ → Prop}

lemma no_carry {y : ℕ} (e : Even y) (ht : t ≤ 1) : weight (y+t) = weight y+t := by
  obtain ⟨u,hu⟩ := even_iff_two_dvd.mp e
  have a := low u (show 0 ≤ 1 by decide)
  simp only [Nat.add_zero] at a
  rw [hu,low u ht,a]

lemma digit_count (h : s ⊆ slots H) : weight (value s) = s.card := by
  induction H generalizing s with
  | zero =>
    have : s = ∅ := by simpa [slots] using h
    simp [this,value,weight]
  | succ H ih =>
    have ps : pos s := fun i hi => (slots_mem.mp (h hi)).1
    have sub : down s ⊆ slots H := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨ne,js⟩ := mem_erase.mp hj
      obtain ⟨p,l⟩ := slots_mem.mp (h js)
      rw [slots_mem,Nat.pred_eq_sub_one]
      omega
    obtain ⟨len,_,eq⟩ := lift_info (down_pos ps) (unit_bound s)
    rw [back ps] at len eq
    have zero := low (value (down s)+unit s) (show 0 ≤ 1 by decide)
    simp only [Nat.add_zero] at zero
    rw [eq,len,← mul_add,zero,no_carry (pos_even (down_pos ps)) (unit_bound s),ih sub]

def full (H : ℕ) := 2^(H+1)-1
lemma full_info (H : ℕ) : full H + 1 = 2^(H+1) ∧ Odd (full H) := by
  have p : 0 < (2:ℕ)^H := by positivity
  rw [full,Nat.odd_iff,pow_succ]
  omega

lemma whole (H : ℕ) : 1 + value (slots H) = full H := by
  have a : insert 0 (slots H) = range (H+1) := by
    ext i
    rw [mem_insert,slots_mem,mem_range]
    omega
  have n : 0 ∉ slots H := by simp [slots]
  have e := Nat.geomSum_eq (n:=H+1) (show 2 ≤ 2 by decide)
  rw [← a,sum_insert n,pow_zero,show 2-1=1 by decide,Nat.div_one] at e
  exact e

lemma complement (sub : s ⊆ slots H) :
    value s < full H ∧ full H - value s = 1 + value (slots H \ s) := by
  have a : value (slots H \ s)+value s = value (slots H) := sum_sdiff sub
  have b := whole H
  omega

def read (H : ℕ) (s : Finset ℕ) := full H - value s

lemma read_inj (H k : ℕ) : Set.InjOn (read H) (↑(layer H k)) := by
    intro s hs t ht eq
    have a := (layer_mem.mp hs).1
    have b := (layer_mem.mp ht).1
    apply bits_inj a b
    have := (complement a).1
    have := (complement b).1
    unfold read at eq
    omega

theorem read_all (hk : k ≤ H) :
    (layer H (H-k)).image (read H) = odds (fun _ => True) (H+1) (k+1) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    obtain ⟨sub,len⟩ := layer_mem.mp hs
    have pos := (complement sub).1
    have i := full_info H
    have ev := even_value s sub
    rw [odds,mem_filter,mem,read]
    refine ⟨⟨by omega,?_,trivial⟩,Nat.Odd.sub_even pos.le i.2 ev⟩
    rw [(complement sub).2,add_comm,
      no_carry (even_value _ sdiff_subset) (show 1 ≤ 1 from le_rfl),
      digit_count sdiff_subset,card_sdiff_of_subset sub,slots_card,len]
    omega
  rw [card_image_of_injOn (read_inj ..),layer_card,all_odd,words_count,Nat.choose_symm hk]

#print axioms read_all
end
end WeightCounts
