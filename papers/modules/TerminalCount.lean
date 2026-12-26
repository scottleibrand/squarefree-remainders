import TerminalParts

/-! In each complete group the remaining omissions range freely over
an initial interval. A success means adding their sum to the remainder
after completion. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement Spread
open scoped Classical
noncomputable section
variable {h k j n : ℕ} {s t : Finset ℕ}

lemma leftovers (xs : s ∈ viable h (k+j) n) (P : ℕ → Prop) :
    size (part h ((viable h k n).filter fun t => P (n-value t)) s) =
    size ((layer (run h s) j).filter fun u => P (n-value s+value u)) := by
  have len := (layer_mem.mp (mem_filter.mp xs).1).2
  have lt := (mem_filter.mp xs).2
  have e (t) (u : t ⊆ s) : n-value s + value (s \ t) = n-value t := by
    have a : value (s \ t)+value t = value s := sum_sdiff u
    omega
  rw [size,size,Nat.cast_inj]
  apply card_bij (fun t _ => s \ t)
  · intro t ht
    obtain ⟨v,sub,ok⟩ := mem_filter.mp ht
    obtain ⟨m,p⟩ := mem_filter.mp v
    have d := (layer_mem.mp (mem_filter.mp m).1).2
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨ok,by
      rw [card_sdiff_of_subset sub,len,d,Nat.add_sub_cancel_left]⟩,by rwa [e t sub]⟩
  · intro a ha b hb eq
    have t := congrArg (fun r => s \ r) eq
    simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp ha).2.1,
      Finset.sdiff_sdiff_eq_self (mem_filter.mp hb).2.1] using t
  intro u hu
  obtain ⟨m,ok⟩ := mem_filter.mp hu
  obtain ⟨p,sz⟩ := layer_mem.mp m
  have sub := p.trans (filled h s)
  have l : (s \ u).card = k := by rw [card_sdiff_of_subset sub,len,sz,Nat.add_sub_cancel]
  have a := e (s \ u) sdiff_subset
  have b := Finset.sdiff_sdiff_eq_self sub
  rw [b] at a
  rw [a] at ok
  exact ⟨s \ u,mem_filter.mpr ⟨mem_filter.mpr ⟨PlusRow.inside xs sdiff_subset l,ok⟩,
    sdiff_subset,by rwa [b]⟩,b⟩

lemma ways (xs : s ∈ viable h (k+j) n) :
    size (part h (viable h k n) s) = weight h j s := by
  have t := leftovers xs (fun _ => True)
  simp only [filter_true] at t
  exact t.trans (by rw [size,layer_card];rfl)

lemma successes (xs : s ∈ viable h (k+j) n) :
    size (part h (good h k n) s) =
    size (PlusRow.subs j (n-value s) (slots (run h s))) :=
  by
    convert leftovers xs Squarefree using 1 <;> congr 1 <;> ext t <;>
      simp only [part,good,PlusRow.subs,layer,mem_filter]

lemma weight_nn (h j : ℕ) (s : Finset ℕ) : 0 ≤ weight h j s := Nat.cast_nonneg _

lemma active (h n : ℕ) : ends h n = viable h (h-2) n := rfl

lemma nonzero (h j n : ℕ) (low : 2^h ≤ n) (room : j+2 ≤ h) : 0 < mass h j n := by
  apply sum_pos' (fun _ _ => weight_nn ..)
  let s := slots (h-2)
  have x : s ∈ ends h n := by
    rw [active]
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨slots_mono (by omega),slots_card _⟩,
      (small_value (Subset.refl _)).trans_le
        ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : h-2+1 ≤ h)).trans low)⟩
  exact ⟨s,x,Nat.cast_pos.mpr (Nat.choose_pos
    (within (by omega : j ≤ h) (slots_mono (by omega : j ≤ h-2))))⟩

theorem weight_sum (eq : h = k+j+2) :
    0 ≤ size (viable h k n) - mass h j n ∧
    size (viable h k n) - mass h j n ≤ ((k+j).choose j:ℝ) := by
  have f : mass h j n = ∑ s ∈ viable h (k+j) n, size (part h (viable h k n) s) := by
    rw [mass,active,show h-2=k+j by omega]
    exact sum_congr rfl fun _ xs => (ways xs).symm
  rw [f]
  exact cut (Subset.refl _) (by omega)

#print axioms successes
#print axioms nonzero
#print axioms weight_sum
end
end Terminal
