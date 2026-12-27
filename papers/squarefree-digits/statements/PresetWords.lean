import PresetCover

/-! Convert from subtraction from the largest word to filling all free
positions. Units bit one. The top bit can be free or prescribed. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}


def top (s u : Finset ℕ) := 1 + value u + value s
def accepted (s u : Finset ℕ) :=
  s.powerset.filter fun t => Squarefree (1 + value u + value t)

lemma value_union (du : Disjoint u s) : value (u ∪ s) = value u + value s := sum_union du

theorem max_word (sf : s ⊆ slots H) (su : u ⊆ slots H) (d : Disjoint u s) :
    inside s (top s u) H := by
  have sub := union_subset su sf
  have z := small_value sub
  have v := Nat.even_iff.mp (even_value (u ∪ s) sub)
  have w := Nat.even_iff.mp (show Even ((2:ℕ)^(H+1)) from
    even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  have t : top s u = value (u ∪ s) + 1 := by rw [top,value_union d];omega
  unfold inside
  refine ⟨sf, Nat.odd_iff.mpr (by omega),?_,by omega⟩
  unfold top
  omega

lemma complement (sub : t ⊆ s) (u : Finset ℕ) :
    top s u - value t = 1 + value u + value (s \ t) := by
  have e : value (s \ t) + value t = value s := sum_sdiff sub
  unfold top
  omega

theorem assignment (s u : Finset ℕ) : (wins s (top s u)).card = (accepted s u).card := by
  apply card_bij (fun t _ => s \ t)
  · intro t ht
    obtain ⟨m,q⟩ := mem_filter.mp ht
    rw [complement (mem_powerset.mp m)] at q
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,q⟩
  · intro t ht v hv e
    have k := congrArg (fun w : Finset ℕ => s \ w) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ht).1),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hv).1)] using k
  · intro t ht
    obtain ⟨m,q⟩ := mem_filter.mp ht
    have e := Finset.sdiff_sdiff_eq_self (mem_powerset.mp m)
    exact ⟨s \ t,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by
      rw [complement sdiff_subset,e];exact q⟩,e⟩

#print axioms max_word
#print axioms assignment
end
end Preset
