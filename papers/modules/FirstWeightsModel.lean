import FirstWeightsStatement
import FirstOneConclusion

/-! At length t, failing all positive powers is a residue event.
A complete period already tests every power in the finite model. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}


def hit (B i x : ℕ) := ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ B ∧ 2^i ≡ x [MOD p^2]

lemma hit_eq (i : ℕ) (e : x ≡ y [MOD modulus B]) : hit B i x ↔ hit B i y := by
  have f (p : ℕ) (pr : p.Prime) (odd : 2 < p) (le : p ≤ B) :
      x ≡ y [MOD p^2] := Nat.ModEq.of_dvd (divides ⟨pr,odd⟩ le) e
  exact ⟨fun ⟨p,pr,o,l,t⟩ => ⟨p,pr,o,l,t.trans (f p pr o l)⟩,
    fun ⟨p,pr,o,l,t⟩ => ⟨p,pr,o,l,t.trans (f p pr o l).symm⟩⟩

lemma blocked_eq (t : ℕ) (e : x ≡ y [MOD modulus B]) : blocked B t x ↔ blocked B t y := by
  exact ⟨fun h i p l => (hit_eq _ e).mp (h i p l),fun h i p l => (hit_eq _ e).mpr (h i p l)⟩

open BinaryLayer hiding block

lemma singles (B T j x : ℕ) :
    NoHit.upper B T 1 j x = flag (∀ i : ℕ, 0 < i → i ≤ T → j < 2^i → hit B i x) := by
  rw [NoHit.upper]
  apply congrArg flag
  apply propext
  constructor
  · intro h i ip le lt
    by_contra ne
    have a : {i} ∈ NoHit.page B T 1 x := by
      refine mem_filter.mpr ⟨layer_mem.mpr ⟨singleton_subset_iff.mpr
        (slots_mem.mpr ⟨ip,le⟩),card_singleton _⟩,?_⟩
      intro p pr o l z
      exact ne ⟨p,pr,o,l,by simpa only [value,sum_singleton] using z⟩
    exact h ⟨{i},a,by simpa only [value,sum_singleton] using lt⟩
  rintro h ⟨s,m,lt⟩
  obtain ⟨mem,pass⟩ := mem_filter.mp m
  obtain ⟨sub,one⟩ := layer_mem.mp mem
  obtain ⟨i,rfl⟩ := card_eq_one.mp one
  obtain ⟨ip,le⟩ := slots_mem.mp (singleton_subset_iff.mp sub)
  obtain ⟨p,pr,o,l,z⟩ := h i ip le (by simpa only [value,sum_singleton] using lt)
  exact pass p pr o l (by simpa only [value,sum_singleton] using z)

lemma initial (B t : ℕ) : NoHit.frequency B t 1 0 = prediction B t := by
  rw [NoHit.frequency,prediction,NoHit.same]
  apply congrArg (avg (modulus B))
  funext x
  rw [singles]
  change flag _ = flag (blocked B t x)
  apply congrArg flag
  exact propext ⟨fun h i p l => h i p l (by positivity),fun h i p l _ => h i p l⟩

lemma complete (cy : cycle B T) : prediction B T = NoHit.bottom B 1 := by
  rw [← initial,NoHit.frequency,NoHit.bottom]
  apply congrArg (avg (modulus B))
  funext x
  rw [NoHit.silent,NoHit.upper,NoHit.compressed cy,one_mul]
  apply congrArg flag
  apply propext
  apply not_congr
  exact ⟨fun ⟨s,m,_⟩ => ⟨s,m⟩,fun ⟨s,m⟩ => by
    obtain ⟨i,rfl⟩ := card_eq_one.mp (layer_mem.mp (mem_filter.mp m).1).2
    exact ⟨_,m,by simp only [value,sum_singleton];positivity⟩⟩

#print axioms initial
#print axioms complete

end
end FirstWeights
