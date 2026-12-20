import Defs
import Fast53
import Fast59
import Fast61
import Fast67
import Fast71
import Fast73
import Fast79
import Fast83
import Fast89

/-! Translate the finite predicate to Tyler B. Hughes's actual maxima.
The definitions and mathematical proofs in Defs are upstream code.
Only the list of imports has been narrowed. -/
namespace GoldbachResidueCoverings

theorem of_exact {y z : ℕ} (hx : Endpoint.Exact y z) :
    zStar y = z ∧ ZStrict y = z := by
  obtain ⟨a,ha⟩ := (hx.2 true).1
  have low : z ≤ ZStrict y := by
    apply le_ZStrict_of_covers (a := a) hx.1.2 hx.1.1
    intro p hp
    obtain ⟨pp,p3,pz⟩ := mem_oddPrimesUpTo.mp hp
    obtain ⟨q,pr,bnd,ne,eq⟩ := ha p ⟨p3,pp⟩ pz
    exact ⟨q,mem_oddPrimesUpTo.mpr ⟨pr.2,pr.1,bnd⟩,ne rfl,eq⟩
  have mid : ZStrict y ≤ zStar y := by
    obtain ⟨v,_,hv⟩ := exists_ZStrict_maximizer y
    rw [← hv]
    exact (strictReach_le_relaxedReach _ _).trans (relaxedReach_le_zStar _ _)
  have high : zStar y ≤ z := by
    rcases zStar_eq_zero_or_odd_prime y with h | ⟨prime,bound⟩
    · rw [h]
      exact Nat.zero_le _
    apply (hx.2 false).2 _ ⟨bound,prime⟩
    obtain ⟨v,_,hv⟩ := exists_zStar_maximizer y
    have covers := relaxedReach_covers y (extendVec y v)
    rw [hv] at covers
    refine ⟨extendVec y v, ?_⟩
    intro p hp hz
    obtain ⟨q,hq,hit⟩ := covers p (mem_oddPrimesUpTo.mpr ⟨hp.2,hp.1,hz⟩)
    obtain ⟨pr,h3,le⟩ := mem_oddPrimesUpTo.mp hq
    exact ⟨q,⟨h3,pr⟩,le,by simp,hit⟩
  exact ⟨Nat.le_antisymm high (low.trans mid), Nat.le_antisymm (mid.trans high) low⟩

theorem both53 : zStar 53 = 607 ∧ ZStrict 53 = 607 :=
  of_exact Endpoint.Y53.exact_53
#print axioms both53

theorem both59 : zStar 59 = 701 ∧ ZStrict 59 = 701 :=
  of_exact Endpoint.Y59.exact_59
#print axioms both59

theorem both61 : zStar 61 = 733 ∧ ZStrict 61 = 733 :=
  of_exact Endpoint.Y61.exact_61
#print axioms both61

theorem both67 : zStar 67 = 857 ∧ ZStrict 67 = 857 :=
  of_exact Endpoint.Y67.exact_67
#print axioms both67

theorem both71 : zStar 71 = 887 ∧ ZStrict 71 = 887 :=
  of_exact Endpoint.Y71.exact_71
#print axioms both71

theorem both73 : zStar 73 = 1049 ∧ ZStrict 73 = 1049 :=
  of_exact Endpoint.Y73.exact_73
#print axioms both73

theorem both79 : zStar 79 = 1201 ∧ ZStrict 79 = 1201 :=
  of_exact Endpoint.Y79.exact_79
#print axioms both79

theorem both83 : zStar 83 = 1277 ∧ ZStrict 83 = 1277 :=
  of_exact Endpoint.Y83.exact_83
#print axioms both83

theorem both89 : zStar 89 = 1373 ∧ ZStrict 89 = 1373 :=
  of_exact Endpoint.Y89.exact_89
#print axioms both89

end GoldbachResidueCoverings
