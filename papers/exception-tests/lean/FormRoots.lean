import FormArch

/-! Projective root counting by removing a linear factor.
The chosen root need not be primitive. -/
namespace Binary
open Finset
open scoped Classical

variable {F : Fn} {n : ℕ} {v : Vec}

lemma remove_root (hf : Hom (n+1) F) (ne : v ≠ 0) (z : F v = 0) :
    ∃ G : Fn, Hom n G ∧ ∀ x, F x = 0 ↔ wedge v x = 0 ∨ G x = 0 := by
  by_cases b : v.2 = 0
  · have a : v.1 ≠ 0 := fun e => ne (Prod.ext e b)
    obtain ⟨G,hg,e⟩ := divide (c:=v.1) (a:=0) (b:=-1) (v:=v) hf fst
      (fun y => by ring) (fun y => by unfold wedge;ring)
    exact ⟨G,hg,fun x => by simpa [z,a,mul_eq_zero] using (iff_of_eq (congrArg (fun k : ℤ => k = 0) (e x)))⟩
  obtain ⟨G,hg,e⟩ := second_divide hf v
  exact ⟨G,hg,fun x => by simpa [z,b,mul_eq_zero] using (iff_of_eq (congrArg (fun k : ℤ => k = 0) (e x)))⟩

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {B : ℕ}

theorem roots (hf : Hom n F) (nz : ∃ x, F x ≠ 0)
    (pr : ∀ i ∈ S, p i ≠ 0) (z : ∀ i ∈ S, F (p i) = 0)
    (line : ∀ i ∈ S, ∀ T ⊆ S, (∀ j ∈ T, wedge (p i) (p j) = 0) → T.card ≤ B) :
    S.card ≤ n*B := by
  induction n generalizing F S with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
      hx ((const_eq hf x (p i)).trans (z i hi)))
    simp [empty]
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
    · simp [e]
    obtain ⟨G,hg,f⟩ := remove_root hf (pr i hi) (z i hi)
    let W := fun j => wedge (p i) (p j) = 0
    let T := S.filter fun j => ¬W j
    have sub : T ⊆ S := filter_subset ..
    obtain ⟨x,hx⟩ := nz
    have gn : G x ≠ 0 := fun e => hx ((f x).mpr (.inr e))
    have l : T.card ≤ n*B := ih hg ⟨x,gn⟩ (fun j hj => pr j (sub hj))
      (fun j hj => ((f _).mp (z j (sub hj))).resolve_left (mem_filter.mp hj).2)
      (fun j hj U hu => line j (sub hj) U (hu.trans sub))
    have r : (S.filter W).card ≤ B :=
      line i hi _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    rw [← card_filter_add_card_filter_not (s:=S) W,Nat.succ_mul,add_comm]
    exact Nat.add_le_add l r

def distinct (p : ι → Vec) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, wedge (p i) (p j) = 0 → i = j

theorem identity (hf : Hom n F) (pr : ∀ i ∈ S, p i ≠ 0)
    (z : ∀ i ∈ S, F (p i) = 0) (inj : distinct p S) (many : n < S.card) :
    ∀ x, F x = 0 := by
  by_contra! ne
  have l := roots (B:=1) hf ne pr z (fun i hi T ht h =>
    card_le_one.mpr (fun j hj k hk =>
      (inj i hi j (ht hj) (h j hj)).symm.trans (inj i hi k (ht hk) (h k hk))))
  exact many.not_ge (by simpa using l)

end Binary
