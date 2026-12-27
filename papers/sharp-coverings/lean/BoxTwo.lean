import BoxBranch
namespace Protected
open Finset
open scoped Classical
noncomputable section

variable {F : Finset ℕ} {a : ℕ → ℕ} {x K i n : ℕ} {M : Finset Mark}

lemma plain {p : ℕ} (safe : ∀ m ∈ M, Mark.safe m x) : clean (marks M p) p n x := by
  intro j _ h
  obtain ⟨m,hm,e⟩ := mem_image.mp h
  obtain ⟨v,u⟩ := mem_filter.mp hm
  obtain ⟨v,g⟩ := mem_filter.mp v
  apply (safe m v).2
  rw [u,g,e]

lemma transfer {z y p : ℕ} {A : Axis} (g : z ≡ y [MOD p^n]) (h : clean A p n y) :
    clean A p n z := by
  intro j hj
  rw [digit_eq hj g]
  exact h j hj

def efficient (M : Finset Mark) (i d : ℕ) :=
  d.factorization 2 = i+1 ∧
    ∀ p ∈ d.primeFactors, p ≠ 2 → (p-1)*d.factorization p ≤ (atPrime M p).card

/-- Two points in a binary branch. One has the old odd digits. The other
disagrees at every free odd digit and also at the next binary digit. -/
theorem two_points
    (h : common F a K) (pos : ∀ d ∈ F, 0 < d) (size : ∀ d ∈ F, d < n)
    (kn : K < n) (e : Explain (rest F a x K) id a x M) (sx : Miss F id a x)
    (hi : i < K) :
    ∃ d ∈ groupAt F a x i, ∃ f ∈ groupAt F a x i, d = f → efficient M i d := by
  let c := x + 2^i
  let r := c + 2^(i+1)
  have sc : splitAtBit x c i := split_step x i
  have cr : splitAtBit c r (i+1) := split_step c (i+1)
  obtain ⟨y,hy⟩ := alternate (n:=n) e.1
  obtain ⟨u,uc,ux⟩ := realize n (fun _ => x) c
  obtain ⟨v,vr,vy⟩ := realize n y r
  obtain ⟨d,hd,hit⟩ := branch_hit h pos size e sx hi
    (split_transport sc (mod_down (by omega) uc.symm))
    (fun p hp ne => transfer (ux p hp ne) (plain e.1))
  obtain ⟨f,hf,hit'⟩ := branch_hit h pos size e sx hi
    (split_transport (split_chain sc cr) (mod_down (by omega) vr.symm))
    (fun p hp ne => transfer (vy p hp ne) (hy p hp).1)
  refine ⟨d,hd,f,hf,?_⟩
  rintro rfl
  have eq := hit.trans hit'.symm
  obtain ⟨df,ld,_⟩ := mem_filter.mp hd
  have ar (p) := eq.of_dvd (component p (pos _ df).ne')
  have le (p) := ((Nat.factorization_lt p (pos _ df).ne').trans (size d df)).le
  constructor
  · have cv := ((mod_down (le 2) uc).symm.trans (ar 2)).trans (mod_down (le 2) vr)
    exact Nat.le_antisymm (le_of_not_gt fun lt => cr.2 (mod_down lt cv)) ld
  intro p hp ne
  have pf := sub_past (size d df) hp
  have cv := ((mod_down (le p) (ux p pf ne)).symm.trans (ar p)).trans (mod_down (le p) (vy p pf ne))
  exact (hy p pf).2 _ (le p) cv

#print axioms two_points
end
end Protected
