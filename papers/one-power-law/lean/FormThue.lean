import FormRoots

/-! Explicit many-solution test for homogeneous binary forms of
arbitrary positive degree. High multiplicity forces a pure power. -/
namespace Binary
open Finset
open scoped Classical

def Pure (n : ℕ) (F : Fn) (K : ℤ) :=
  ∃ (v : Vec) (t : ℤ), v ≠ 0 ∧ t ≠ 0 ∧ ∀ z : Vec, t^n*F z = K*(wedge v z)^n

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn}
  {n J : ℕ} {K : ℤ}

lemma wedge_eq (x y : Vec) : wedge (y-x) x = wedge y x := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma on_level (hf : Hom n F) (ne : ¬Pure n F K) (inj : distinct p S)
    (pr : ∀ i ∈ S, p i ≠ 0) (level : ∀ i ∈ S, F (p i) = K)
    {v : Vec} {t : ℤ} (vn : v ≠ 0) (tn : t ≠ 0) (line : ∀ i ∈ S, wedge v (p i) = t) :
    S.card ≤ n := by
  by_contra! many
  apply ne
  refine ⟨v,t,vn,tn,?_⟩
  let G := fun z => t^n*F z - K*(wedge v z)^n
  have hg : Hom n G := (hf.scale _).sub (((hom_wedge v).power _).scale _)
  have zero (i) (hi : i ∈ S) : G (p i) = 0 := by
    unfold G
    rw [level i hi,line i hi]
    ring
  exact fun z => sub_eq_zero.mp (identity hg pr zero inj many z)

theorem differences (hf : Hom n F) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (pr : ∀ i ∈ S, p i ≠ 0) (inj : distinct p S)
    (level : ∀ i ∈ S, F (p i) = K)
    (eq : ∀ i ∈ S, ∀ j ∈ S, F (p i-p j) = 0) :
    S.card ≤ 1+n^2 := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  let T := S.erase i
  let q := fun j => p j - p i
  have sub : T ⊆ S := erase_subset ..
  have nz (j) (hj : j ∈ T) : wedge (q j) (p i) ≠ 0 := by
    unfold q
    rw [wedge_eq]
    exact fun e => (mem_erase.mp hj).1 (inj j (sub hj) i hi e)
  have live (j) (hj : j ∈ T) : q j ≠ 0 := by
    intro e
    apply nz j hj
    simp [e,wedge]
  have few : T.card ≤ n*n := by
    apply roots (p:=q) hf ⟨p i,fun e => kn ((level i hi).symm.trans e)⟩ live
      (fun j hj => eq j (sub hj) i hi)
    intro j hj U hu l
    have s := hu.trans sub
    exact on_level hf ne (fun a ha b hb => inj a (s ha) b (s hb))
      (fun a ha => pr a (s ha)) (fun a ha => level a (s ha)) (live j hj)
      (nz j hj) (fun a ha => sub_eq_zero.mp ((wedge_sub ..).symm.trans (l a ha)))
  unfold T at few
  rw [card_erase_of_mem hi] at few
  rw [sq]
  omega

def limit (n J N : ℕ) := (1+n^2)*(regions J)^n*N.divisors.card^n

theorem thue (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (pr : ∀ i ∈ S, IsCoprime (p i).1 (p i).2)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : distinct p S) (level : ∀ i ∈ S, F (p i) = K) :
    S.card ≤ limit n J K.natAbs := by
  apply arithmetic hf (Int.natAbs_ne_zero.mpr kn) pr
    (fun i hi => by rw [level i hi]; simp)
  intro T ht md
  have hit (i) (hi : i ∈ T) : 1*(F (p i)).natAbs ≤ K.natAbs := by
    rw [one_mul,level i (ht hi)]
  apply arch hf (fun i h => vp i (ht h)) (fun i a j b => small i (ht a) j (ht b)) hit
  intro U hu bd
  have sub := hu.trans ht
  apply differences hf ne kn (fun i h => by
    have t := vp i (sub h)
    exact fun e => t.ne' (congrArg Prod.snd e))
    (fun i a j b => inj i (sub a) j (sub b)) (fun i a => level i (sub a))
  intro i hi j hj
  by_contra h
  have d := Int.natAbs_le_of_dvd_ne_zero (md i (hu hi) j (hu hj)) h
  rw [Int.natAbs_natCast] at d
  have e := bd i hi j hj
  rw [factor,ite_eq_right dp.ne',mul_one] at e
  have := Int.natAbs_pos.mpr kn
  omega

end Binary
