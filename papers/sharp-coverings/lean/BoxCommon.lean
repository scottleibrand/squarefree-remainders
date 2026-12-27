import BoxTight

namespace Protected
open Finset
noncomputable section

variable {F : Finset ℕ} {a : ℕ → ℕ} {L x : ℕ}

lemma scarce (tight : Tight F a L) (pos : ∀ d ∈ F, 0 < d) (miss : Miss F id a x)
    {U : Finset ℕ} (sub : U ⊆ F) {m : Mark} (s : Mark.safe m x)
    (blocks : ∀ d ∈ U, Mark.blocks m d (a d)) : U.card ≤ L+1 := by
  rcases U.eq_empty_or_nonempty with rfl|non
  · simp
  have r : Miss (F \ U) id a x := fun d h => miss d (mem_sdiff.mp h).1
  obtain ⟨R,e,c⟩ := explain_one (fun d h => pos d (mem_sdiff.mp h).1) r
  have g : Explain F id a x (insert m R) := by
    constructor
    · intro u h
      rcases mem_insert.mp h with rfl|t
      · exact s
      exact e.1 u t
    intro d hd
    by_cases inU : d ∈ U
    · exact ⟨m,mem_insert_self ..,blocks d inU⟩
    obtain ⟨u,hu,b⟩ := e.2 d (mem_sdiff.mpr ⟨hd,inU⟩)
    exact ⟨u,mem_insert_of_mem hu,b⟩
  have card := card_sdiff_of_subset sub
  have z := card_insert_le m R
  have h := card_le_card sub
  have lo := card_pos.mpr non
  have up := tight x _ g (by omega)
  have t : (atPrime (insert m R) 2).card ≤ (insert m R).card := card_filter_le ..
  omega

def binaryAt (F : Finset ℕ) (i : ℕ) := F.filter (fun d => i < d.factorization 2)

lemma shallow (tight : Tight F a L) (pos : ∀ d ∈ F, 0 < d) (miss : Miss F id a x) (i : ℕ) :
    F.card ≤ i + (binaryAt F i).card + L := by
  have g (d) (h : d ∈ F) := find_reason (pos d h).ne' (show ¬x ≡ a d [MOD d] from miss d h)
  choose! m hm using g
  let M := F.image m
  have exp : Explain F id a x M := by
    refine ⟨?_,fun d h => ⟨_,mem_image_of_mem m h,(hm d h).2⟩⟩
    intro r h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact (hm d hd).1
  let V := (atPrime M 2).filter (fun r => r.2.1 < i)
  have inj : Set.InjOn (fun r : Mark => r.2.1) ↑V := by
    rintro ⟨p,j,v⟩ h ⟨q,k,u⟩ h' e
    obtain ⟨c,l⟩ := mem_filter.mp (mem_filter.mp h).1
    obtain ⟨c',l'⟩ := mem_filter.mp (mem_filter.mp h').1
    have w := exp.1 _ c
    have w' := exp.1 _ c'
    simp only [Mark.safe] at w w'
    dsimp at e l l'
    subst p q k
    have : digit 2 j x < 2 := Nat.mod_lt _ (by decide)
    have : u = v := by omega
    subst u
    rfl
  have low : V.card ≤ i := by
    rw [←card_image_of_injOn inj]
    refine (card_le_card (show V.image (fun r => r.2.1) ⊆ range i from ?_)).trans_eq (card_range i)
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp hr).2
  have sub : atPrime M 2 ⊆ V ∪ (binaryAt F i).image m := by
    intro r hr
    by_cases g : r.2.1 < i
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,g⟩)
    obtain ⟨w,v⟩ := mem_filter.mp hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp w
    have z := (hm d hd).2.2.1
    rw [v] at z
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hd,lt_of_le_of_lt (le_of_not_gt g) z⟩))
  have bound := (card_le_card sub).trans (card_union_le ..)
  exact (tight x _ exp card_image_le).trans
    (Nat.add_le_add (bound.trans (Nat.add_le_add low card_image_le)) le_rfl)

def common (F : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) :=
  ∀ x y, Miss F id a x → Miss F id a y → x ≡ y [MOD 2^k]

theorem shared (tight : Tight F a L) (pos : ∀ d ∈ F, 0 < d) :
    common F a (F.card - (3*L+2)) := by
  intro x y mx my
  rw [digits_iff]
  intro i hi
  by_contra ne
  let V := binaryAt F i
  let parts := fun z => V.filter (fun d => digit 2 i (a d) ≠ digit 2 i z)
  have sub : V ⊆ parts x ∪ parts y := by
    intro d hd
    simp only [parts,mem_union,mem_filter,hd,true_and]
    by_contra! h
    exact ne (h.1.symm.trans h.2)
  have small (z) (m : Miss F id a z) : (parts z).card ≤ L+1 := by
    let u := 1 - digit 2 i z
    have z2 : digit 2 i z < 2 := Nat.mod_lt _ (by decide)
    have safe : Mark.safe (2,i,u) z := by
      simp only [Mark.safe,u]
      omega
    apply scarce tight pos m (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) safe
    intro d hd
    obtain ⟨h,t⟩ := mem_filter.mp hd
    have e := (mem_filter.mp h).2
    have mem := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) e))
    refine ⟨mem,e,?_⟩
    have : digit 2 i (a d) < 2 := Nat.mod_lt _ (by decide)
    dsimp [u]
    omega
  have up := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (small x mx) (small y my)))
  have b := shallow tight pos mx i
  unfold V at up
  omega

#print axioms shared
end
end Protected
