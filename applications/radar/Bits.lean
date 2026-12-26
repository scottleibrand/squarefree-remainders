import Four
open Finset
namespace Radar

theorem smallCodes {R T : Sites} {L M q : ℕ} (n : T.card = 23) (small : q ≤ 4) :
    (words R T L M q).card ≤ 8855 := by
  have h : (words R T L M q).card ≤ (T.powersetCard q).card := card_filter_le _ _
  rw [card_powersetCard,n] at h
  have calcBound : ∀ j : Fin 5, Nat.choose 23 j.val ≤ 8855 := by decide +kernel
  exact h.trans (calcBound ⟨q,by omega⟩)

theorem atUnit {A : Sites} (z : ℕ) (v : valid (range 531) A 1063 1594)
    (l : 531 ≤ z) (h : z < 1063) : ∃ x ∈ A, x ≤ z ∧ z < x+531 := by
  have hit' := (v z).mpr (by omega)
  simp only [hit,base,move,mem_union,mem_image,mem_range] at hit'
  rcases hit' with (a|⟨w,_,e⟩)|⟨x,hx,r,hr,er⟩
  · omega
  · omega
  · exact ⟨x,hx,by omega,by omega⟩

theorem unitMax {T : Sites} (n : T.card = 23) :
    (words (range 531) T 1063 1594 5).card ≤ 32395 := by
  let U := T.filter (fun x => x ≤ 531)
  let V := T.filter (fun x => ¬x ≤ 531)
  let C := words (range 531) T 1063 1594 5
  have ct : U.card + V.card = 23 := (card_filter_add_card_filter_not _).trans n
  have bad : Disjoint (U.powersetCard 5) (V.powersetCard 5) := by
    apply disjoint_left.mpr
    intro A hu hv
    obtain ⟨u,sz⟩ := mem_powersetCard.mp hu
    have v := (mem_powersetCard.mp hv).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    exact (mem_filter.mp (v hx)).2 (mem_filter.mp (u hx)).2
  have dis : Disjoint C (U.powersetCard 5 ∪ V.powersetCard 5) := by
    apply disjoint_left.mpr
    intro A ha hb
    have w := (word.mp ha).2
    rcases mem_union.mp hb with hu|hv
    · obtain ⟨x,hx,_,up⟩ := atUnit 1062 w (by decide) (by decide)
      have := (mem_filter.mp ((mem_powersetCard.mp hu).1 hx)).2
      omega
    · obtain ⟨x,hx,lo,_⟩ := atUnit 531 w (by decide) (by decide)
      exact (mem_filter.mp ((mem_powersetCard.mp hv).1 hx)).2 lo
  have sub : C ∪ (U.powersetCard 5 ∪ V.powersetCard 5) ⊆ T.powersetCard 5 :=
    union_subset (filter_subset _ _) (union_subset (powersetCard_mono (filter_subset _ _))
      (powersetCard_mono (filter_subset _ _)))
  have z := card_le_card sub
  rw [card_union_of_disjoint dis,card_union_of_disjoint bad,card_powersetCard,
    card_powersetCard,card_powersetCard,n] at z
  have tab : ∀ a : Fin 24, 1254 ≤ a.val.choose 5 + (23-a.val).choose 5 := by decide +kernel
  have t : 1254 ≤ U.card.choose 5 + V.card.choose 5 := by
    rw [show V.card = 23 - U.card by omega]
    exact tab ⟨U.card,by omega⟩
  have eq : Nat.choose 23 5 = 33649 := by decide +kernel
  change C.card ≤ _
  omega

theorem forced {R T : Sites} {L : ℕ} (n : T.card = 23)
    (lay : Layout R T L 1594) (gap : 1 ∉ R) :
    (words R T L 1594 5).card ≤ 7315 := by
  have ll := card_le_card lay.inside
  rw [Nat.card_Ioo] at ll
  have one {A} (m : A ∈ words R T L 1594 5) : 1 ∈ A := by
    obtain ⟨⟨s,_⟩,v⟩ := word.mp m
    have e := (v 1).mpr (by decide)
    simp only [hit,base,move,mem_union,mem_image] at e
    rcases e with (u|⟨w,_,ew⟩)|⟨x,hx,r,_,er⟩
    · contradiction
    · omega
    · have := mem_Ioo.mp (lay.inside (s hx))
      rwa [show 1=x by omega]
  have le : (words R T L 1594 5).card ≤ ((T.erase 1).powersetCard 4).card := by
    apply card_le_card_of_injOn (fun A => A.erase 1)
    · intro A ha
      have c := (word.mp ha).1
      refine mem_powersetCard.mpr ⟨erase_subset_erase _ c.1,?_⟩
      rw [card_erase_of_mem (one ha),c.2]
    intro A ha B hb e
    have t := congrArg (insert 1 : Sites → Sites) e
    simpa only [insert_erase (one ha),insert_erase (one hb)] using t
  by_cases h : 1 ∈ T
  · rw [card_powersetCard,card_erase_of_mem h,n] at le
    exact le.trans (by decide +kernel)
  · have z : words R T L 1594 5 = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ha =>
      h ((word.mp ha).1.1 (one ha))
    simp [z]

def uniform (d : ℕ) := (range 531).image fun i => d*i
theorem uniformMax {T : Sites} {d L : ℕ} (pos : 0 < d) (n : T.card = 23)
    (lay : Layout (uniform d) T L 1594) :
    (words (uniform d) T L 1594 5).card ≤ 32395 := by
  by_cases hd : d=1
  · have e : uniform d = range 531 := by simp [uniform,hd]
    rw [e] at lay ⊢
    have u := (lay.full (L+530)).mp (Or.inl (mem_union_right _
      (mem_image.mpr ⟨530,mem_range.mpr (by decide),rfl⟩)))
    have v := (lay.full 1593).mpr (by decide)
    have l : L=1063 := by
      simp only [hit,base,mem_union,move,mem_image,mem_range] at v
      rcases v with (a|⟨w,hw,ew⟩)|⟨x,hx,r,hr,er⟩
      · omega
      · omega
      · have := mem_Ioo.mp (lay.inside hx);omega
    rw [l];exact unitMax n
  have gap : 1 ∉ uniform d := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · simp at hi
    have := Nat.mul_le_mul_left d ip
    rw [hi] at this;omega
  exact (forced n lay gap).trans (by decide)
end Radar
