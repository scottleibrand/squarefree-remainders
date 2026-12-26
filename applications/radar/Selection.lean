import Four
open Finset
namespace Radar
def physical (T : Sites) (L : ℕ) : Sites := insert 0 (insert L T)
def sums (R P : Sites) := P.biUnion (move R)
def selections (R P : Sites) (M k : ℕ) :=
  (P.powersetCard k).filter fun S => sums R S = range M

theorem sums_valid (R A : Sites) (L M : ℕ) :
    sums R (physical A L) = range M ↔ valid R A L M := by
  have z : move R 0 = R := by simp [move]
  rw [Finset.ext_iff]
  simp only [sums,physical,mem_biUnion,mem_insert,exists_eq_or_imp,z,valid,hit,base,mem_union,
    mem_range,or_assoc]

theorem endpoints {R T S : Sites} {L M : ℕ} (d : Layout R T L M)
    (pos : 0 < M) (s : S ⊆ physical T L) (eq : sums R S = range M) :
    0 ∈ S ∧ L ∈ S := by
  have every (z : ℕ) (h : z < M) : ∃ x ∈ S, z ∈ move R x :=
    mem_biUnion.mp (show z ∈ sums R S by rw [eq];exact mem_range.mpr h)
  obtain ⟨x,hx,v⟩ := every 0 pos
  obtain ⟨a,_,e⟩ := mem_image.mp v
  obtain ⟨y,hy,u⟩ := every (M-1) (by omega)
  obtain ⟨b,hb,f⟩ := mem_image.mp u
  have high := (d.full (L+b)).mp (Or.inl (mem_union_right _ (mem_image.mpr ⟨b,hb,rfl⟩)))
  have yL : y ≤ L := by
    have hy' := s hy
    simp only [physical,mem_insert] at hy'
    rcases hy' with rfl|rfl|t
    · omega
    · omega
    · exact (mem_Ioo.mp (d.inside t)).2.le
  exact ⟨by rwa [show 0 = x by omega],by rwa [show L = y by omega]⟩

theorem physicalCard {T : Sites} {L : ℕ} (s : T ⊆ Ioo 0 L) (pos : 0 < L) :
    (physical T L).card = T.card+2 := by
  have h0 : 0 ∉ T := fun h => (lt_irrefl _) (mem_Ioo.mp (s h)).1
  have hL : L ∉ T := fun h => (lt_irrefl _) (mem_Ioo.mp (s h)).2
  unfold physical
  rw [card_insert_of_notMem (by simp [pos.ne,h0]),card_insert_of_notMem hL]

theorem count {R T : Sites} {L M : ℕ} (d : Layout R T L M) (pl : 0 < L) (pm : 0 < M)
    (q : ℕ) : (selections R (physical T L) M (q+2)).card = (words R T L M q).card := by
  symm
  apply card_bij (fun A _ => physical A L)
  · intro A ha
    obtain ⟨⟨s,c⟩,v⟩ := word.mp ha
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_insert 0 (insert_subset_insert L s),by rw [physicalCard (s.trans d.inside) pl,c]⟩,
      (sums_valid ..).mpr v⟩
  · intro A ha B hb eq
    have a := ((word.mp ha).1.1).trans d.inside
    have b := ((word.mp hb).1.1).trans d.inside
    ext x
    have w := Finset.ext_iff.mp eq x
    simp only [physical,mem_insert] at w
    by_cases x0 : x=0
    · have na : x ∉ A := fun h => by have := mem_Ioo.mp (a h);omega
      have nb : x ∉ B := fun h => by have := mem_Ioo.mp (b h);omega
      simp [na,nb]
    by_cases xl : x=L
    · have na : x ∉ A := fun h => by have := mem_Ioo.mp (a h);omega
      have nb : x ∉ B := fun h => by have := mem_Ioo.mp (b h);omega
      simp [na,nb]
    simpa [x0,xl] using w
  intro S hS
  obtain ⟨ps,eq⟩ := mem_filter.mp hS
  obtain ⟨sub,c⟩ := mem_powersetCard.mp ps
  obtain ⟨z,l⟩ := endpoints d pm sub eq
  let A := (S.erase 0).erase L
  have s : A ⊆ T := by
    intro x hx
    obtain ⟨xl,hx'⟩ := mem_erase.mp hx
    obtain ⟨x0,xs⟩ := mem_erase.mp hx'
    simpa [physical,x0,xl] using sub xs
  have w : physical A L = S := by
    unfold physical A
    rw [insert_erase (mem_erase.mpr ⟨pl.ne',l⟩),insert_erase z]
  have sz := physicalCard (s.trans d.inside) pl
  rw [w,c] at sz
  exact ⟨A,word.mpr ⟨⟨s,by omega⟩,(sums_valid ..).mp (by rw [w,eq])⟩,w⟩

theorem normalize {R P : Sites} {M : ℕ} (np : 2 ≤ P.card) (pos : 0 < M)
    (eq : sums R P = range M) :
    ∃ T L, Layout R T L M ∧ 0 < L ∧ physical T L = P ∧ T.card + 2 = P.card := by
  have ne := card_pos.mp (show 0 < P.card by omega)
  let L := P.max' ne
  have l : L ∈ P := max'_mem _ _
  have z : 0 ∈ P := by
    obtain ⟨x,hx,v⟩ := mem_biUnion.mp (show 0 ∈ sums R P by rw [eq];exact mem_range.mpr pos)
    obtain ⟨a,_,e⟩ := mem_image.mp v
    rwa [show 0=x by omega]
  have pl : 0 < L := by
    by_contra bad
    have sub : P ⊆ {0} := by
      intro i hi
      have h : i ≤ L := le_max' _ _ hi
      exact mem_singleton.mpr (by omega)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  let T := (P.erase 0).erase L
  have s : T ⊆ Ioo 0 L := by
    intro i hi
    obtain ⟨il,h⟩ := mem_erase.mp hi
    obtain ⟨iz,ip⟩ := mem_erase.mp h
    have : i ≤ L := le_max' _ _ ip
    exact mem_Ioo.mpr (by omega)
  have w : physical T L = P := by
    unfold physical T
    rw [insert_erase (mem_erase.mpr ⟨pl.ne',l⟩),insert_erase z]
  exact ⟨T,L,⟨s,(sums_valid ..).mp (by rw [w,eq])⟩,pl,w,by rw [← w,physicalCard s pl]⟩
end Radar
