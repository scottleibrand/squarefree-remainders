import RangeConclusion

/-! Close to a power of two, using almost every position forces the top
position to be absent. Complementing the remaining choices then turns
subtraction into addition on a layer of fixed order. -/
namespace Buffer
open Finset BinaryLayer PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h r n u : ℕ} {s : Finset ℕ}

lemma minimum_value (sub : s ⊆ slots h) {l : ℕ} (sz : l+1 ≤ s.card) :
    2^(l+1) ≤ value s := by
  by_contra! small
  have inc : s ⊆ slots l := by
    intro i hi
    refine slots_mem.mpr ⟨(slots_mem.mp (sub hi)).1,?_⟩
    by_contra! gt
    have term : 2^i ≤ value s := single_le_sum (f:=fun j : ℕ => (2:ℕ)^j)
      (fun _ _ => Nat.zero_le _) hi
    exact small.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gt).trans term)
  have := card_le_card inc
  rw [slots_card] at this
  omega

lemma mirror_layer (lt : r+1 < h) (small : u ≤ 2^(h-r-1))
    (form : n = 2^(h+1)+u) :
    viable (h+1) (h-r) n = layer h (h-r) := by
  ext s
  rw [viable,mem_filter,layer_mem,layer_mem]
  constructor
  · rintro ⟨⟨inc,len⟩,low⟩
    refine ⟨lower_slots inc ?_,len⟩
    intro top
    let t := s.erase (h+1)
    have a : value t + 2^(h+1) = value s :=
      sum_erase_add _ (fun j : ℕ => (2:ℕ)^j) top
    have sz : t.card = h-r-1 := (card_erase_of_mem top).trans (by rw [len])
    have big : 0 < h-r-1 := by omega
    have lim := minimum_value ((erase_subset (h+1) s).trans inc)
      (l:=h-r-1-1) (by change _ ≤ t.card;omega)
    rw [Nat.sub_add_cancel big] at lim
    change _ ≤ value t at lim
    omega
  · rintro ⟨inc,len⟩
    exact ⟨⟨inc.trans (slots_mono (by omega)),len⟩,(small_value inc).trans_le (by omega)⟩

lemma reflected (form : n = 2^(h+1)+u) (sub : s ⊆ slots h) :
    n-value s = (u+2) + value (slots h \ s) := by
  have a := (WeightCounts.complement sub).2
  have b := (WeightCounts.complement sub).1
  have c := (WeightCounts.full_info h).1
  omega

lemma possible (odd : Odd n) (k : ℕ) :
    D k n = (viable (H n) k n).card := by
  rw [D,H,LayerStatement.elig_eq,possible_count odd]

lemma opposite (lt : r+1 < h) (small : u ≤ 2^(h-r-1)) (form : n = 2^(h+1)+u)
    (odd : Odd n) (ht : H n = h+1) :
    D (h-r) n = h.choose r ∧
    U (h-r) n = (PlusRow.subs r (u+2) (slots h)).card := by
  have eq := mirror_layer lt small form
  constructor
  · rw [possible odd,ht,eq,layer_card,Nat.choose_symm (show r ≤ h by omega)]
  rw [same,LayerStatement.wins_eq,good,ht,eq,PlusRow.subs]
  apply card_bij (fun s _ => slots h \ s)
  · intro s hs
    obtain ⟨hs,sq⟩ := mem_filter.mp hs
    obtain ⟨inc,len⟩ := layer_mem.mp hs
    rw [reflected form inc] at sq
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset inc,slots_card,len];omega⟩,sq⟩
  · intro s hs t ht eq
    have a := (layer_mem.mp (mem_filter.mp hs).1).1
    have b := (layer_mem.mp (mem_filter.mp ht).1).1
    exact (Finset.sdiff_sdiff_eq_self a).symm.trans
      ((congrArg (fun z => slots h \ z) eq).trans (Finset.sdiff_sdiff_eq_self b))
  intro t ht
  obtain ⟨ht,sq⟩ := mem_filter.mp ht
  obtain ⟨inc,len⟩ := mem_powersetCard.mp ht
  have a : slots h \ (slots h \ t) = t := Finset.sdiff_sdiff_eq_self inc
  refine ⟨slots h \ t,mem_filter.mpr ⟨layer_mem.mpr ⟨sdiff_subset,?_⟩,?_⟩,a⟩
  · rw [card_sdiff_of_subset inc,slots_card,len]
  · rwa [reflected form sdiff_subset,a]

#print axioms opposite
end
end Buffer
