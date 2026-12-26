import Geometry
open Finset
namespace Radar
theorem pairs (k : ℕ) : ((range k ×ˢ range k).filter fun p => p.2 < p.1).card = k.choose 2 := by
  rw [card_filter,sum_product,Nat.choose_two_right,← sum_range_id]
  refine sum_congr rfl fun i hi => ?_
  have e : (range k).filter (fun j => j < i) = range i := by
    ext j
    simp only [mem_filter,mem_range]
    have := mem_range.mp hi
    omega
  simp only [← card_filter,e,card_range]

theorem rectangle (a b D : ℕ) (_ad : a ≤ D) (_bd : b ≤ D) :
    a*b - (a+b-D).choose 2 ≤
      ((range a ×ˢ range b).filter fun p => p.1+p.2 < D).card := by
  let U := range a ×ˢ range b
  let k := a+b-D
  have bad : (U.filter fun p => ¬p.1+p.2 < D).card ≤ k.choose 2 := by
    rw [← pairs]
    apply card_le_card_of_injOn (fun p => (p.2+a-D,a-1-p.1))
    · rintro ⟨i,j⟩ h
      simp only [U,mem_coe,mem_filter,mem_product,mem_range] at h
      simp only [mem_coe,mem_filter,mem_product,mem_range]
      unfold k;omega
    rintro ⟨i,j⟩ h ⟨i',j'⟩ h' eq
    simp only [U,mem_coe,mem_filter,mem_product,mem_range,Prod.mk.injEq] at h h' eq ⊢
    omega
  have z := card_filter_add_card_filter_not (s := U) (fun p => p.1+p.2 < D)
  have u : U.card = a*b := by simp [U]
  change a*b - k.choose 2 ≤ (U.filter fun p => p.1+p.2 < D).card
  omega

theorem solid {r M L x y : ℕ} (endpt : L+r=M) (xy : x<y)
    (l : x ≤ r) (m : y ≤ x+r) (n : L ≤ y+r) :
    link (range r) M L x y := by
  refine ⟨xy.ne,?_⟩
  intro z hz
  have zm := mem_range.mp hz
  have take (u : ℕ) (uz : u ≤ z) (zu : z < u+r) : z ∈ move (range r) u :=
    mem_image.mpr ⟨z-u,mem_range.mpr (by omega),by omega⟩
  simp only [mem_union,base]
  by_cases a : z < r
  · exact Or.inl (Or.inl (Or.inl (mem_range.mpr a)))
  by_cases b : z < x+r
  · exact Or.inl (Or.inr (take x (by omega) b))
  by_cases c : z < y+r
  · exact Or.inr (take y (by omega) c)
  exact Or.inl (Or.inl (Or.inr (take L (by omega) (by omega))))

theorem splitProduct (h : ℕ) : h*h/4 = (h/2)*(h-h/2) := by
  obtain ⟨k,hk⟩ : ∃ k, h=2*k ∨ h=2*k+1 := ⟨h/2,by omega⟩
  rcases hk with e|e
  · rw [show h/2=k by omega,show h-k=k by omega,e,show 2*k*(2*k)=4*(k*k) by ring]
    omega
  · rw [show h/2=k by omega,show h-k=k+1 by omega,e,show (2*k+1)*(2*k+1)=4*(k*(k+1))+1 by ring]
    omega

theorem attain (m r M : ℕ) (few : 2 ≤ m) (room : m+r+1 ≤ M)
    (big : 3*r < M) (small : M ≤ 4*r) :
    ∃ T : Sites, T ⊆ Ioo 0 (M-r) ∧ T.card = m ∧
    (edges (link (range r) M (M-r)) T).card = optimum m (4*r+1-M) ∧
    link (range r) M (M-r) r (M-2*r) ∧ r ∈ T ∧ M-2*r ∈ T := by
  let D := 4*r+1-M
  let h := min m (2*D)
  let a := h/2
  let b := h-a
  have dd : D ≤ r := by omega
  have ad : a ≤ D := by omega
  have bd : b ≤ D := by omega
  have ah : a+b=h := by omega
  let U := (range a).image (fun i => r-i) ∪ (range b).image (fun j => M-2*r+j)
  have us : U ⊆ Ioo 0 (M-r) := by
    intro z hz
    simp only [U,mem_union,mem_image,mem_range] at hz
    rw [mem_Ioo]
    rcases hz with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩ <;> omega
  have uc : U.card ≤ m := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_range,card_range];omega
  obtain ⟨T,ut,ts,tc⟩ := exists_subsuperset_card_eq us uc (by rw [Nat.card_Ioo];omega)
  have lt : r ∈ T := ut (mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))
  have rt : M-2*r ∈ T := ut (mem_union_right _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩))
  refine ⟨T,ts,tc,le_antisymm (by simpa [tc] using exactUpper (range r) T M (M-r) (by simpa)) ?_,
    solid (by omega) (by omega) le_rfl (by omega) (by omega),lt,rt⟩
  have eq : optimum m D = a*b - (a+b-D).choose 2 := by
    change h*h/4 - (h-D).choose 2 = _
    rw [ah,splitProduct]
  rw [eq]
  refine (rectangle a b D ad bd).trans ?_
  apply card_le_card_of_injOn (fun p => (r-p.1,M-2*r+p.2))
  · rintro ⟨i,j⟩ hp
    simp only [mem_coe,mem_filter,mem_product,mem_range] at hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ut (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hp.1.1,rfl⟩)),
      ut (mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr hp.1.2,rfl⟩))⟩,?_,?_⟩
    · dsimp only;omega
    · dsimp only;apply solid <;> omega
  rintro ⟨i,j⟩ h1 ⟨u,v⟩ h2 eq
  simp only [mem_coe,mem_filter,mem_product,mem_range,Prod.mk.injEq] at h1 h2 eq ⊢
  omega
end Radar
