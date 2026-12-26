import Attain
import Code
open Finset
namespace Radar
/-- Positions in T are the interior transmitters. The two endpoints 0,L are implicit. -/
structure Layout (R T : Sites) (L M : ℕ) : Prop where
  inside : T ⊆ Ioo 0 L
  full : valid R T L M

theorem hitMono {R A T : Sites} {L z : ℕ} (sub : A ⊆ T) (hz : hit R A L z) :
    hit R T L z := by
  rcases hz with b|⟨x,hx,h⟩
  · exact Or.inl b
  · exact Or.inr ⟨x,sub hx,h⟩

theorem two {R T : Sites} {L M x y : ℕ} (d : Layout R T L M)
    (hx : x ∈ T) (hy : y ∈ T) (ne : x ≠ y) :
    valid R {x,y} L M ↔ link R M L x y := by
  have pair (z : ℕ) : hit R {x,y} L z ↔ z ∈ base R L ∪ move R x ∪ move R y := by
    simp [hit]
  constructor
  · exact fun v => ⟨ne,fun z hz => (pair z).mp ((v z).mpr (mem_range.mp hz))⟩
  · exact fun e z => ⟨fun h => (d.full z).mp (hitMono (by intro k hk; simp only [mem_insert,mem_singleton] at hk; rcases hk with rfl|rfl <;> assumption) h),
      fun h => (pair z).mpr (e.2 (mem_range.mpr h))⟩

theorem edgeCount {R T : Sites} {L M : ℕ} (d : Layout R T L M) :
    (edges (link R M L) T).card = (words R T L M 2).card := by
  apply card_bij (fun p _ => ({p.1,p.2} : Sites))
  · rintro ⟨x,y⟩ hp
    simp only [edges,mem_filter,mem_product] at hp
    obtain ⟨⟨hx,hy⟩,lt,e⟩ := hp
    exact word.mpr ⟨⟨by intro k hk; simp only [mem_insert,mem_singleton] at hk; rcases hk with rfl|rfl <;> assumption,card_eq_two.mpr ⟨x,y,lt.ne,rfl⟩⟩,(two d hx hy lt.ne).mpr e⟩
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq eq
    have x' : x ∈ ({u,v} : Sites) := eq ▸ (show x ∈ ({x,y} : Sites) by simp)
    have y' : y ∈ ({u,v} : Sites) := eq ▸ (show y ∈ ({x,y} : Sites) by simp)
    simp only [edges,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq] at hp hq x' y' ⊢
    omega
  intro A hA
  obtain ⟨⟨sub,sz⟩,ok⟩ := word.mp hA
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
  have hx := sub (show x ∈ ({x,y} : Sites) by simp)
  have hy := sub (show y ∈ ({x,y} : Sites) by simp)
  have e := (two d hx hy ne).mp ok
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt,e⟩,rfl⟩
  · exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,lt,flipLink e⟩,by simp [pair_comm]⟩

theorem four (n r M : ℕ) (hn : 4 ≤ n) (room : n+r ≤ M+1)
    (big : 3*r < M) (small : M ≤ 4*r) :
    (∀ R T L, Layout R T L M → R.card = r → T.card+2 = n →
      (words R T L M 2).card ≤ optimum (n-2) (4*r+1-M)) ∧
    (∃ T, Layout (range r) T (M-r) M ∧ T.card+2=n ∧
      (words (range r) T (M-r) M 2).card = optimum (n-2) (4*r+1-M)) := by
  constructor
  · intro R T L d hr ht
    rw [← edgeCount d,← ht,Nat.add_sub_cancel,← hr]
    exact exactUpper _ _ _ _ (by omega)
  obtain ⟨T,ts,tc,c,e,lt,rt⟩ := attain (n-2) r M (by omega) (by omega) big small
  have lay : Layout (range r) T (M-r) M := by
    refine ⟨ts,?_⟩
    intro z
    constructor
    · intro hz
      simp only [hit,base,mem_union,move,mem_image,mem_range] at hz
      rcases hz with (h|⟨w,hw,ew⟩)|⟨x,hx,w,hw,ew⟩
      · omega
      · omega
      · have := mem_Ioo.mp (ts hx);omega
    intro hz
    have v := e.2 (mem_range.mpr hz)
    simp only [mem_union] at v
    rcases v with (h|h)|h
    · exact Or.inl h
    · exact Or.inr ⟨r,by assumption,h⟩
    · exact Or.inr ⟨M-2*r,by assumption,h⟩
  exact ⟨T,lay,by omega,(edgeCount lay).symm.trans c⟩
end Radar
