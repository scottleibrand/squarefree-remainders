import Base
open Finset
namespace Radar
abbrev Sites := Finset ℕ
abbrev Rel := ℕ → ℕ → Prop
variable (g : Rel) [DecidableRel g]
def edges (S : Sites) := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ g p.1 p.2
def adj (S : Sites) (x : ℕ) := S.filter (g x)
def free (S : Sites) := ∀ x ∈ S, ∀ y ∈ S, ¬g x y
def incident (S : Sites) (x : ℕ) :=
  (adj g S x).image fun y => (min x y, max x y)
variable {g}
theorem charge (sym : ∀ x y, g x y → g y x) (S A : Sites) :
    (edges g S).card ≤ (edges g (S \ A)).card + ∑ x ∈ A, (adj g S x).card := by
  have sub : edges g S ⊆ edges g (S \ A) ∪ A.biUnion (incident g S) := by
    rintro ⟨x,y⟩ hp
    simp only [edges, mem_filter, mem_product] at hp
    obtain ⟨⟨hx,hy⟩,lt,e⟩ := hp
    by_cases xa : x ∈ A
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,xa,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,e⟩,by simp [min_eq_left lt.le,max_eq_right lt.le]⟩⟩)
    by_cases ya : y ∈ A
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,ya,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨hx,sym _ _ e⟩,by simp [min_eq_right lt.le,max_eq_left lt.le]⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,xa⟩,
      mem_sdiff.mpr ⟨hy,ya⟩⟩,lt,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _))
theorem zeroEdges {S : Sites} (h : free g S) : (edges g S).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hp
  simp only [edges,mem_filter,mem_product] at hp
  exact h x hp.1.1 y hp.1.2 hp.2.2
theorem dropOne (sym : ∀ x y, g x y → g y x) (S : Sites) (x : ℕ) :
    (edges g S).card ≤ (edges g (S.erase x)).card + (adj g S x).card := by
  simpa [sdiff_singleton_eq_erase] using charge sym S {x}

theorem mantel (sym : ∀ x y, g x y → g y x) (S B : Sites) (sub : B ⊆ S)
    (hb : free g B) (tri : ∀ x ∈ S, free g (adj g S x)) :
    ∃ a ≤ S.card, B.card ≤ a ∧ (edges g S).card ≤ (S.card-a)*a := by
  classical
  let U := S.powerset.filter (free g)
  have bu : B ∈ U := mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
  obtain ⟨A,ha,ma⟩ := exists_max_image U card ⟨B,bu⟩
  obtain ⟨sa,fa⟩ := mem_filter.mp ha
  have asub := mem_powerset.mp sa
  refine ⟨A.card,card_le_card asub,ma B bu,?_⟩
  have z : free g (S \ (S \ A)) := by
    simpa [Finset.sdiff_sdiff_eq_self asub] using fa
  have c := charge sym S (S \ A)
  rw [zeroEdges z,zero_add] at c
  have d := sum_le_card_nsmul (S \ A) (fun x => (adj g S x).card) A.card (by
    intro x hx
    exact ma _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),tri x (mem_sdiff.mp hx).1⟩))
  simpa [card_sdiff_of_subset asub] using c.trans d

variable {V : Sites} {D : ℕ} {p : ℕ → Prop} [DecidablePred p]
structure Rules (g : Rel) [DecidableRel g] (p : ℕ → Prop) [DecidablePred p] (V : Sites) (D : ℕ) : Prop where
  sym : ∀ x y, g x y → g y x
  tri : ∀ S ⊆ V, ∀ x ∈ S, free g (adj g S x)
  cover : ∀ S ⊆ V, free g (S.filter fun x => ¬p x)
  peel : ∀ S ⊆ V, (S.filter p).Nonempty → ∃ x ∈ S.filter p,
    (adj g S x).card + (S.filter p).card ≤ D+1

theorem stepCards {S : Sites} {x : ℕ} (hx : x ∈ S.filter p) :
    S.card = (S.erase x).card+1 ∧ (S.filter p).card = ((S.erase x).filter p).card+1 ∧
    ((S.erase x).filter (fun i => ¬ p i)) = S.filter (fun i => ¬p i) := by
  obtain ⟨xs,px⟩ := mem_filter.mp hx
  refine ⟨(card_erase_add_one xs).symm,?_,?_⟩
  · rw [filter_erase];exact (card_erase_add_one hx).symm
  · rw [filter_erase,erase_eq_of_notMem (by simp [px])]

theorem total (h : Rules g p V D) (S : Sites) (ss : S ⊆ V) :
    2*(edges g S).card + (S.filter p).card^2 ≤ (2*D+1)*(S.filter p).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : (S.filter p).Nonempty
    · obtain ⟨x,hx,b⟩ := h.peel S ss ne
      have xs := (mem_filter.mp hx).1
      have ind := ih _ (erase_ssubset xs) ((erase_subset _ _).trans ss)
      have z := dropOne h.sym S x
      rw [(stepCards hx).2.1] at b ⊢
      nlinarith
    · have eq : (S.filter fun x => ¬ p x) = S := by
        apply filter_true_of_mem; exact fun x hx px => ne ⟨x,mem_filter.mpr ⟨hx,px⟩⟩
      have f := h.cover S ss
      rw [eq] at f
      simp [zeroEdges f,not_nonempty_iff_eq_empty.mp ne]

theorem peelBound (h : Rules g p V D) (S : Sites) (ss : S ⊆ V) (lim : S.card ≤ 2*D) :
    ∃ a ≤ S.card, min D (S.filter fun x => ¬p x).card ≤ a ∧
      (edges g S).card + (S.card-D).choose 2 ≤ (S.card-a)*a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ D
    · obtain ⟨a,ha,hb,hc⟩ := mantel h.sym S _ (filter_subset _ S) (h.cover _ ss) (h.tri _ ss)
      exact ⟨a,ha,(min_le_right _ _).trans hb,by simpa [Nat.sub_eq_zero_of_le small] using hc⟩
    by_cases large : D ≤ (S.filter fun x => ¬p x).card
    · refine ⟨D, by omega, min_le_left _ _, ?_⟩
      let k := (S.filter p).card
      let d := S.card-D
      have ct := card_filter_add_card_filter_not (s := S) p
      have kd : k ≤ d := by unfold k d; omega
      have dd : d ≤ D := by unfold d; omega
      have pos : d > 0 := by unfold d; omega
      have t := total h S ss
      change 2*(edges g S).card + k^2 ≤ (2*D+1)*k at t
      have z : 2*(edges g S).card + d*(d-1) ≤ 2*(d*D) := by
        rw [Nat.mul_sub,Nat.mul_one]
        have w : d ≤ d*d := by nlinarith
        have b : 2*(edges g S).card + d*d ≤ 2*(d*D) + d := by
          obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le kd
          obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le dd
          rw [hv,hu] at t ⊢
          nlinarith
        omega
      rw [Nat.choose_two_right]
      change (edges g S).card + d*(d-1)/2 ≤ d*D
      omega
    by_cases ne : (S.filter p).Nonempty
    · obtain ⟨x,hx,b⟩ := h.peel S ss ne
      have xs := (mem_filter.mp hx).1
      obtain ⟨step,_,eq⟩ := stepCards hx
      obtain ⟨a,ha,hb,hc⟩ := ih _ (erase_ssubset xs) ((erase_subset _ _).trans ss) (by omega)
      rw [eq] at hb
      refine ⟨a,by omega,hb,?_⟩
      have ct := card_filter_add_card_filter_not (s := S) p
      have diff : S.card-D = (S.erase x).card-D+1 := by omega
      rw [diff,Nat.choose_succ_succ,Nat.choose_one_right,show S.card-a = (S.erase x).card-a+1 by omega, Nat.add_mul,one_mul]
      have z := dropOne h.sym S x
      change (edges g S).card + (((S.erase x).card-D) + ((S.erase x).card-D).choose 2) ≤ _
      rw [min_eq_right (le_of_not_ge large)] at hb
      omega
    · have eq : (S.filter fun x => ¬p x) = S := by
        apply filter_true_of_mem; exact fun x hx px => ne ⟨x,mem_filter.mpr ⟨hx,px⟩⟩
      have f := h.cover _ ss
      rw [eq] at f
      refine ⟨D,by omega,min_le_left _ _,?_⟩
      rw [zeroEdges f,zero_add,Nat.choose_two_right]
      have z := Nat.mul_le_mul_left (S.card-D) (show S.card-D-1 ≤ D by omega)
      omega

def optimum (m D : ℕ) :=
  let h := min m (2*D)
  h*h/4 - (h-D).choose 2

theorem upper (h : Rules g p V D) : (edges g V).card ≤ optimum V.card D := by
  unfold optimum
  dsimp only
  by_cases le : V.card ≤ 2*D
  · rw [min_eq_left le]
    obtain ⟨a,ha,_,b⟩ := peelBound h V (by rfl) le
    have sq : (V.card-a)*a*4 ≤ V.card*V.card := by
      let k := V.card-a
      have eq : V.card = k+a := by omega
      change k*a*4 ≤ _
      rw [eq]
      nlinarith [Nat.mul_self_le_mul_self (show min k a ≤ max k a by omega),
        sq_nonneg ((k : ℤ) - a)]
    omega
  · rw [min_eq_right (by omega),show 2*D-D = D by omega,Nat.choose_two_right]
    have t := total h V (by rfl)
    have b : 2*(edges g V).card ≤ D*D+D := by
      let k := (V.filter p).card
      change 2*(edges g V).card + k^2 ≤ (2*D+1)*k at t
      rcases le_or_gt k D with kl|kl
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le kl
        rw [hd] at t ⊢
        nlinarith
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le kl
        rw [show k = D+1+d by omega] at t
        nlinarith
    rw [show 2*D*(2*D) = D*D*4 by ring,Nat.mul_div_cancel _ (by decide : 0<4),Nat.mul_sub,Nat.mul_one]
    have pos : D ≤ D*D := by nlinarith
    have q := Nat.div_mul_le_self (D*D-D) 2
    apply Nat.le_sub_of_add_le
    omega
end Radar
