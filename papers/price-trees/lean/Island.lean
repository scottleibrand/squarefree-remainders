import Combine

/-! Each isolated branch can use a fresh origin. This permits cost
addition at a cut whose upper piece has no incoming edge. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {r : Word} {l : List Word} {S R T : Finset Word}

def restrictPrice (p : Word → ℝ) (r i : Word) := p (r++i)

lemma Growth.restrictPrice (H : Growth p) (r) : Growth (Ties.restrictPrice p r) :=
  ⟨fun _ => H.pos _,fun i b => by simpa [Ties.restrictPrice] using H.lower (r++i) b,
    fun i b => by simpa [Ties.restrictPrice] using H.upper (r++i) b⟩

lemma place_empty (l) : place [] l = l := by simp [place]

lemma island_prices (H : Growth p) (r : Word) (u : List Word) :
    ∀ j ∈ u, mask r p (r++j) = 1 * restrictPrice p r ([]++j) ∧
      bonus (mask r p) (r++j) = 1 * bonus (restrictPrice p r) ([]++j) := by
  intro j _
  refine ⟨by simp [mask_on _ (List.prefix_append _ _),restrictPrice],?_⟩
  cases j using List.reverseRecOn with
  | nil => simpa [pathInput,leaf,part,bonus] using root_input H r [] 0
  | append_singleton j b =>
    rw [←List.append_assoc,List.nil_append,bonus_child,bonus_child,mask_on p (List.prefix_append _ _)]
    simp [restrictPrice]

theorem island (H : Growth p) (r : Word) (S : Finset Word) :
    cost (mask r p) (hang r S) = cost (restrictPrice p r) S := by
  let q := restrictPrice p r
  let Q := Priority.basic (mask r p)
  let L := Q.order (hang r S)
  obtain ⟨u,v⟩ := unplace (a:=r) (l:=L) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp (Q.mem.mp hj)
    exact List.prefix_append _ _)
  have e : u.toFinset = S := by
    have d : hang r u.toFinset = hang r S := by rw [←place_set,←v]; exact Q.as_set _
    exact Subset.antisymm (hang_subset.mp d.le) (hang_subset.mp d.ge)
  have z := island_prices H r u
  have f : Replica q (mask r p) [] r u.toFinset 1 :=
    fun _ m => (z _ (List.mem_toFinset.mp m)).1
  have h : Sorted (mask r p) (place r u) := v ▸ Q.sorted _
  have g := f.sorted zero_lt_one h
  rw [place_empty] at g
  change (surplus _ 0 L).1 = _
  rw [v,mirror_surplus zero_lt_one z,place_empty,one_mul,sorted_value (H.restrictPrice r) g e]

lemma island_value (H : Growth p) (g : Sorted p l) (s : ∀ j ∈ l, r <+: j)
    (e : l.toFinset = S) : cost (mask r p) S = (surplus (mask r p) 0 l).1 := by
  obtain ⟨u,rfl⟩ := unplace s
  have h : Sorted (mask r p) (place r u) := by
    refine ⟨g.1,List.Pairwise.imp_of_mem ?_ g.2⟩
    intro i j x y z
    rwa [mask_on p (s i x),mask_on p (s j y)]
  rw [place_set] at e
  subst S
  have f : Replica (restrictPrice p r) (mask r p) [] r u.toFinset 1 :=
    fun i _ => by rw [mask_on _ (List.prefix_append _ _),List.nil_append,one_mul]; rfl
  have p' := f.sorted zero_lt_one h
  rw [place_empty] at p'
  have z := island_prices H r u
  rw [island H,sorted_value (H.restrictPrice r) p' rfl,mirror_surplus zero_lt_one z,
    place_empty,one_mul]

lemma island_strict (H : Growth p) (s : ∀ j ∈ T, earlier r j) : cost (mask r p) T = cost p T := by
  let Q := Priority.basic p
  let l := Q.order T
  have a (j) (m : j ∈ l) := s j (Q.mem.mp m)
  rw [island_value H (Q.sorted _) (fun j m => (a j m).1) (Q.as_set _)]
  change (surplus _ 0 l).1 = (surplus p 0 l).1
  rw [surplus,surplus,sweep_congr_price (q:=p) (fun j m => ⟨mask_on _ (a j m).1,
    masked_bonus _ (a j m)⟩)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have t := a j (List.mem_toFinset.mp hj)
  simp only [freeTerm,leaf,children,mask_on p t.1,masked_bonus p t]

theorem island_add (H : Growth p) (a : ∀ i ∈ R, r <+: i) (b : ∀ j ∈ T, earlier r j)
    (d : ∀ i ∈ T, ∀ j ∈ R, ¬i <+: j) :
    cost (mask r p) R + cost p T ≤ cost (mask r p) (R ∪ T) := by
  obtain ⟨U,rfl⟩ := unhang a
  obtain ⟨V,rfl⟩ := unhang (fun j m => (b j m).1)
  rw [←island_strict H b,show hang r U ∪ hang r V = hang r (U ∪ V) by simp [hang,image_union],
    island H,island H,island H]
  exact combine_cost (H.restrictPrice r) (fun i x j y m =>
    d _ (hang_mem.mpr x) _ (hang_mem.mpr y) ((append_pref _ _ _).mpr m))

#print axioms island_value
#print axioms island_add
end
end Ties
