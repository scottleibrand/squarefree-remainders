import AllBranches

/-! Coordinates for attaching a rooted word tree inside another one. -/
namespace Ties
open Finset
noncomputable section
variable {a b i j r : Word} {S T : Finset Word} {l : List Word} {n : ℕ}

def hang (a : Word) (S : Finset Word) := S.image (a++·)
def place (a : Word) (l : List Word) := l.map (a++·)

lemma append_pref (a i j : Word) : a++i <+: a++j ↔ i <+: j := by
  simp [List.prefix_iff_exists_append_eq,List.append_assoc]

lemma append_earlier (a i j : Word) : earlier (a++i) (a++j) ↔ earlier i j := by
  simp [earlier_iff]

lemma hang_mem : a++i ∈ hang a S ↔ i ∈ S := by simp [hang]

lemma place_mem : a++i ∈ place a l ↔ i ∈ l := by simp [place]

lemma place_set (a l) : (place a l).toFinset = hang a l.toFinset := by
  ext; simp [hang,place]

lemma hang_subset : hang a S ⊆ hang a T ↔ S ⊆ T := by
  exact ⟨fun h _ e => hang_mem.mp (h (hang_mem.mpr e)),fun h => image_mono (a++·) h⟩

lemma hang_nonempty : (hang a S).Nonempty ↔ S.Nonempty := image_nonempty

lemma hang_rooted : Rooted (a++r) (hang a S) ↔ Rooted r S := by
  constructor
  · intro h i hi
    obtain ⟨e,g⟩ := h (a++i) (hang_mem.mpr hi)
    exact ⟨(append_pref _ _ _).mp e,fun j x y => hang_mem.mp
      (g (a++j) ((append_pref _ _ _).mpr x) ((append_pref _ _ _).mpr y))⟩
  intro h j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨e,g⟩ := h i hi
  refine ⟨(append_pref _ _ _).mpr e,?_⟩
  rintro _ ⟨v,rfl⟩ f
  rw [List.append_assoc] at f ⊢
  exact hang_mem.mpr (g _ (List.prefix_append _ _) ((append_pref _ _ _).mp f))

lemma hang_tree : Rooted a (hang a S) ↔ Ancestral S := by
  simpa [Ancestral] using (hang_rooted (a:=a) (r:=[]) (S:=S))

lemma unhang (e : ∀ i ∈ S, a <+: i) : ∃ T, S = hang a T := by
  refine ⟨S.image (fun i => i.drop a.length),?_⟩
  unfold hang
  rw [image_image]
  exact (image_congr (g:=id) (fun i m => by
    obtain ⟨v,rfl⟩ := e i m
    simp)).trans image_id |>.symm

lemma unplace (e : ∀ i ∈ l, a <+: i) : ∃ s, l = place a s := by
  refine ⟨l.map (fun i => i.drop a.length),?_⟩
  unfold place
  rw [List.map_map]
  symm
  exact List.map_congr_left (g:=id) (fun i m => by
    obtain ⟨v,rfl⟩ := e i m
    simp) |>.trans (List.map_id _)

lemma hang_nodes (a : Word) (n : ℕ) :
    cut a (nodes (a.length+n)) = hang a (nodes n) := by
  ext i
  rw [mem_cut]
  constructor
  · rintro ⟨m,⟨j,rfl⟩⟩
    simpa [hang_mem,nodes_mem] using m
  rintro h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  exact ⟨by simpa [nodes_mem] using m,List.prefix_append _ _⟩

lemma hang_level (a : Word) (n : ℕ) :
    cut a (level (a.length+n)) = hang a (level n) := by
  ext i
  rw [mem_cut]
  constructor
  · rintro ⟨m,⟨j,rfl⟩⟩
    simpa [hang_mem,level_mem] using m
  rintro h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  exact ⟨by simpa [level_mem] using m,List.prefix_append _ _⟩

lemma sum_hang {M : Type} [AddCommMonoid M] (a : Word) (S : Finset Word) (f : Word → M) :
    ∑ i ∈ hang a S, f i = ∑ i ∈ S, f (a++i) :=
  sum_image (fun _ _ _ _ h => List.append_cancel_left h)

lemma place_parents : ParentsFirst (place a l) ↔ ParentsFirst l := by
  simp [ParentsFirst,List.Nodup,place,List.pairwise_map,append_earlier]

#print axioms hang_rooted
#print axioms place_parents
end
end Ties
