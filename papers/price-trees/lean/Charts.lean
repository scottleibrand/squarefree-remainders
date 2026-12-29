import Mirror

/-! Scale and translate the isolated test at any site, or the
unmasked cost when the incoming edge agrees as well. -/
namespace Ties
open Finset Real
noncomputable section
variable {a b i j w : Word} {S : Finset Word} {l : List Word}
  {p q : Word → ℝ} {t : ℝ}

def Replica (p q : Word → ℝ) (a b : Word) (S : Finset Word) (t : ℝ) :=
  ∀ i ∈ S, q (b++i) = t*p (a++i)

lemma Replica.sorted (f : Replica p q a b l.toFinset t) (ht : 0 < t)
    (g : Sorted q (place b l)) : Sorted p (place a l) := by
  simp only [Sorted,place,List.Nodup,List.pairwise_map] at g ⊢
  refine ⟨?_,List.Pairwise.imp_of_mem ?_ g.2⟩
  · simpa using g.1
  intro i j x y z
  rw [f i (List.mem_toFinset.mpr x),f j (List.mem_toFinset.mpr y)] at z
  exact le_of_mul_le_mul_left z ht

lemma Replica.preserves (f : Replica p q a b l.toFinset t) (ht : 0 < t)
    (s : Ancestral l.toFinset) (en : bonus q b = t*bonus p a) :
    (surplus q 0 (place b l)).1 = t*(surplus p 0 (place a l)).1 := by
  apply mirror_surplus ht
  intro j m
  have h := List.mem_toFinset.mpr m
  refine ⟨f j h,?_⟩
  cases j using List.reverseRecOn with
  | nil => simpa using en
  | append_singleton j d =>
    have u := (s _ h).2 j List.nil_prefix (List.prefix_append _ _)
    rw [←List.append_assoc,←List.append_assoc,bonus_child,bonus_child,f j u]
    ring

lemma Replica.isolated (H : Growth p) (G : Growth q)
    (f : Replica p q a b l.toFinset t) (ht : 0 < t) (s : Ancestral l.toFinset) :
    (surplus (mask b q) 0 (place b l)).1 = t*(surplus (mask a p) 0 (place a l)).1 := by
  have a0 : bonus (mask a p) a = 0 := by
    simpa [pathInput,leaf,part] using root_input H a [] 0
  have b0 : bonus (mask b q) b = 0 := by
    simpa [pathInput,leaf,part] using root_input G b [] 0
  apply Replica.preserves _ ht s (by rw [a0,b0,mul_zero])
  intro j hj
  rw [mask_on _ (List.prefix_append _ _),mask_on _ (List.prefix_append _ _),f j hj]

lemma Replica.rebase (f : Replica p q a b S t) (s : hang w l.toFinset ⊆ S) :
    Replica p q (a++w) (b++w) l.toFinset t := by
  intro i m
  rw [List.append_assoc,List.append_assoc]
  exact f _ (s (hang_mem.mpr m))

lemma hang_comp (a b S) : hang (a++b) S = hang a (hang b S) := by
  simp [hang,image_image,Function.comp_def]

lemma outside_view (e : Rooted b S) (m : S.Nonempty) (hl : l.toFinset = S) :
    ∃ u, l = place b u ∧ Ancestral u.toFinset ∧ u.toFinset.Nonempty := by
  obtain ⟨u,rfl⟩ := unplace (a:=b) (l:=l) (fun j hj =>
    (e j (hl ▸ List.mem_toFinset.mpr hj)).1)
  rw [place_set] at hl
  subst S
  exact ⟨u,rfl,hang_tree.mp e,hang_nonempty.mp m⟩

theorem Replica.all (H : Growth p) (G : Growth q)
    (f : Replica p q a b S t) (ht : 0 < t) (k : AllTests p (hang a S)) :
    AllTests q (hang b S) := by
  intro v mv T sub r ne l g e
  obtain ⟨w,mw,rfl⟩ := mem_image.mp mv
  obtain ⟨u,rfl,y,x⟩ := outside_view r ne e
  rw [place_set] at e
  subst T
  have d : hang w u.toFinset ⊆ S := by
    apply (hang_subset (a:=b)).mp
    rw [←hang_comp]
    exact fun _ h => (mem_cut.mp (sub h)).1
  have v := f.rebase d
  have c : hang (a++w) u.toFinset ⊆ cut (a++w) (hang a S) := by
    intro j hj
    have h : hang (a++w) u.toFinset ⊆ hang a S := by
      rw [hang_comp]; exact hang_subset.mpr d
    exact mem_cut.mpr ⟨h hj,(hang_tree.mpr y _ hj).1⟩
  have z := k _ (hang_mem.mpr mw) _ c (hang_tree.mpr y) (hang_nonempty.mpr x)
    _ (v.sorted ht g) (place_set _ _)
  rw [v.isolated H G ht y,f w mw,mul_left_comm]
  exact mul_le_mul_of_nonneg_left z ht.le

#print axioms Replica.preserves
#print axioms Replica.all
end
end Ties
