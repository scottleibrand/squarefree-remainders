import InsertTree

/-! From nested rooted tests to one insertion in priority order. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {r w : Word} {S U : Finset Word}

theorem Rooted.extend (hs : Rooted r S) (ht : Rooted r U)
    (ne : S.Nonempty) (h : S ⊂ U) :
    ∃ w, earlier r w ∧ w ∉ S ∧ Rooted r (insert w S) ∧ insert w S ⊆ U := by
  obtain ⟨w,e,m⟩ := (U \ S).exists_min_image List.length (sdiff_nonempty.mpr h.2)
  obtain ⟨hw,g⟩ := mem_sdiff.mp e
  have u := ht _ hw
  refine ⟨w,earlier_iff.mpr ⟨u.1,fun f => g (f ▸ hs.here ne)⟩,g,?_,insert_subset hw h.1⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|ea
  · refine ⟨u.1,fun b eb f => ?_⟩
    by_cases x : b ∈ S
    · exact mem_insert_of_mem x
    have l := m b (mem_sdiff.mpr ⟨u.2 b eb f,x⟩)
    exact mem_insert.mpr (Or.inl (f.eq_of_length (Nat.le_antisymm f.length_le l)))
  · exact ⟨(hs a ea).1,fun _ x y => mem_insert_of_mem ((hs a ea).2 _ x y)⟩

theorem Priority.erasing (Q : Priority p) (hw : w ∈ S) :
    ∃ l s : List Word, Q.order S = l++w::s ∧ Q.order (S.erase w) = l++s := by
  obtain ⟨l,s,e⟩ := List.append_of_mem (Q.mem.mpr hw)
  refine ⟨l,s,e,?_⟩
  have inc := Q.inc S
  rw [e] at inc
  have nd := Q.nodup inc
  symm
  apply Q.unique (List.Pairwise.sublist ((List.Sublist.refl s).cons w |>.append_left l) inc)
  intro a
  rw [mem_erase,←Q.mem,e]
  by_cases h : a = w
  · subst a
    have el : w ∉ l := fun z => (List.nodup_append.mp nd).2.2 w z w List.mem_cons_self rfl
    have es : w ∉ s := (List.nodup_cons.mp nd.of_append_right).1
    simp [el,es]
  · simp [h]

theorem Priority.first_root (Q : Priority p) (H : Growth p)
    (hs : Rooted r S) (ne : S.Nonempty) : Q.order S = r::Q.order (S.erase r) := by
  obtain ⟨l,s,e,f⟩ := Q.erasing (hs.here ne)
  have h := Q.sorted S
  rw [e] at h
  have z : l = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    exact h.clean H a ha (hs a (Q.mem.mp (e.symm ▸ List.mem_append_left (r::s) ha))).1
  rw [e,f,z]; rfl

lemma Priority.descendants (Q : Priority p) (hs : Rooted r S) :
    ∀ u ∈ Q.order (S.erase r), earlier r u := by
  intro u hu
  obtain ⟨g,h⟩ := mem_erase.mp (Q.mem.mp hu)
  exact earlier_iff.mpr ⟨(hs u h).1,g.symm⟩

theorem insert_lists (H : Growth p) (Q : Priority p)
    (hs : Rooted r S) (e : earlier r w) (hw : w ∉ S)
    (z : ℝ) (hz : z ∈ Set.Icc (initial p r) 0) :
    InsertAt (events H r 0 (Q.order (S.erase r)))
      (events H r 0 (Q.order ((insert w S).erase r))) z := by
  rw [erase_insert_of_ne (earlier_iff.mp e).2.symm]
  obtain ⟨l,s,en,ed⟩ := Q.erasing (mem_insert_self w (S.erase r))
  rw [erase_insert (fun μ => hw (mem_of_mem_erase μ))] at ed
  rw [en,ed]
  have desc := Q.descendants hs
  have sort := Q.sorted (insert w (S.erase r))
  rw [ed] at desc
  rw [en] at sort
  refine insert_tree H e (fun u hu => desc _ (List.mem_append_left _ hu))
    (fun u hu => desc _ (List.mem_append_right _ hu)) ?_
    ⟨sort.1.of_append_right,(List.pairwise_append.mp sort.2).2.1⟩ _ hz
  intro u hu g
  have us := mem_of_mem_erase (Q.mem.mp (ed.symm ▸ List.mem_append_right l hu))
  exact hw ((hs _ us).2 w e.1 g)

def route (H : Growth p) (Q : Priority p) (r : Word) : LocalRun Word where
  valid := Rooted r
  arrive := initial p r
  free := 0
  bounded := (initial_bounds H r).2.trans (by linarith [H.pos r])
  run := fun S => events H r 0 (Q.order (S.erase r))
  grow := by
    intro S U hs ht ne h
    obtain ⟨w,e,g,a,b⟩ := hs.extend ht ne h
    exact ⟨_,a,ssubset_insert g,b,insert_lists H Q hs e g⟩

theorem route_size (H : Growth p) (Q : Priority p) (hs : Rooted r S) (ne : S.Nonempty) :
    (route H Q r).size S = -(sweep p 0 0 (Q.order S) r).1 := by
  rw [Q.first_root H hs ne]
  exact drop_events H (Q.descendants hs)

#print axioms insert_lists
#print axioms route_size
end
end Ties
