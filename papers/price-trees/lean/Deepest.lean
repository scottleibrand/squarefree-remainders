import Joint

/-! The deepest common coefficient contributes to every nonempty
segment through a common ancestor. Count only insertions below v. -/
namespace Ties
open Finset
noncomputable section
variable {p f : Word → ℝ} {C : State} {i j a v : Word} {l : List Word} {D N : ℕ}

lemma branch_bound (ha : v <+: a) {s : List Word} (nd : l.Nodup) (incl : ∀ w ∈ l, w ∈ s)
    (size : #(cut v s.toFinset) ≤ N) : (branch a l).length ≤ N := by
  rw [branch_count a nd]
  refine (card_le_card ?_).trans size
  intro u e
  simp only [mem_cut,List.mem_toFinset] at e ⊢
  exact ⟨incl _ e.1,ha.trans e.2⟩

theorem coefficient_floor (H : Growth p) (hf : ∀ w, |f w| ≤ p w)
    (nd : l.Nodup) (ha : a ∈ l) (size : #(cut a l.toFinset) ≤ N) :
    p a / (10*5^N) ≤ -(sweep p f 0 l a).1 := by
  obtain ⟨b,s,rfl⟩ := List.append_of_mem ha
  obtain ⟨na,ns⟩ := List.nodup_cons.mp nd.of_append_right
  have len := branch_bound (List.prefix_refl a) ns
    (fun w hw => List.mem_append_right b (List.mem_cons_of_mem _ hw)) size
  have q := (Safe.zero H).run H hf b
  have born := (q.created H hf a).2.1
  rw [sweep_append,sweep_cons]
  apply le_trans _ ((q.add H hf a).remains H hf s na)
  rw [←div_div]
  exact div_le_div₀ (by linarith [H.pos a]) (by linarith) (by positivity)
    (pow_le_pow_right₀ (by norm_num) len)

lemma last_common (M : Meeting i i.length j) (h : OnPath i M.d v) :
    ∃ a, OnPath i M.d a ∧ v <+: a ∧ a.length+1 = M.d := by
  have t := h.2
  have ha : M.d-1 < M.d := by omega
  exact ⟨_,take_mem M.left ha,under_take h.1 (by omega),
    by rw [List.length_take_of_le (ha.le.trans M.left)]; omega⟩

theorem common_bound (H : Growth p) (hf : ∀ w, |f w| ≤ p w)
    (M : Meeting i i.length j) (hv : OnPath i M.d v) (e : i ∈ ball v D)
    (nd : l.Nodup) (mem : ∀ a, OnPath i M.d a → v <+: a → a ∈ l)
    (size : #(cut v l.toFinset) ≤ N) (k : Fin M.d) :
    (part (sweep p f 0 l) i k.val M.d).1 / p i ≤ -(1/(10*5^N*5^D)) := by
  obtain ⟨a,ha,va,eq⟩ := last_common M hv
  have z := (Safe.zero H).run H hf l
  have q : #(cut a l.toFinset) ≤ N := by
    rw [←branch_count _ nd]
    exact branch_bound va nd (fun _ e => e) size
  have lo := coefficient_floor H hf nd (mem a ha va) q
  have h : (part (sweep p f 0 l) i k.val M.d).1 ≤ (sweep p f 0 l a).1 := by
    have r : k.val ≤ a.length := by have := k.isLt; omega
    have w := sum_Ico_succ_top r (fun m => sweep p f 0 l (i.take m))
    rw [eq,on_take ha] at w
    rw [part,w,Prod.fst_add]
    exact add_le_of_nonpos_left (z.fst_hi _ _ _)
  have u := (H.range e).trans (mul_le_mul_of_nonneg_left (H.mono va) (by positivity))
  have b : p i / (10*5^N*5^D) ≤ p a / (10*5^N) := by
    rw [mul_comm _ (5^D:ℝ),←div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (by rwa [mul_comm])) (by positivity)
  have r : -(1/(10*5^N*5^D)) * p i = - (p i / (10*5^N*5^D)) := by ring
  rw [div_le_iff₀ (H.pos _),r]
  linarith

#print axioms coefficient_floor
#print axioms common_bound
end
end Ties
