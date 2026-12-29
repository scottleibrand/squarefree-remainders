import Attach

/-! Translate and scale a finite evaluation, paying attention to
the bonus at the first site. -/
namespace Ties
open Finset Real
noncomputable section
variable {a b i j : Word} {n : ℕ} {p q : Word → ℝ} {C E : State} {t : ℝ} {l : List Word}

def Mirror (a b : Word) (t : ℝ) (C E : State) :=
  ∀ i, (E (b++i)).1 = t*(C (a++i)).1

lemma part_above (C : State) (a j : Word) (n) :
    part C (a++j) (a.length+n) (a++j).length =
      ∑ i ∈ Ico n j.length, C (a++j.take i) := by
  rw [part,List.length_append,add_comm a.length n,add_comm a.length j.length,
    ←sum_Ico_add]
  apply sum_congr rfl
  intro i _
  rw [List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

lemma Mirror.input (h : Mirror a b t C E) (e : bonus q (b++j) = t*bonus p (a++j)) (n : ℕ) :
    (pathInput q 0 E (b++j) (b.length+n)).1 =
      t*(pathInput p 0 C (a++j) (a.length+n)).1 := by
  simp only [pathInput,leaf,Prod.fst_add,e,part_above,Prod.fst_sum,mul_add,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => h (j.take i))

lemma soft_scale (ht : 0 < t) (x y : ℝ) : soft (t*x) (t*y) = t*soft x y := by
  rw [soft,soft,mul_div_mul_left _ _ ht.ne',mul_assoc]

lemma Mirror.step (h : Mirror a b t C E) (ht : 0 < t)
    (u : q (b++j) = t*p (a++j)) (e : bonus q (b++j) = t*bonus p (a++j)) :
    Mirror a b t (addSplit p 0 C (a++j)) (addSplit q 0 E (b++j)) := by
  intro i
  rcases eq_or_ne i j with rfl|ne
  · rw [at_birth,at_birth]
    simp only [pushSoft,Prod.fst_sub,leaf,children,u,e,soft_scale ht]
    ring
  by_cases m : i <+: j
  · have v := earlier_iff.mpr ⟨m,ne⟩
    rw [at_ancestor _ _ _ ((append_earlier b _ _).mpr v),
      at_ancestor _ _ _ ((append_earlier a _ _).mpr v)]
    simp only [evalPath,pushSoft,Prod.fst_sub,List.length_append,add_assoc,u,
      h.input e,soft_scale ht,mul_sub]
  rw [away _ _ _ (mt (append_pref _ _ _).mp m),away _ _ _ (mt (append_pref _ _ _).mp m),h]

lemma mirror_run (ht : 0 < t)
    (u : ∀ j ∈ l, q (b++j) = t*p (a++j) ∧ bonus q (b++j) = t*bonus p (a++j)) :
    Mirror a b t (sweep p 0 0 (place a l)) (sweep q 0 0 (place b l)) := by
  induction l using List.reverseRecOn with
  | nil => intro i; simp [place]
  | append_singleton l j ih =>
    have h := ih (fun _ e => u _ (List.mem_append_left _ e))
    obtain ⟨x,y⟩ := u j (by simp)
    simp only [place,List.map_append,List.map_singleton,sweep_append,sweep_cons,sweep_nil]
    exact h.step ht x y

theorem mirror_surplus (ht : 0 < t)
    (u : ∀ j ∈ l, q (b++j) = t*p (a++j) ∧ bonus q (b++j) = t*bonus p (a++j)) :
    (surplus q 0 (place b l)).1 = t*(surplus p 0 (place a l)).1 := by
  have e := mirror_run ht u
  rw [surplus,surplus,place_set,place_set,sum_hang,sum_hang,Prod.fst_sum,Prod.fst_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨x,y⟩ := u _ (List.mem_toFinset.mp hi)
  simp only [Prod.fst_add,freeTerm,children,leaf,Prod.fst_sub,x,y,e i]
  ring

#print axioms mirror_surplus
end
end Ties
