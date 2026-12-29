import Tests
import Residual
import Insertion

/-! Record how a local root's coefficient changes. After that split
is born, vary its coefficient between the actual negative value and
zero. The sequence of gates below it is independent of this variable. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {C E : State} {r j : Word} {l : List Word}
 
def emit (H : Growth p) (r : Word) (C : State) (j : Word) : Update :=
  let x := (pathInput p 0 C j (r.length+1)).1
  ⟨p j,H.pos j,x,soft (p j) x⟩

def events (H : Growth p) (r : Word) (C : State) : List Word → List Update
  | [] => []
  | j::s => emit H r C j :: events H r (addSplit p 0 C j) s

lemma emit_input (H : Growth p) (C : State) (e : earlier r j) :
    (emit H r C j).input + (C r).1 = (pathInput p 0 C j r.length).1 := by
  rw [input_step p 0 C e]; rfl

lemma emit_increment (H : Growth p) (C : State) (e : earlier r j) :
    (emit H r C j).increment (C r).1 =
      (evalPath p 0 C j r.length).1 - (pathInput p 0 C j r.length).1 := by
  rw [Update.increment,emit_input H C e]
  rfl

lemma emit_next (H : Growth p) (C : State) (e : earlier r j) :
    (emit H r C j).next (C r).1 = (addSplit p 0 C j r).1 := by
  rw [Update.next,emit_input H C e,at_ancestor _ _ _ e]
  rfl

lemma finish_events (H : Growth p) (C : State) (e : ∀ u ∈ l, earlier r u) :
    finish (events H r C l) (C r).1 = (sweep p 0 C l r).1 := by
  induction l generalizing C with
  | nil => rfl
  | cons j l ih =>
    rw [events,finish,emit_next _ _ (e _ List.mem_cons_self),sweep_cons]
    exact ih _ (fun _ h => e _ (List.mem_cons_of_mem _ h))

lemma finish_vanish (H : Growth p) (r : Word) (C : State) (l : List Word) :
    finish (events H r C l) 0 = 0 := by
  induction l generalizing C with
  | nil => rfl
  | cons j l ih =>
    have e : (emit H r C j).next 0 = 0 := by simp [emit,Update.next]
    rw [events,finish,e,ih]

def BelowMatch (r : Word) (C E : State) := ∀ u, earlier r u → C u = E u

lemma BelowMatch.add (e : BelowMatch r C E) (p f) (j : Word) :
    BelowMatch r (addSplit p f C j) (addSplit p f E j) := by
  intro u hu
  have g : Match u C E :=
    fun a ha => e a ⟨hu.1.trans ha,hu.2.trans_le ha.length_le⟩
  exact g.add p f _ _ (List.prefix_refl _)

lemma BelowMatch.events_eq (H : Growth p) (eq : BelowMatch r C E)
    (e : ∀ u ∈ l, earlier r u) : events H r C l = events H r E l := by
  induction l generalizing C E with
  | nil => rfl
  | cons j l ih =>
    have tj := e _ List.mem_cons_self
    have k : part C j (r.length+1) j.length = part E j (r.length+1) j.length :=
      part_congr le_rfl (fun _ h le => eq _ ⟨depth_order tj.1 h.1 (by omega),le⟩)
    have eg : emit H r C j = emit H r E j := by simp only [emit,pathInput,k]
    rw [events,events,eg,ih (eq.add _ _ _) (fun _ h => e _ (List.mem_cons_of_mem _ h))]

def initial (p : Word → ℝ) (r : Word) := (addSplit p 0 0 r r).1
def seed (r : Word) (z : ℝ) : State := fun a => if a = r then (z,0) else 0

lemma initial_bounds (H : Growth p) (r : Word) :
    -p r ≤ initial p r ∧ initial p r ≤ -p r/10 := by
  rw [initial,at_birth]
  exact birth_bounds (H.pos _) (H.bonus_limits _).2

lemma seeded (H : Growth p) {z : ℝ} (hz : z ∈ Set.Icc (initial p r) 0) :
    Safe p (seed r z) := by
  have h := (initial_bounds H r).1.trans hz.1
  constructor
  · intro a
    by_cases t : a = r
    · subst a; simpa [seed] using h
    · simpa [seed,t] using (H.pos a).le
  · intro a
    simp only [seed]; split
    · exact hz.2
    · exact le_rfl
  · intro a
    simp only [seed]; split <;> simp only [Prod.snd_zero,abs_zero] <;>
      exact (mul_pos (by norm_num) (H.pos _)).le

lemma match_initial (p) (r : Word) : BelowMatch r 0 (addSplit p 0 0 r) := by
  intro a e
  exact (zero_stays p 0 (C:=0) rfl (earlier_iff.mp e).2.symm).symm

lemma match_seed (r z) : BelowMatch r 0 (seed r z) := by
  intro a e
  simp [seed,(earlier_iff.mp e).2.symm]

theorem drop_events (H : Growth p) (e : ∀ u ∈ l, earlier r u) :
    drop (events H r 0 l) (initial p r) 0 = -(sweep p 0 0 (r::l) r).1 := by
  rw [drop,finish_vanish,zero_sub,(match_initial p r).events_eq H e,initial,
    finish_events _ _ e,sweep_cons]

#print axioms BelowMatch.events_eq
#print axioms drop_events
end
end Ties
