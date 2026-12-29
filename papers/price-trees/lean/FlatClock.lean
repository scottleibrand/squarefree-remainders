import Improve

/-! Compare the terminal weights of any root-tested block with a
calibrated block of exactly the same height. No stationary flow and
no lower bound on nonroot branches are needed here. -/
namespace Ties
open Finset Real
noncomputable section
variable {p q c A : Word → ℝ} {s : ℝ} {r : Word} {n : ℕ}
  {S V : Finset Word} {Q : Priority p}

def TopTests (p : Word → ℝ) (n : ℕ) :=
  ∀ S ⊆ nodes n, Ancestral S → S.Nonempty → log 3 - 1 ≤ cost p S

lemma nil_cut (S : Finset Word) : cut [] S = S := by ext; simp

lemma Block.top (b : Block r (r.length+n) p) : TopTests (restrictPrice p r) n := by
  intro S m t v
  let Q := Priority.basic p
  let T := hang r S
  have sub : T ⊆ cut r (nodes (r.length+n)) := by rw [hang_nodes]; exact hang_subset.mpr m
  have h : Rooted r T := hang_tree.mpr t
  have a := b.tests T sub h (hang_nonempty.mpr v) _ (Q.sorted T) (Q.as_set T)
  rw [b.root,mul_one,←island_value b.grows (Q.sorted T)
    (fun i y => (h i (Q.mem.mp y)).1) (Q.as_set T)] at a
  exact a.trans_eq (island b.grows _ _)

lemma price_signs (H : Growth p) (Q : Priority p) : Signs Q := by
  intro S s i m
  have g := score_ranges H Q s m
  constructor
  · intro h
    by_contra a
    linarith [(g.2 a).2]
  intro a
  linarith [(g.1 a).1]

lemma Paid.ceiling (a : Times V A) (h : Paid V Q A c) (q : Word → ℝ)
    (upper : ∀ t, [] ∈ active V A t → income Q [] (active V A t) q ≤ 3*(log 3 - 1)) :
    ∑ i ∈ V, q i*c i ≤ A [] * (3*(log 3 - 1)) := by
  have z := h.local_test a [] q
  rw [nil_cut] at z
  apply z.le (earns_pulse (a.nn []) _)
  intro t
  by_cases e : [] ∈ active V A t
  · have k : t ∈ Set.Icc 0 (A []) := ⟨(active_mem.mp e).2.1.le,(active_mem.mp e).2.2.le⟩
    rw [pulse,Set.indicator_of_mem k]
    exact upper _ e
  rw [income_absent Q (a.tree t) [] e]
  exact pulse_nonneg _ _ (by linarith [log_three_gt_d9]) _

lemma Paid.floor (H : Growth p) (X : TopTests p n) (a : Times (nodes n) A)
    (h : Paid (nodes n) Q A c) :
    A [] * (log 3 - 1) ≤ ∑ i ∈ nodes n, p i*c i := by
  have v := h.upper a [] (log 3 - 1) (by
    intro t x
    rw [income,nil_cut,score_total H Q (a.tree t)]
    exact X _ (active_sub _ _ _) (a.tree t) ⟨_,x⟩)
  rwa [nil_cut] at v

lemma reset_cap {D : Set (Finset Word)} (B : Calibrated q door (hang door (nodes n)) D)
    (k : Ancestral S) (ne : S.Nonempty) (m : hang door S ∈ D)
    {l} (g : ParentsFirst l) (e : l.toFinset = S) :
    (surplus (translate q []) 0 l).1 ≤ 3*(log 3 - 1) := by
  have u : (place door l).toFinset = hang door S := by rw [place_set,e]
  have h : Rooted door (place door l).toFinset := u.symm ▸ hang_tree.mpr k
  have v : (place door l).toFinset.Nonempty := u.symm ▸ hang_nonempty.mpr ne
  have t := cost_max B.grows (place_parents (a:=door) |>.mpr g)
  rw [B.chain _ (u.symm ▸ m) v,opening_formula B.grows,B.root] at t
  have a : 0 ≤ incoming q door (place door l) := by
    obtain ⟨j,y,r⟩ := root_first h v (place_parents.mpr g)
    rw [y]
    exact (incoming_bounds B.grows r).1
  have z : opening q door ≤ log 2 / 5 :=
    (soft_short (B.grows.pos _) (B.grows.bonus_limits door).1).trans_eq
      ((sub_zero _).trans B.ready.entry)
  have eq := translate_run B.grows [] l
  rw [place_empty] at eq
  rw [eq]
  linarith [mask_difference B.grows h v,log_three_gt_d9,log_two_lt_d9]

#print axioms Block.top
#print axioms reset_cap
end
end Ties
