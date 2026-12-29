import Incoming

/-! The only remaining external bound is a finite *level* estimate
for root-tested assignments. No test away from the root is assumed,
and the comparison prices need not realize any spectral equation. -/
namespace Ties
open Real Finset
noncomputable section

def RootTests (p : Word → ℝ) (r : Word) (V : Finset Word) :=
  ∀ S ⊆ V, Rooted r S → S.Nonempty → ∀ l : List Word, Sorted p l → l.toFinset = S →
    (log 3 - 1)*p r ≤ (surplus (mask r p) 0 l).1

def LevelPacking (d K : ℝ) :=
  ∀ n, ∀ r ∈ nodes n, ∀ p, Growth p → p r = 1 → RootTests p r (cut r (nodes n)) →
    ∑ i ∈ cut r (level n), (p i)^(-d) ≤ K

variable {p : Word → ℝ} {r : Word} {l : List Word} {S V : Finset Word}
  {C : Set (Finset Word)} {d K : ℝ}

theorem opening_formula (H : Growth p) (r) :
    cost p {r} = (log 3 - 1)*p r + opening p r - bonus p r := by
  have g : Sorted p [r] := ⟨by simp,by simp⟩
  have e := price_independent H 0 0 ((Priority.basic p).sorted {r}) g (by simp)
  have f : soft (p r) 0 = p r*log 3 := by norm_num [soft]
  rw [cost,e,opening,f]
  simp only [surplus,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton,
    sweep_cons,sweep_nil,at_birth,freeTerm,leaf,children,Prod.fst_add,Prod.fst_sub,pushSoft]
  ring

lemma masked_lower (H : Growth p) (s : Rooted r S) (ne : S.Nonempty)
    (h : cost p {r} ≤ cost p S) (g : Sorted p l) (a : l.toFinset = S) :
    (log 3 - 1)*p r ≤ (surplus (mask r p) 0 l).1 := by
  subst S
  have e := price_independent H 0 0 ((Priority.basic p).sorted l.toFinset) g (by simp)
  have b : incoming p r l ≤ opening p r := by
    obtain ⟨t,rfl,v⟩ := root_first s ne (g.parents H)
    exact (incoming_bounds H v).2
  rw [opening_formula H,cost,e] at h
  linarith [mask_difference H s ne]

lemma masked_upper (H : Growth p) (s : Rooted r l.toFinset) (ne : l.toFinset.Nonempty)
    (e : cost p l.toFinset = cost p {r}) (one : p r = 1)
    (g : ParentsFirst l) : (surplus (mask r p) 0 l).1 ≤ 1 := by
  have b : 0 ≤ incoming p r l := by
    obtain ⟨t,rfl,v⟩ := root_first s ne g
    exact (incoming_bounds H v).1
  have h := cost_max H g
  rw [e,opening_formula H] at h
  have z : opening p r ≤ bonus p r :=
    (soft_short (H.pos r) (H.bonus_limits r).1).trans_eq (sub_zero _)
  have d := (H.bonus_limits r).2
  rw [one] at h d
  linarith [mask_difference H s ne,log_two_lt_d9,log_three_lt_d9]

lemma Calibrated.all_tests (a : Calibrated p r V C) : RootTests p r V :=
  fun _ m h ne _ u => masked_lower a.grows h ne (a.floor _ m h ne) u

theorem LevelPacking.chains (h : LevelPacking d K) : ChainPrices d K := by
  intro n r hr C ok nested
  let V := cut r (nodes n)
  have tr := rooted_cut (nodes_tree n) r
  have ne : V.Nonempty := ⟨r,mem_cut.mpr ⟨hr,List.prefix_refl _⟩⟩
  obtain ⟨p,a⟩ := all_prices tr ne ok nested
  refine ⟨mask r p,masked a.grows r,(mask_on p (List.prefix_refl r)).trans a.root,?_,?_⟩
  · apply le_trans _ (h n r hr p a.grows a.root a.all_tests)
    exact le_of_eq (sum_congr rfl fun _ e => by rw [mask_on p (mem_cut.mp e).2])
  intro l m g
  rcases l.toFinset.eq_empty_or_nonempty with e|u
  · rw [surplus,e,sum_empty,Prod.fst_zero]; norm_num
  exact masked_upper a.grows (ok _ m).2 u (a.chain _ m u) a.root g

#print axioms masked_lower
#print axioms LevelPacking.chains
end
end Ties
