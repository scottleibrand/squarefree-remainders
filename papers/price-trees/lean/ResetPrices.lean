import Ready
import BlockExponent

/-! The comparison prices can always come from a block that is
ready to be repeated. This includes tests at the empty word. -/
namespace Ties
open Finset Real
noncomputable section
variable {p μ : Word → ℝ} {d lo hi K : ℝ} {r : Word} {n : ℕ} {l : List Word}

def translate (p : Word → ℝ) (r : Word) :=
  mask r (fun i => p (door++i.drop r.length))

lemma translate_on (p r j) : translate p r (r++j) = p (door++j) := by
  simp [translate,mask_on _ (List.prefix_append _ _)]

lemma translate_branch (H : Growth p) (r) : OnBranch r (translate p r) := by
  refine ⟨?_,fun _ h => ite_eq_right h⟩
  rintro _ ⟨j,rfl⟩
  rw [translate_on]
  exact H.pos _

lemma translate_run (H : Growth p) (r l) :
    (surplus (translate p r) 0 (place r l)).1 =
      (surplus (mask door p) 0 (place door l)).1 := by
  have eq (j) (_ : j ∈ l) :
      translate p r (r++j) = 1 * mask door p (door++j) ∧
      bonus (translate p r) (r++j) = 1 * bonus (mask door p) (door++j) := by
    refine ⟨by rw [translate_on,mask_on _ (List.prefix_append _ _),one_mul],?_⟩
    cases j using List.reverseRecOn with
    | nil =>
      have y : bonus (mask door p) door = 0 := by
        simpa [pathInput,leaf,part] using root_input H door [] 0
      rw [List.append_nil,List.append_nil,y,mul_zero]
      cases r using List.reverseRecOn with
      | nil => simp [bonus]
      | append_singleton r b =>
        rw [bonus_child,(translate_branch H _).2 r (by intro x; simpa using x.length_le),mul_zero]
    | append_singleton j b =>
      rw [←List.append_assoc,←List.append_assoc,bonus_child,bonus_child,
        translate_on,mask_on _ (List.prefix_append _ _),one_mul]
  exact (mirror_surplus zero_lt_one eq).trans (one_mul _)

def resetMass (p : Word → ℝ) (n : ℕ) (d : ℝ) :=
  ∑ i ∈ level n, (p (door++i))^(-d)

theorem ready_chain (n : ℕ) (r : Word) (C : Set (Finset Word))
    (ok : ∀ S ∈ C, S ⊆ hang r (nodes n) ∧ Rooted r S) (h : Nested C) :
    ∃ p, Ready p n ∧
      ∀ l : List Word, l.toFinset ∈ C → ParentsFirst l →
        (surplus (translate p r) 0 l).1 ≤ 1 := by
  let D := {V | ∃ S, V = hang door S ∧ hang r S ∈ C}
  have a : ∀ S ∈ D, S ⊆ hang door (nodes n) ∧ Rooted door S := by
    rintro _ ⟨U,rfl,e⟩
    exact ⟨hang_subset.mpr (hang_subset.mp (ok _ e).1),hang_tree.mpr (hang_tree.mp (ok _ e).2)⟩
  have b : Nested D := by
    rintro _ ⟨U,rfl,x⟩ _ ⟨V,rfl,y⟩
    exact (h _ x _ y).imp (fun e => hang_subset.mpr (hang_subset.mp e))
      (fun e => hang_subset.mpr (hang_subset.mp e))
  have ne : (hang door (nodes n)).Nonempty :=
    hang_nonempty.mpr ⟨[],nodes_mem.mpr (Nat.zero_le _)⟩
  obtain ⟨p,B⟩ := all_prices (hang_tree.mpr (nodes_tree _)) ne a b
  refine ⟨p,B.ready,?_⟩
  intro l z g
  rcases l.toFinset.eq_empty_or_nonempty with m|m
  · rw [surplus,m,sum_empty,Prod.fst_zero]; norm_num
  obtain ⟨u,rfl,t,f⟩ := outside_view (ok _ z).2 m rfl
  rw [place_set] at z
  rw [translate_run B.grows]
  have y : (place door u).toFinset ∈ D := ⟨_,place_set _ _,z⟩
  have f' : (place door u).toFinset.Nonempty := by rw [place_set]; exact hang_nonempty.mpr f
  exact masked_upper B.grows (a _ y).2 f' (B.chain _ y f') B.root
    (place_parents.mpr (place_parents.mp g))

theorem reset_chains (m : ∀ n p, Ready p n → resetMass p n d ≤ K) : ChainPrices d K := by
  intro n r x C ok h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (nodes_mem.mp x)
  rw [hang_nodes] at ok
  obtain ⟨p,B,u⟩ := ready_chain k r C ok h
  refine ⟨_,translate_branch B.G r,?_,?_,u⟩
  · simpa [B.one] using translate_on p r []
  rw [hang_level,sum_hang]
  simp_rw [translate_on]
  exact m k p B

theorem beats_reset_budget (H : Growth p) (X : LocalTests p) (G : Current p μ d lo hi)
    (f : finiteRates p) (k : 0 < K) : ∃ n q, Ready q n ∧ K < resetMass q n d := by
  by_contra! h
  exact critical_rates_infinite H X G k (reset_chains h) f

#print axioms ready_chain
#print axioms reset_chains
#print axioms beats_reset_budget
end
end Ties
