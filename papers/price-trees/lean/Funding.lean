import LocalTimes

/-! All interaction, stopping and cost comparisons are deduced from
single-test slope conditions and a supply of comparison prices. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {T : Scale p} {δ b : ℝ} {U V : Finset Word}
  {c : Word → ℝ} {m : ℕ}

structure Funding (T : Scale p) (δ b : ℝ) (U V : Finset Word) (c : Word → ℝ) : Prop where
  subset : U ⊆ V
  tree : Ancestral V
  init : Charge V c
  zero : ∀ u ∈ U, c u = 0
  unit : ∑ i ∈ V, p i*c i = 1
  cap : ∀ r ∈ V, ∑ i ∈ cut r V, p i*c i ≤ T.tick r * (δ*p r)
  compare : CompareAt T b V c

theorem Funding.available (H : Growth p) (Y : SlopeBounds p δ) (F : Funding T δ b U V c)
    (Q : Priority p) :
    ∃ A, Times V A ∧ Paid V Q A c ∧ (∀ r, A r ≤ T.tick r) ∧
      (∀ r ∈ U, b*T.tick r ≤ A r) := by
  obtain ⟨A,tm,pay⟩ := peel F.tree (Y.signs Q) F.init
  have paid : Paid V Q A c := pay
  refine ⟨A,tm,paid,?_,?_⟩
  · intro r
    by_cases inV : r ∈ V
    · have g := paid.upper tm r (δ*p r) (fun t h => Y.income_bound Q _ (tm.tree t) r h)
      exact le_of_mul_le_mul_right (g.trans (F.cap r inV)) (mul_pos Y.pos (H.pos _))
    · rw [tm.off r inV]; exact (T.pos _).le
  · intro r hr
    obtain ⟨q,hq,g⟩ := F.compare Q A tm r (F.subset hr)
    exact g.trans (paid.lower tm r q hq)

theorem Funding.trials (H : Growth p) (Y : SlopeBounds p δ) (pass : Pass p)
    (F : Funding T δ b U V c) (Q : Choice m → Priority p) :
    ∃ P : Trials V m, OnTime T b U P Q := by
  choose A times paid cap low using fun a => F.available H Y (Q a)
  let P : Trials V m := {
    Q := book H pass V
    S := fun a => active V (A a)
    A := A
    stops := fun a => (times a).until
    legal := fun a t => ⟨active_sub _ _ _,(times a).tree t⟩
    area := fun a => ((paid a).account H (times a)).int
    unit := fun a => ((paid a).account H (times a)).value.trans F.unit }
  have actual : Actual T P := by
    refine ⟨cap,fun _ _ => mem_cut,?_⟩
    intro v s hs ne
    exact debt_floor H hs ne
  refine ⟨P,actual,fun a => (times a).tree,fun _ _ ht => active_empty _ _ ht,low,
    fun a x _ => (paid a x).int,fun a x hx => (paid a x).value.trans (F.zero _ hx),?_⟩
  intro a x _ t
  change |score (Q a) (active V (A a) t) x| ≤ 1
  by_cases hx : x ∈ active V (A a) t
  · exact Y.bound (Q a) _ ((times a).tree _) x hx
  · rw [score_absent _ ((times a).tree _) hx,abs_zero]
    norm_num

def Covered (T : Scale p) (δ b : ℝ) := ∀ U, ∃ V c, Funding T δ b U V c

theorem funded_obstruction (H : Growth p) (Y : SlopeBounds p δ) (pass : Pass p)
    (mass : PersistentMass T.weight) (hb : 0 < b) (F : Covered T δ b) :
    ¬ finiteRates p := by
  apply no_finite_schedule H mass hb
  intro U m Q
  obtain ⟨V,c,h⟩ := F U
  exact ⟨V,h.subset,h.trials H Y pass Q⟩

#print axioms Funding.trials
#print axioms funded_obstruction
end
end Ties
