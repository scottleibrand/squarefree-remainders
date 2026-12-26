import RosterStatement

/-! A deterministic way to thin a family of shifts. At each step retain
a common shift witnessing progress for at least an η fraction of the
remaining inputs. An input already over budget always counts as progress. -/
namespace Roster
open Finset RosterStatement TowellStatement
open scoped Classical
noncomputable section
variable {P S T U V : Finset ℕ} {η M : ℝ} {j W n s : ℕ}

private lemma incident (P T : Finset ℕ) (n p : ℕ) :
    p ∈ seen P T n ↔ p ∈ P ∧ ∃ t ∈ T, t ≡ n [MOD p^2] := by
  constructor
  · rintro h
    obtain ⟨⟨q,t⟩,m,e⟩ := mem_image.mp h
    change q = p at e
    subst q
    obtain ⟨m,eq⟩ := mem_filter.mp m
    exact ⟨(mem_product.mp m).1,t,(mem_product.mp m).2,eq⟩
  rintro ⟨m,t,mt,eq⟩
  exact mem_image.mpr ⟨(p,t),mem_filter.mpr ⟨mem_product.mpr ⟨m,mt⟩,eq⟩,rfl⟩

private lemma seen_sub (P T : Finset ℕ) (n : ℕ) : seen P T n ⊆ P :=
  fun _ m => ((incident ..).mp m).1

private lemma seen_more (P T : Finset ℕ) (n s : ℕ) :
    seen P T n ⊆ seen P (insert s T) n := by
  intro p m
  obtain ⟨mp,t,mt,e⟩ := (incident ..).mp m
  exact (incident ..).mpr ⟨mp,t,mem_insert_of_mem mt,e⟩

private lemma costly_more (pr : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (gt : M < weight (seen P T n)) (s : ℕ) :
    M < weight (seen P (insert s T) n) := by
  apply gt.trans_le
  apply prod_le_prod_of_subset_of_one_le₀ (seen_more P T n s)
  · intro p _
    positivity
  intro p mp _
  exact_mod_cast (pr p (seen_sub _ _ _ mp)).1.one_lt.le

private lemma seen_factorial (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    (P.card.factorial:ℝ) ≤ weight P := by
  rw [weight,← Nat.cast_prod,Nat.cast_le]
  induction P using induction_on_max with
  | empty => simp
  | insert p A top ih =>
    have pp := (pr p (mem_insert_self ..)).1.pos
    have sub : A ⊆ Ioo 0 p := fun q m =>
      mem_Ioo.mpr ⟨(pr q (mem_insert_of_mem m)).1.pos,top q m⟩
    have sz := card_le_card sub
    rw [Nat.card_Ioo] at sz
    have out : p ∉ A := fun m => (top p m).false
    rw [card_insert_of_notMem out,Nat.factorial_succ,prod_insert out]
    exact Nat.mul_le_mul (by omega) (ih fun q m => pr q (mem_insert_of_mem m))

private lemma common (ne : S.Nonempty) (f : ℕ → ℕ → Prop)
    (mass : ∀ n ∈ V, η*S.card ≤ ((S.filter (f n)).card:ℝ)) :
    ∃ s ∈ S, η*V.card ≤ ((V.filter (fun n => f n s)).card:ℝ) := by
  apply exists_le_of_sum_le ne
  calc
    _ = ∑ _ ∈ V, η*S.card := by simp only [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ n ∈ V, ((S.filter (f n)).card:ℝ) := sum_le_sum mass
    _ = ∑ n ∈ V, ∑ s ∈ S, if f n s then (1:ℝ) else 0 := by
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by rw [sum_comm];simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private def progress (P T : Finset ℕ) (M : ℝ) (j n : ℕ) : Prop :=
  M < weight (seen P T n) ∨ j ≤ (seen P T n).card

private lemma step (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) (el : η ≤ 1)
    (bad : difficult P S η M n) (old : progress P T M j n) :
    η*S.card ≤ ((S.filter (fun s => progress P (insert s T) M (j+1) n)).card:ℝ) := by
  by_cases gt : M < weight (seen P T n)
  · have eq : S.filter (fun s => progress P (insert s T) M (j+1) n) = S :=
      filter_eq_self.mpr fun s _ => Or.inl (costly_more pr gt s)
    rw [eq]
    exact mul_le_of_le_one_left (by positivity) el
  apply (bad _ (seen_sub P T n) (le_of_not_gt gt)).le.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s m
  obtain ⟨ms,p,mp,out,hit⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨ms,Or.inr ?_⟩
  have grow : seen P T n ⊂ seen P (insert s T) n :=
    ⟨seen_more ..,fun back => out (back ((incident ..).mpr ⟨mp,s,mem_insert_self ..,hit⟩))⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (old.resolve_left gt) (card_lt_card grow))

private lemma retain (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) (ep : 0 < η)
    (el : η ≤ 1) (ne : S.Nonempty) (bad : ∀ n ∈ U, difficult P S η M n) (j : ℕ) :
    ∃ T ⊆ S, T.card ≤ j ∧ ∃ V ⊆ U, η^j*U.card ≤ (V.card:ℝ) ∧
      ∀ n ∈ V, progress P T M j n := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,le_rfl,U,Subset.rfl,by simp,fun _ _ => Or.inr (Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨T,sub,c,V,inc,size,h⟩ := ih
    obtain ⟨s,ms,large⟩ := common (V:=V) ne (fun n s => progress P (insert s T) M (j+1) n)
      (fun n m => step pr el (bad n (inc m)) (h n m))
    refine ⟨insert s T,insert_subset ms sub,(card_insert_le ..).trans (Nat.succ_le_succ c),
      _,(filter_subset ..).trans inc,?_,fun _ m => (mem_filter.mp m).2⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left size ep.le).trans large

theorem pick (pr : ∀ p ∈ P, p.Prime ∧ 2 < p) (ep : 0 < η) (el : η ≤ 1)
    (high : M < (W.factorial:ℝ)) (bad : ∀ n ∈ U, difficult P S η M n) :
    ∃ T ⊆ S, T.card ≤ W ∧ ∃ V ⊆ U, η^W*U.card ≤ (V.card:ℝ) ∧
      ∀ n ∈ V, M < weight (seen P T n) := by
  rcases S.eq_empty_or_nonempty with z|ne
  · subst S
    refine ⟨∅,Subset.rfl,Nat.zero_le _,U,Subset.rfl,
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ ep.le el),?_⟩
    intro n m
    by_contra! low
    have h := bad n m _ (seen_sub ..) low
    simp [missed] at h
  obtain ⟨T,sub,c,V,inc,size,h⟩ := retain pr ep el ne bad W
  refine ⟨T,sub,c,V,inc,size,fun n m => ?_⟩
  rcases h n m with gt|many
  · exact gt
  exact (high.trans_le (Nat.cast_le.mpr (Nat.factorial_le many))).trans_le
    (seen_factorial (fun p mp => pr p (seen_sub P T n mp)))

#print axioms pick

end
end Roster
