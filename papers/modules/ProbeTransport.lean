import ProbeModel

/-! A shift can have many labels, and distinct shifts can share the same
residue. Compare label membership at each index before taking expectations. -/
namespace Probe
open Finset TowellStatement
open scoped Classical
noncomputable section
variable {P I : Finset ℕ} {a b : ℕ → ℕ} {F G : Score} {X Y : Labels}
variable {p q i t u : ℕ}

/-- Agreement of the labelled records at all corresponding indices. -/
def aligned (I : Finset ℕ) (a b : ℕ → ℕ) (X Y : Labels) :=
  ∀ q : ℕ, ∀ i ∈ I, (q,a i) ∈ X ↔ (q,b i) ∈ Y

lemma row_mem (hi : i ∈ I) :
    (q,a i) ∈ row (I.image a) p t ↔ q = p ∧ a i ≡ t [MOD p^2] := by
  have m := mem_image_of_mem a hi
  by_cases eq : q = p
  · subst q
    simp only [row,observed,mem_filter,mem_product,mem_singleton,m,true_and]
  simp only [row,observed,mem_filter,mem_product,mem_singleton,eq,false_and]

lemma align_step (same : aligned I a b X Y)
    (rel : ∀ i ∈ I, a i ≡ t [MOD p^2] ↔ b i ≡ u [MOD p^2]) :
    aligned I a b (X ∪ row (I.image a) p t) (Y ∪ row (I.image b) p u) := by
  intro q i hi
  rw [mem_union,mem_union,same q i hi,row_mem hi,row_mem hi,rel i hi]

/-- For each independent draw, permit any permutation that preserves
its incidences with the two indexed families. -/
def matched (I : Finset ℕ) (a b : ℕ → ℕ) (p : ℕ) :=
  ∃ σ : ℕ → ℕ, Set.MapsTo σ (range (p^2)) (range (p^2)) ∧
    Set.InjOn σ (range (p^2)) ∧
    ∀ t ∈ range (p^2), ∀ i ∈ I, a i ≡ t [MOD p^2] ↔ b i ≡ σ t [MOD p^2]

theorem model_aligned (matchPrimes : ∀ p ∈ P, matched I a b p)
    (same : ∀ X Y, aligned I a b X Y → F X = G Y) :
    model P (I.image a) F = model P (I.image b) G := by
  induction P using Finset.strongInductionOn generalizing F G with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · let p := P.max' hp
      have m : p ∈ P := max'_mem P hp
      obtain ⟨σ,mp,inj,rel⟩ := matchPrimes p m
      conv_lhs => rw [model,dite_eq_left hp]
      conv_rhs => rw [model,dite_eq_left hp]
      dsimp only
      congr 1
      refine sum_nbij σ mp inj (surjOn_of_injOn_of_card_le _ mp inj le_rfl) ?_
      intro t ht
      exact ih (P.erase p) (erase_ssubset m)
        (fun r hr => matchPrimes r (mem_of_mem_erase hr))
        (fun X Y eq => same _ _ (align_step eq (rel t ht)))
    conv_lhs => rw [model,dite_eq_right hp]
    conv_rhs => rw [model,dite_eq_right hp]
    exact same ∅ ∅ (by simp [aligned])

lemma hit_image (P I : Finset ℕ) (a : ℕ → ℕ) (X : Labels) :
    allHit P (I.image a) X ↔ ∀ i ∈ I, ∃ p ∈ P, (p,a i) ∈ X := by
  constructor
  · exact fun ok i hi => ok _ (mem_image_of_mem _ hi)
  intro ok s hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact ok _ hi

theorem risk_aligned (matchPrimes : ∀ p ∈ P, matched I a b p) :
    risk P (I.image a) = risk P (I.image b) := by
  apply model_aligned matchPrimes
  intro X Y eq
  have e : allHit P (I.image a) X ↔ allHit P (I.image b) Y := by
    rw [hit_image,hit_image]
    exact forall_congr' fun i => forall_congr' fun hi =>
      exists_congr fun q => and_congr_right fun _ => eq q i hi
  rw [score,score,e]

#print axioms model_aligned
#print axioms risk_aligned

end
end Probe
