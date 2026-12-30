import StefCharge
namespace StefPrime.Compare
open Real MeasureTheory Finset StefGeom
open scoped Classical
noncomputable section

/-! The occupied region in the signed-sum calculation is a finite union
of intervals. Its signed update is exact, even for dependent labels. -/

def zone (w : ℝ) (S : Finset ℕ) (f : Grid) :=
  {x : ℝ | ∃ U ⊆ S, ∃ T ⊆ S, |x-((∑ i ∈ U, f i) - ∑ i ∈ T, f i)| ≤ w/2}

variable {w : ℝ} {S : Finset ℕ} {f : Grid} {i : ℕ}

lemma zone_compact (w : ℝ) (S : Finset ℕ) (f : Grid) : IsCompact (zone w S f) := by
  let B := fun U T : Finset ℕ =>
    Set.Icc (((∑ i ∈ U, f i) - ∑ i ∈ T, f i)-w/2) (((∑ i ∈ U, f i) - ∑ i ∈ T, f i)+w/2)
  have h : zone w S f = ⋃ U ∈ S.powerset, ⋃ T ∈ S.powerset, B U T := by
    ext x
    simp only [zone,Set.mem_ofPred_eq,Set.mem_iUnion,mem_powerset,exists_prop]
    refine exists_congr fun U => and_congr_right fun _ =>
      exists_congr fun T => and_congr_right fun _ => ?_
    rw [abs_le]
    unfold B
    rw [Set.mem_Icc]
    constructor <;> intro k <;> constructor <;> linarith
  rw [h]
  exact S.powerset.finite_toSet.isCompact_biUnion fun _ _ =>
    S.powerset.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

lemma zone_positive (hw : 0 < w) (S : Finset ℕ) (f : Grid) : 0 < length (zone w S f) := by
  have sub : Set.Icc (-(w/2)) (w/2) ⊆ zone w S f := fun x hx =>
    ⟨∅,empty_subset _,∅,empty_subset _,by simpa using abs_le.mpr hx⟩
  have k := measureReal_mono (μ:=volume) sub (zone_compact _ _ _).measure_lt_top.ne
  rw [volume_real_Icc] at k
  exact lt_of_lt_of_le (lt_max_of_lt_left (by linarith)) k

lemma zone_neg {z : ℝ} (h : z ∈ zone w S f) : -z ∈ zone w S f := by
  obtain ⟨U,hu,T,ht,e⟩ := h
  exact ⟨T,ht,U,hu,by rw [abs_le] at *;constructor <;> linarith⟩

lemma zone_hit (hw : 0 < w) (hi : i ∉ S) (z : ℝ)
    (live : Apart w (insert i S) (Function.update f i |z|)) : z ∉ zone w S f := by
  intro hit
  have k : |z| ∈ zone w S f := by
    rcases le_total 0 z with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h];exact zone_neg hit
  obtain ⟨U,hu,T,ht,e⟩ := k
  have ne : insert i T ≠ U := fun h => hi (hu (h ▸ mem_insert_self _ _))
  have q := live _ (insert_subset_insert i ht) _ (hu.trans (subset_insert i S)) ne
  have prev (A : Finset ℕ) (a : A ⊆ S) :
      ∑ j ∈ A, Function.update f i |z| j = ∑ j ∈ A, f j := by
    apply sum_congr rfl;intro j hj
    exact Function.update_of_ne (fun (n : j = i) => hi (n ▸ a hj)) _ _
  rw [sum_insert (fun h => hi (ht h)),Function.update_self,prev _ ht,prev _ hu,
    show |z| + (∑ j ∈ T, f j) - (∑ j ∈ U, f j) = |z| - ((∑ j ∈ U, f j) - ∑ j ∈ T, f j) by ring] at q
  linarith

lemma zone_insert (w : ℝ) (hi : i ∉ S) (f : Grid) (z : ℝ) :
    zone w (insert i S) (Function.update f i z) = addLabel (zone w S f) z := by
  let x := Function.update f i z
  have prev (U : Finset ℕ) (hu : U ⊆ S) : ∑ j ∈ U, x j = ∑ j ∈ U, f j :=
    sum_congr rfl fun j hj => Function.update_of_ne (fun (n : j = i) => hi (n ▸ hu hj)) _ _
  have new (U : Finset ℕ) (hu : U ⊆ S) :
      ∑ j ∈ insert i U, x j = z + ∑ j ∈ U, f j := by
    rw [sum_insert (fun h => hi (hu h)),prev _ hu]
    simp [x]
  have casesum (U : Finset ℕ) (hu : U ⊆ insert i S) :
      ∃ T ⊆ S, (∑ j ∈ U, x j) = ∑ j ∈ T, f j ∨ (∑ j ∈ U, x j) = z+ ∑ j ∈ T, f j := by
    by_cases m : i ∈ U
    · have l : U.erase i ⊆ S := by
        intro j hj
        exact (mem_insert.mp (hu (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      exact ⟨_,l,Or.inr (by simpa only [insert_erase m] using new _ l)⟩
    have l : U ⊆ S := fun j hj => (mem_insert.mp (hu hj)).resolve_left fun n => m (n ▸ hj)
    exact ⟨U,l,Or.inl (prev _ l)⟩
  ext y
  constructor
  · rintro ⟨U,hu,T,ht,e⟩
    obtain ⟨A,a,r⟩ := casesum _ hu
    obtain ⟨B,b,s⟩ := casesum _ ht
    change |y - ((∑ j ∈ U, x j) - ∑ j ∈ T, x j)| ≤ w/2 at e
    rcases r with r|r <;> rcases s with s|s <;> rw [r,s] at e
    · exact Or.inl ⟨_,a,_,b,e⟩
    · exact Or.inr (Or.inl ⟨_,a,_,b,by convert e using 2;ring⟩)
    · exact Or.inr (Or.inr ⟨_,a,_,b,by convert e using 2;ring⟩)
    · exact Or.inl ⟨_,a,_,b,by simpa using e⟩
  · change _ → y ∈ zone w (insert i S) x
    rintro (⟨U,u,T,v,e⟩|⟨U,u,T,v,e⟩|⟨U,u,T,v,e⟩)
    · exact ⟨_,u.trans (subset_insert _ _),_,v.trans (subset_insert _ _),
        by rw [prev _ u,prev _ v];exact e⟩
    · exact ⟨_,u.trans (subset_insert _ _),_,insert_subset_insert i v,
        by rw [prev _ u,new _ v];convert e using 2;ring⟩
    · exact ⟨_,insert_subset_insert i u,_,v.trans (subset_insert _ _),
        by rw [new _ u,prev _ v];convert e using 2;ring⟩

end
end StefPrime.Compare
#print axioms StefPrime.Compare.zone_insert
#print axioms StefPrime.Compare.zone_hit
