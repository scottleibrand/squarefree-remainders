import TripleFans
namespace TripleCount
open Finset
open scoped Classical
noncomputable section

def bit (U : Tiles) (i : ℕ) : ℤ := if i ∈ U then 1 else 0
def diff (U V : Tiles) : Code := fun i => bit U i - bit V i

lemma score_diff {S U V : Tiles} (su : U ⊆ S) (sv : V ⊆ S) (f : ℕ → ℝ) :
    score S (diff U V) f = ∑ i ∈ U, f i - ∑ i ∈ V, f i := by
  have calcBit (R : Tiles) (r : R ⊆ S) :
      (∑ i ∈ S, (bit R i:ℝ)*f i) = ∑ i ∈ R, f i := by
    simp [bit,ite_mul,sum_ite_mem,inter_eq_right.mpr r]
  simp only [score,diff,Int.cast_sub,sub_mul,sum_sub_distrib,calcBit U su,calcBit V sv]

lemma orderedDetect {S U V W : Tiles} {x : Sheet} {M : ℕ → Tiles} (hx : x ∈ rows S M)
    {l w : ℝ} (su : U ⊆ S) (sv : V ⊆ S) (sw : W ⊆ S) (ne : U ≠ V)
    (pair : |(∑ i ∈ U, val l x i) - ∑ i ∈ V, val l x i| < w)
    (third : |(∑ i ∈ W, val l x i) - ∑ i ∈ U, val l x i| < w)
    (j : ℕ) (hj : j ∈ S) (eq : bit U j = bit V j) (sep : bit W j ≠ bit U j)
    (late : ∀ t ∈ S, j < t → bit U t = bit V t ∧ bit U t = bit W t) :
    x ∈ detected S M l w := by
  let D := S.filter (fun t => bit U t ≠ bit V t)
  have nd : D.Nonempty := by
    by_contra h
    apply ne
    ext t
    by_cases hu : t ∈ U <;> by_cases hv : t ∈ V
    · simp [hu,hv]
    · exact (h ⟨t,mem_filter.mpr ⟨su hu,by simp [bit,hu,hv]⟩⟩).elim
    · exact (h ⟨t,mem_filter.mpr ⟨sv hv,by simp [bit,hu,hv]⟩⟩).elim
    · simp [hu,hv]
  let i := D.max' nd
  have mi : i ∈ D := D.max'_mem nd
  obtain ⟨hi,di⟩ := mem_filter.mp mi
  have ij : i < j := lt_of_le_of_ne (le_of_not_gt (fun h => di (late i hi h).1))
    (fun e => di (by rw [e];exact eq))
  have hs : diff U V ∈ signs D := by
    apply rowSpec.mpr
    constructor
    · intro t ht
      have a := (mem_filter.mp ht).2
      by_cases hu : t ∈ U <;> by_cases hv : t ∈ V <;> simp [diff,bit,hu,hv] at a ⊢
    · intro t ht
      have e : bit U t = bit V t := by
        by_cases h : t ∈ S
        · exact by_contra fun e => ht (mem_filter.mpr ⟨h,e⟩)
        · simp [bit,mt (@su t) h,mt (@sv t) h]
      exact sub_eq_zero.mpr e
  have hd : diff W U ∈ fans (pref S j) (diff U V) := by
    apply rowSpec.mpr
    constructor
    · intro t _
      by_cases hu : t ∈ U <;> by_cases hv : t ∈ V <;> by_cases hw : t ∈ W <;>
        simp [diff,bit,hu,hv,hw,compatible]
    · intro t ht
      by_cases h : t ∈ S
      · exact sub_eq_zero.mpr (late t h (lt_of_not_ge fun a =>
          ht (mem_filter.mpr ⟨h,a⟩))).2.symm
      · simp [diff,bit,mt (@su t) h,mt (@sw t) h]
  have sub : D ⊆ pref S i := fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,D.le_max' t ht⟩
  refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨D,mem_filter.mpr
    ⟨mem_powerset.mpr sub,mi⟩,mem_biUnion.mpr ⟨diff U V,hs,mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨hj,ij⟩,mem_biUnion.mpr ⟨diff W U,mem_filter.mpr
        ⟨hd,sub_ne_zero.mpr sep⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_⟩,?_⟩⟩⟩⟩⟩⟩
  · rwa [slab,score_diff su sv]
  · rwa [slab,score_diff sw su]
end
end TripleCount
#print axioms TripleCount.orderedDetect

namespace TripleCount
open Finset
open scoped Classical
theorem escape {S : Tiles} {x : Sheet} {M : ℕ → Tiles} (hx : x ∈ rows S M)
    {l w : ℝ} (safe : x ∉ detected S M l w) : Free w S (val l x) := by
  intro U su V sv W sw uv uw vw
  by_contra! h
  obtain ⟨a,b,c⟩ := h
  let D := S.filter fun t => ¬ (bit U t = bit V t ∧ bit U t = bit W t)
  have nd : D.Nonempty := by
    by_contra k
    apply uv
    ext i
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V
    · simp [hu,hv]
    · exact (k ⟨i,mem_filter.mpr ⟨su hu,by simp [bit,hu,hv]⟩⟩).elim
    · exact (k ⟨i,mem_filter.mpr ⟨sv hv,by simp [bit,hu,hv]⟩⟩).elim
    · simp [hu,hv]
  let j := D.max' nd
  have mj : j ∈ D := D.max'_mem nd
  obtain ⟨hj,d⟩ := mem_filter.mp mj
  have late : ∀ t ∈ S, j < t → bit U t = bit V t ∧ bit U t = bit W t := by
    intro t ht h
    exact by_contra fun e => h.not_ge (D.le_max' t (mem_filter.mpr ⟨ht,e⟩))
  apply safe
  by_cases e : bit U j = bit V j
  · exact orderedDetect hx su sv sw uv a (by rw [abs_sub_comm];exact b) j hj e
      (fun f => d ⟨e,f.symm⟩) late
  by_cases f : bit U j = bit W j
  · exact orderedDetect hx su sw sv uw b (by rw [abs_sub_comm];exact a) j hj f
      (Ne.symm e) fun t ht q => (late t ht q).symm
  have g : bit V j = bit W j := by
    by_cases hu : j ∈ U <;> by_cases hv : j ∈ V <;> by_cases hw : j ∈ W <;>
      simp [bit,hu,hv,hw] at e f ⊢
  exact orderedDetect hx sv sw su vw c a j hj g e fun t ht q =>
    ⟨(late t ht q).1.symm.trans (late t ht q).2,(late t ht q).1.symm⟩

end TripleCount
#print axioms TripleCount.escape
