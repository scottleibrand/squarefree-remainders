import ChainPrices

/-! Keep the sum over every subset closed under descendants. Its
intersection with the path to a new vertex is either empty or a
suffix, so all internal changes telescope. -/
namespace Ties
open Finset
noncomputable section
variable {S U V : Finset Word} {p f : Word → ℝ} {j : Word} {k : ℕ}

def TailOf (S U : Finset Word) :=
  U ⊆ S ∧ ∀ i ∈ U, ∀ a ∈ S, i <+: a → a ∈ U

def offPath (U : Finset Word) (j : Word) := U.filter (fun a => ¬a <+: j)

lemma TailOf.all (S) : TailOf S S := ⟨Subset.rfl,fun _ _ _ h _ => h⟩

lemma TailOf.off (h : TailOf S U) (j) : TailOf S (offPath U j) := by
  refine ⟨(filter_subset _ _).trans h.1,?_⟩
  intro i hi a ha ia
  obtain ⟨e,g⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h.2 i e a ha ia,fun aj => g (ia.trans aj)⟩

def SuffixAt (U : Finset Word) (j : Word) (k : ℕ) :=
  k ≤ j.length ∧ ∀ a, a <+: j → (a ∈ U ↔ k ≤ a.length)

theorem TailOf.suffix (h : TailOf S U) (s : Ancestral S) (e : j ∈ U) :
    ∃ k, SuffixAt U j k := by
  let T := U.filter (fun a => a <+: j)
  obtain ⟨b,hb,min⟩ := T.exists_min_image List.length
    ⟨j,mem_filter.mpr ⟨e,List.prefix_refl _⟩⟩
  obtain ⟨eb,g⟩ := mem_filter.mp hb
  refine ⟨b.length,g.length_le,fun a ha => ⟨fun ea => min a (mem_filter.mpr ⟨ea,ha⟩),?_⟩⟩
  intro le
  exact h.2 b eb a ((s _ (h.1 e)).2 a List.nil_prefix ha) (depth_order g ha le)

lemma TailOf.untouched (h : TailOf S U) (m : j ∈ S) (e : j ∉ U) (p f C) :
    ∑ a ∈ U, addSplit p f C j a = ∑ a ∈ U, C a :=
  sum_congr rfl fun a ha => away p f C (fun g => e (h.2 a ha j m g))

theorem SuffixAt.split (h : SuffixAt U j k) (C : State) :
    ∑ a ∈ U, C a = (∑ a ∈ offPath U j, C a) + (part C j k j.length + C j) := by
  have eq : U.filter (fun a => a <+: j) = insert j (sectionAt j k j.length) := by
    ext a
    rw [mem_filter,mem_insert,mem_section le_rfl]
    constructor
    · rintro ⟨g,e⟩
      rcases eq_or_ne a j with rfl|ne
      · exact Or.inl rfl
      exact Or.inr ⟨earlier_iff.mpr ⟨e,ne⟩,(h.2 a e).mp g⟩
    · rintro (rfl|⟨u,b⟩)
      · exact ⟨(h.2 _ (List.prefix_refl _)).mpr h.1,List.prefix_refl _⟩
      exact ⟨(h.2 _ u.1).mpr b,u.1⟩
  have out : j ∉ sectionAt j k j.length := fun f =>
    (lt_irrefl _ (((mem_section le_rfl).mp f).1.2))
  have d := sum_filter_add_sum_filter_not U (fun a => a <+: j) C
  rw [eq,sum_insert out,←part_sum le_rfl] at d
  unfold offPath
  rw [←d,add_comm (C j),add_comm _ (∑ a ∈ U.filter (fun a => ¬a <+: j), C a)]

lemma SuffixAt.change (h : SuffixAt U j k) (p f C) :
    ∑ a ∈ U, addSplit p f C j a =
      (∑ a ∈ offPath U j, C a) + (evalPath p f C j k - children p f j) := by
  have keep : ∑ a ∈ offPath U j, addSplit p f C j a = ∑ a ∈ offPath U j, C a :=
    sum_congr rfl fun _ e => away _ _ _ (mem_filter.mp e).2
  rw [h.split,keep,part_path _ _ _ h.1 le_rfl,at_birth,
      show evalPath p f C j j.length = pushSoft (p j) (f j) (leaf p f j) by
        rw [evalPath,input_band_end]]
  abel

#print axioms TailOf.suffix
#print axioms SuffixAt.change
end
end Ties
