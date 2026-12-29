import Consecutive
import Reordering

/-! Ancestral finite tests and the two orders at a single isolated
buffer. -/
namespace Ties
open Finset
noncomputable section

def Rooted (r : Word) (S : Finset Word) : Prop :=
  ∀ u ∈ S, r <+: u ∧ (∀ a, r <+: a → a <+: u → a ∈ S)

def Ancestral (S : Finset Word) := Rooted [] S

variable {p : Word → ℝ} {i j v r : Word} {S R : Finset Word} {D N : ℕ}

theorem rooted_cut (h : Ancestral S) (r : Word) : Rooted r (cut r S) := by
  intro u hu
  obtain ⟨e,m⟩ := mem_cut.mp hu
  exact ⟨m,fun a g k => mem_cut.mpr ⟨(h u e).2 a List.nil_prefix k,g⟩⟩

lemma Rooted.here (h : Rooted r S) (ne : S.Nonempty) : r ∈ S := by
  obtain ⟨a,ha⟩ := ne
  exact (h a ha).2 r (List.prefix_refl _) (h a ha).1

lemma cut_twice (e : r <+: v) (S : Finset Word) :
    cut v (cut r S) = cut v S := by
  ext a; simp only [mem_cut]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,e.trans h.2⟩,h.2⟩⟩

lemma Rooted.inf (a : Rooted r S) (b : Rooted r R) : Rooted r (S ∩ R) := by
  intro u hu
  obtain ⟨g,h⟩ := mem_inter.mp hu
  exact ⟨(a _ g).1, fun v e f => mem_inter.mpr ⟨(a _ g).2 _ e f,(b _ h).2 _ e f⟩⟩

lemma Rooted.sup (a : Rooted r S) (b : Rooted r R) : Rooted r (S ∪ R) := by
  intro u hu
  rcases mem_union.mp hu with h|h
  · exact ⟨(a _ h).1, fun v e f => mem_union_left _ ((a _ h).2 _ e f)⟩
  · exact ⟨(b _ h).1, fun v e f => mem_union_right _ ((b _ h).2 _ e f)⟩

lemma Sorted.clean (H : Growth p) {l s : List Word} (h : Sorted p (l++i::s)) :
    ∀ a ∈ l, ¬i <+: a := by
  intro a e x
  have ne := ((List.nodup_append.mp h.1).2.2 _ e _ List.mem_cons_self).symm
  have q := (List.pairwise_append.mp h.2).2.2 a e i List.mem_cons_self
  exact (H.strict (earlier_iff.mpr ⟨x,ne⟩)).not_ge q

lemma Sorted.after (H : Growth p) {l s : List Word} (h : Sorted p (l++i::s)) :
    ∀ a ∈ s, ¬earlier a i := by
  intro a e x
  exact (H.strict x).not_ge ((List.pairwise_cons.mp (List.pairwise_append.mp h.2).2.1).1 a e)

lemma Sorted.prev (H : Growth p) {l s : List Word} (h : Sorted p (l++i::s))
    (q : Rooted r (l++i::s).toFinset) :
    ∀ a, earlier a i → r <+: a → a ∈ l := by
  intro a ai e
  have ha := (q i (List.mem_toFinset.mpr (List.mem_append_right _ List.mem_cons_self))).2 a e ai.1
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at ha
  exact ha.resolve_right (fun t => t.elim (earlier_iff.mp ai).2 (fun w => h.after H _ w ai))

namespace Groups
variable {I : Type} (G : Groups p I) {b : I}

def iso (d : Bool) (b : I) (S : Finset Word) :=
  row p ((G.rule (fun _ => d)).order S) (G.site (b,false))

theorem detected (H : Growth p)
    (P : PairAt p v D (G.site (b,false)) (G.site (b,true)))
    (path : r <+: v) (q : Rooted r S) (solo : G.Solo S b)
    (present : ∀ d, G.site (b,d) ∈ S) (size : #(cut v S) ≤ N) :
    contrast D N ≤ G.iso true b S - G.iso false b S := by
  obtain ⟨l,s,e⟩ := G.adjacent solo present
  let Q := G.rule (fun _ => false)
  have u : Q.order S = l++G.site (b,false)::G.site (b,true)::s := e _
  have set : (l++G.site (b,false)::G.site (b,true)::s).toFinset = S := by rw [←u,Q.as_set]
  have h := Q.sorted S
  rw [u] at h
  unfold iso
  rw [e,e,Bool.not_true,Bool.not_false]
  exact P.row_gap H h.1 (fun a f t => h.prev H (set.symm ▸ q) a f (path.trans t))
    (h.clean H) (fun a f => h.after H a (List.mem_cons_of_mem _ f)) (by rwa [set])

theorem nonnegative (H : Growth p)
    (P : PairAt p v D (G.site (b,false)) (G.site (b,true)))
    (path : r <+: v) (q : Rooted r S) (solo : G.Solo S b) :
    0 ≤ G.iso true b S - G.iso false b S := by
  by_cases present : ∀ d, G.site (b,d) ∈ S
  · exact (contrast_pos _ _).le.trans (G.detected H P path q solo present le_rfl)
  have e (j) (x : G.site (j,false) ∈ S) (y : G.site (j,true) ∈ S) : true = false := by
    obtain rfl := solo _ x y
    exact (present (fun d => by cases d; exact x; exact y)).elim
  rw [iso,iso,G.order_same _ (fun _ => true) (fun _ => false) e,sub_self]

end Groups
#print axioms Groups.detected
#print axioms Groups.nonnegative
end
end Ties
