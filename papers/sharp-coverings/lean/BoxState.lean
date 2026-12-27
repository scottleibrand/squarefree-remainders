import BoxAxisLaw
import BoxBoost
import BoxGrid

namespace Protected
open Finset
open scoped Classical
noncomputable section

abbrev Point := ℕ → ℕ

def seen (a : ℕ → ℕ) (P : Finset ℕ) (d : ℕ) (x : Point) :=
  ∀ p ∈ P, x p ≡ a d [MOD p^(d.factorization p)]

def both (a : ℕ → ℕ) (P : Finset ℕ) (d e : ℕ) (x : Point) :=
  seen a P d x ∧ seen a P e x

def active (F : Finset ℕ) (q : ℕ) := F.filter (Layer q)

def good (A : ℕ → Axis) (n : ℕ) (a : ℕ → ℕ) (F P : Finset ℕ) (x : Point) : Prop :=
  (∀ p ∈ P, clean (A p) p n (x p)) ∧
  ∀ d ∈ F, d.primeFactors ⊆ P → ¬seen a P d x

structure State (A : ℕ → Axis) (n : ℕ) (a : ℕ → ℕ) (F P : Finset ℕ)
    (V : ℕ → ℝ) (L : Law Point) : Prop where
  hits : ∀ d ∈ F, ∀ e ∈ F, L.prob (both a P d e) ≤ joint A P d e
  survives : 1 - ∑ p ∈ P, V p ≤ L.prob (good A n a F P)

lemma past_new {q : ℕ} (hq : q.Prime) : past (q+1) = insert q (past q) := by
  ext p
  simp only [in_past,mem_insert]
  rcases eq_or_ne p q with rfl|ne
  · simp [hq]
  simp [ne, show p < q+1 ↔ p < q by omega]

lemma past_same {q : ℕ} (hq : ¬q.Prime) : past (q+1) = past q := by
  ext p
  rcases eq_or_ne p q with rfl|ne
  · simp [hq]
  simp [show p < q+1 ↔ p < q by omega]

lemma seen_iff (a : ℕ → ℕ) (q d : ℕ) (x : Point) (r : ℕ) :
    seen a (insert q (past q)) d (Function.update x q r) ↔
      seen a (past q) d x ∧ r ≡ a d [MOD q^(d.factorization q)] := by
  constructor
  · intro g
    refine ⟨fun p hp => ?_,by simpa using g q (mem_insert_self ..)⟩
    simpa [(in_past.mp hp).1.ne] using g p (mem_insert_of_mem hp)
  rintro ⟨g,h⟩ p hp
  rcases mem_insert.mp hp with rfl|hp
  · simpa using h
  simpa [(in_past.mp hp).1.ne] using g p hp

def permitted (A : ℕ → Axis) (n : ℕ) (a : ℕ → ℕ) (F : Finset ℕ) (q : ℕ) (x : Point) (r : ℕ) :=
  clean (A q) q n r ∧ ∀ d ∈ active F q, ¬(seen a (past q) d x ∧ r ≡ a d [MOD q^(d.factorization q)])

lemma extend_good {A : ℕ → Axis} {n q r : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {x : Point}
    (g : good A n a F (past q) x) (h : permitted A n a F q x r) :
    good A n a F (insert q (past q)) (Function.update x q r) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · simpa using h.1
    simpa [(in_past.mp hp).1.ne] using g.1 p hp
  intro d hd sub seenD
  have y := (seen_iff ..).mp seenD
  by_cases u : q ∈ d.primeFactors
  · exact h.2 d (mem_filter.mpr ⟨hd,u,sub⟩) y
  have t : d.primeFactors ⊆ past q := by
    intro p hp
    exact (mem_insert.mp (sub hp)).resolve_left (fun e => u (e ▸ hp))
  exact g.2 d hd t y.1

def change (A : ℕ → Axis) (n : ℕ) (a : ℕ → ℕ) (F : Finset ℕ) (q : ℕ)
    (D : Law ℕ) (x : Point) :=
  (D.boost (permitted A n a F q x)).map (Function.update x q)

def demand (A : ℕ → Axis) (a : ℕ → ℕ) (F : Finset ℕ) (q : ℕ) (x : Point) :=
  ∑ d ∈ active F q, w A q d * flag (seen a (past q) d x)

lemma permit_lower {A : ℕ → Axis} {n q : ℕ} {a : ℕ → ℕ} {F : Finset ℕ} {D : Law ℕ}
    (size : ∀ d ∈ F, d < n) (rd : Reads (A q) q n D) (x : Point) :
    1 - demand A a F q x ≤ D.prob (permitted A n a F q x) := by
  apply D.avoid _ (active F q)
    (fun d r => seen a (past q) d x ∧ r ≡ a d [MOD q^(d.factorization q)])
    (clean (A q) q n) _ rd.2.1 _ (fun _ g h => ⟨g,h⟩)
  intro d hd
  obtain ⟨inF,lay⟩ := mem_filter.mp hd
  by_cases e : seen a (past q) d x
  · have le := (Nat.factorization_lt q (Layer.nz lay)).trans (size d inF)
    simp only [e,true_and,flag_yes,mul_one]
    exact rd.2.2 _ le.le _
  simp [e,flag,Law.prob]

#print axioms permit_lower
end
end Protected
