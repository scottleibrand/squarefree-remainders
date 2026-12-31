import TripleMesh
import TripleUpper

namespace TripleCount
open Real Finset Filter
open StefPrime (delta binDiv div_le ratio)
open scoped Classical
noncomputable section

theorem hooley {n : ℕ} (hn : 0 < n) (d : ℝ) :
    delta d n ≤ 2 ↔ Sparse (exp d) n := by
  constructor
  · intro h p q r hp hq hr pq qr
    rw [ratio hn hp hr]
    by_contra! lt
    let u := log r - d
    have incl (i : ℕ) (hi : i ∣ n) (l : p ≤ i) (b : i ≤ r) : i ∈ binDiv n d u := by
      have m := log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hp hn : (0:ℝ) < p)
        (by exact_mod_cast l : (p:ℝ) ≤ i)
      have z := log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hi hn : (0:ℝ) < i)
        (by exact_mod_cast b : (i:ℝ) ≤ r)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi,hn.ne'⟩,by unfold u; constructor <;> linarith⟩
    exact (not_lt_of_ge ((div_le d u).trans h)) (two_lt_card_iff.mpr
      ⟨p,q,r,incl p hp le_rfl (pq.trans qr).le,incl q hq pq.le qr.le,
       incl r hr (pq.trans qr).le le_rfl,pq.ne,(pq.trans qr).ne,qr.ne⟩)
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u,rfl⟩
    by_contra! hc
    obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := two_lt_card_iff.mp hc
    have fail {p q r : ℕ} (hp : p ∈ binDiv n d u) (hq : q ∈ binDiv n d u)
        (hr : r ∈ binDiv n d u) (pq : p < q) (qr : q < r) : False := by
      obtain ⟨m,lp,_⟩ := mem_filter.mp hp
      obtain ⟨l,_⟩ := mem_filter.mp hq
      obtain ⟨o,_,ur⟩ := mem_filter.mp hr
      have dp := (Nat.mem_divisors.mp m).1
      have dr := (Nat.mem_divisors.mp o).1
      linarith only [lp,ur,(ratio hn dp dr d).mp (h p q r dp (Nat.mem_divisors.mp l).1 dr pq qr)]
    rcases lt_or_gt_of_ne ij with e|e
    · rcases lt_or_gt_of_ne jk with f|f
      · exact fail a b c e f
      rcases lt_or_gt_of_ne ik with g|g
      · exact fail a c b g f
      exact fail c a b g e
    rcases lt_or_gt_of_ne ik with f|f
    · exact fail b a c e f
    rcases lt_or_gt_of_ne jk with g|g
    · exact fail b c a g f
    exact fail c b a g e

def strict (A : ℝ) (N : ℕ) :=
  (Ioc 0 N).filter fun n => ∀ p q r : ℕ, p ∣ n → q ∣ n → r ∣ n → p < q → q < r → A*p < r

theorem bracket (A : ℝ) (N : ℕ) :
    exceptions (A+1) N ⊆ strict A N ∧ strict A N ⊆ exceptions A N := by
  constructor
  · intro n hn
    obtain ⟨m,h⟩ := mem.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr m,?_⟩
    intro p q r hp hq hr pq qr
    have p0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hp m.1
    linarith only [p0,h p q r hp hq hr pq qr]
  · intro n hn
    obtain ⟨m,h⟩ := mem_filter.mp hn
    exact mem.mpr ⟨mem_Ioc.mp m,fun p q r hp hq hr pq qr => (h p q r hp hq hr pq qr).le⟩

/-- A log-error formulation shared by the leading, Airy and polynomial targets. -/
def Band (F : ℝ → ℕ → Finset ℕ) (center precision : ℕ → ℝ) :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    exp (center N - ε * precision N) ≤ (F A N).card ∧
    ((F A N).card:ℝ) ≤ exp (center N + ε * precision N)

theorem endpoints {c s : ℕ → ℝ} (h : Band exceptions c s) :
    Band strict c s ∧ Band (fun A N => (Ioc 0 N).filter fun n => delta (log A) n ≤ 2) c s := by
  constructor
  · intro A ha ε he
    filter_upwards [h (A+1) (by linarith) ε he,h A ha ε he] with N l u
    exact ⟨l.1.trans (by exact_mod_cast card_le_card (bracket A N).1),
      (le_trans (by exact_mod_cast card_le_card (bracket A N).2) u.2)⟩
  intro A ha ε he
  filter_upwards [h A ha ε he] with N hh
  have eq : ((Ioc 0 N).filter fun n => delta (log A) n ≤ 2) = exceptions A N := by
    ext n
    rw [mem_filter,mem_Ioc,mem]
    apply and_congr_right
    intro m
    rw [hooley m.1,exp_log (by linarith : 0 < A)]
  simpa only [eq] using hh
end
end TripleCount
#print axioms TripleCount.hooley
#print axioms TripleCount.endpoints
