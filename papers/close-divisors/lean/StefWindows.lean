import StefBoxes

/-! Endpoint conventions in the statements of Stef and Tenenbaum, and the
maximum number of divisors in a half-open logarithmic window. -/
namespace StefPrime
open StefCount Real Finset Filter
open scoped Classical
noncomputable section

def binDiv (n : ℕ) (d u : ℝ) :=
  n.divisors.filter fun k : ℕ => u < log k ∧ log k ≤ u + d

def delta (d : ℝ) (n : ℕ) : ℕ :=
  sSup (Set.range fun u => (binDiv n d u).card)

lemma div_le {n : ℕ} (d u : ℝ) : (binDiv n d u).card ≤ delta d n := by
  have b : BddAbove (Set.range fun v => (binDiv n d v).card) := by
    refine ⟨n.divisors.card, ?_⟩
    rintro _ ⟨v,rfl⟩
    exact card_le_card (filter_subset _ _)
  exact le_csSup b ⟨u,rfl⟩

lemma delta_pos {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) : 1 ≤ delta d n := by
  have w : 1 ∈ binDiv n d (-d) := by
    simp [binDiv,Nat.mem_divisors,hn.ne',hd]
  exact le_trans (card_pos.mpr ⟨1,w⟩) (div_le d (-d))

lemma ratio {p q n : ℕ} (hn : 0 < n) (hp : p ∣ n) (hq : q ∣ n) (d : ℝ) :
    exp d * p ≤ q ↔ d + log p ≤ log q := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hp hn
  have q0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hq hn
  rw [← log_le_log_iff (by positivity) q0,log_mul (exp_pos _).ne' p0.ne',log_exp]

theorem delta_eq_one {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    delta d n = 1 ↔ Sparse (exp d) n := by
  constructor
  · intro h p q hp hq pq
    rw [ratio hn hp hq]
    by_contra! lt
    let u := log q - d
    have pm : p ∈ binDiv n d u := by
      have p0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hp hn
      have l := log_le_log p0 (show (p:ℝ) ≤ q by exact_mod_cast pq.le)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp,hn.ne'⟩,by unfold u; constructor <;> linarith⟩
    have qm : q ∈ binDiv n d u := by
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hn.ne'⟩,by unfold u; constructor <;> linarith⟩
    exact pq.ne (card_le_one.mp ((div_le d u).trans h.le) p pm q qm)
  · intro h
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (delta_pos hn hd)
    rintro _ ⟨u,rfl⟩
    have no {p q : ℕ} (hp : p ∈ binDiv n d u) (hq : q ∈ binDiv n d u)
        (pq : p < q) : False := by
      obtain ⟨m,lp,_⟩ := mem_filter.mp hp
      obtain ⟨k,_,uq⟩ := mem_filter.mp hq
      have dp := (Nat.mem_divisors.mp m).1
      have dq := (Nat.mem_divisors.mp k).1
      linarith only [lp,uq,(ratio hn dp dq d).mp (h p q dp dq pq)]
    exact card_le_one.mpr fun p hp q hq =>
      le_antisymm (le_of_not_gt (no hq hp)) (le_of_not_gt (no hp hq))

def separated (A : ℝ) (N : ℕ) :=
  (Ioc 0 N).filter fun n => ∀ p q : ℕ, p ∣ n → q ∣ n → p < q → A*p < q

def quiet (d : ℝ) (N : ℕ) := (Ioc 0 N).filter fun n => delta d n = 1

theorem quiet_eq {d : ℝ} (hd : 0 < d) (N : ℕ) :
    quiet d N = exceptions (exp d) N := by
  ext n
  rw [quiet,mem_filter,mem_Ioc,StefCount.mem]
  exact and_congr_right fun h => delta_eq_one h.1 hd

theorem bracket (A : ℝ) (N : ℕ) :
    exceptions (A+1) N ⊆ separated A N ∧ separated A N ⊆ exceptions A N := by
  constructor
  · intro n hn
    obtain ⟨m,h⟩ := StefCount.mem.mp hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr m,?_⟩
    intro p q hp hq pq
    have p0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hp m.1
    linarith only [p0,h p q hp hq pq]
  · intro n hn
    obtain ⟨m,h⟩ := mem_filter.mp hn
    exact StefCount.mem.mpr ⟨mem_Ioc.mp m,fun p q hp hq pq => (h p q hp hq pq).le⟩

end
end StefPrime
#print axioms StefPrime.delta_eq_one
#print axioms StefPrime.quiet_eq
#print axioms StefPrime.bracket
