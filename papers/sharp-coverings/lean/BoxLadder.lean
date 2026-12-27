import BoxOdd
namespace Protected
open Finset Real
open scoped Classical
noncomputable section

def Ladder (F : Finset ℕ) (K : ℕ) (M : Finset Mark) (U : Finset ℕ) :=
  U ⊆ range K ∧ K + M.card + U.card ≤ F.card ∧
  ∀ i < K, i ∉ U → ∃ r : ℕ, 0 < r ∧ r ∣ commonOdd M ∧ 2^(i+1)*r ∈ F

theorem ladder {F : Finset ℕ} {a : ℕ → ℕ} {K x : ℕ}
    (h : common F a K) (pos : ∀ d ∈ F, 0 < d) (sx : Miss F id a x) :
    ∃ M U, Ladder F K M U := by
  obtain ⟨M,price⟩ := efficient_branches h pos sx
  refine ⟨M,missing F a x K M,filter_subset ..,price,fun i hi ok => ?_⟩
  have ex : ∃ d ∈ groupAt F a x i, efficient M i d := by
    classical
    by_contra ne
    exact ok (mem_filter.mpr ⟨mem_range.mpr hi,ne⟩)
  obtain ⟨d,hd,e⟩ := ex
  have fd : d ∈ F := (mem_filter.mp hd).1
  obtain ⟨r,g,dv,eq⟩ := odd_form (pos d fd).ne' e
  exact ⟨r,g,dv,eq ▸ fd⟩

theorem stability {c : ℝ} (hc : 0 < c) :
    ∃ H : ℕ, ∀ (S : Finset ℕ) (a : ℕ → ℕ), Minimal S a → ∀ m ∈ S,
      c*2^(S.filter (· < m)).card ≤ (m:ℝ) →
      ∃ M U, Ladder (S.filter (· < m)) ((S.filter (· < m)).card - H) M U := by
  obtain ⟨L,h⟩ := tight_at hc
  refine ⟨3*L+2,fun S a g m hm r => ?_⟩
  let F := S.filter (· < m)
  have pos (d) (hd : d ∈ F) := Nat.zero_lt_of_lt (g.1 d (mem_filter.mp hd).1)
  have miss := g.2.2 F ⟨filter_subset ..,fun sub => (lt_irrefl m) (mem_filter.mp (sub hm)).2⟩
  unfold Covers at miss
  push Not at miss
  obtain ⟨x,hx⟩ := miss
  exact ladder (x:=x) (shared (h S a g m hm r) pos) pos hx

/-- If arbitrarily many binary levels are unavailable at each bounded
odd multiplier cap then the exponential rate cannot be attained. -/
def holes (D : ℕ → Prop) : Prop :=
  ∀ R n : ℕ, ∃ U : Finset ℕ, n < U.card ∧
    ∀ i ∈ U, ∀ r : ℕ, 0 < r → r ≤ R → ¬ D (2^(i+1)*r)

theorem sparse {D : ℕ → Prop} (hd : holes D) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ (S : Finset ℕ) (a : ℕ → ℕ), Minimal S a → (∀ d ∈ S, D d) →
      ∀ m ∈ S, N ≤ (S.filter (· < m)).card → (m:ℝ) < c*2^(S.filter (· < m)).card := by
  obtain ⟨H,h⟩ := stability hc
  obtain ⟨V,large,v⟩ := hd (2^H) H
  obtain ⟨k,hk⟩ := V.exists_nat_subset_range
  refine ⟨k+H,fun S a g allowed m hm big => ?_⟩
  by_contra! r
  obtain ⟨M,U,_,budget,fill⟩ := h S a g m hm r
  have sub : V ⊆ U := by
    intro i hi
    have le := mem_range.mp (hk hi)
    by_contra miss
    obtain ⟨d,pos,dv,z⟩ := fill i (by omega) miss
    have lo : d ≤ 2^H := (Nat.le_of_dvd (commonOdd_pos M) dv).trans
      ((commonOdd_le M).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact v i hi d pos lo (allowed _ (mem_filter.mp z).1)
  have := card_le_card sub
  omega

#print axioms stability
#print axioms sparse
end
end Protected
