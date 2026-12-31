import TriplePack
import StefPNT

/- Upper transfer by Chebyshev jump boxes, avoiding a repeated-cell
approximation. Adapts the finite factorization in StefBoxes. -/
namespace TripleCount
open Real Finset Filter DivisorMean
open StefCount (reciprocal)
open StefPrime (tail factor intNN intensity Family memps psiEstimate Valid valid
  eps left right weightBox box)
open scoped Classical
noncomputable section
lemma remove (A : ℝ) (N : ℕ) (B : Finset ℕ) (pr : ∀ p ∈ B, Nat.Prime p) :
    reciprocal (exceptions A N) ≤ (∑ S ∈ admissible A N, ∏ p ∈ S, intensity p) →
    reciprocal (exceptions A N) ≤ factor B *
      ∑ S ∈ tail B (admissible A N), ∏ p ∈ S, intensity p := by
  let f := fun S : Finset ℕ => (S ∩ B,S \ B)
  let F := admissible A N
  let T := tail B F
  have inv (S) : (f S).2 ∪ (f S).1 = S := sdiff_union_inter S B
  have inj : Set.InjOn f ↑F := by
    intro S _ U _ h
    rw [← inv S,h,inv U]
  have sub : F.image f ⊆ B.powerset ×ˢ T := by
    intro a ha
    obtain ⟨S,h,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_image.mpr ⟨S,h,rfl⟩⟩
  let w := fun a : Finset ℕ × Finset ℕ =>
    (∏ p ∈ a.1, intensity p)*(∏ p ∈ a.2, intensity p)
  have nn (a) (h : a ∈ B.powerset ×ˢ T) : 0 ≤ w a := by
    obtain ⟨b,t⟩ := mem_product.mp h
    obtain ⟨S,hS,hT⟩ := mem_image.mp t
    apply mul_nonneg (prod_nonneg fun _ hi => intNN (pr _ (mem_powerset.mp b hi)))
    apply prod_nonneg
    intro p hp
    rw [← hT] at hp
    exact intNN ((memps (Nat.cast_nonneg N)).mp
      (mem_powerset.mp (mem_filter.mp hS).1 (mem_sdiff.mp hp).1)).1
  intro estimate
  apply estimate.trans
  calc
    _ = ∑ a ∈ F.image f, w a := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro S _
      have dis : Disjoint (f S).2 (f S).1 :=
        disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      unfold w
      rw [mul_comm,← prod_union dis,inv]
    _ ≤ ∑ a ∈ B.powerset ×ˢ T, w a :=
      sum_le_sum_of_subset_of_nonneg sub fun a h _ => nn a h
    _ = _ := by
      rw [factor,sum_mul,sum_product]
      apply sum_congr rfl
      intro S _
      rw [mul_sum]


def BoxFamily (w L : ℝ) (P : Finset ℕ) (a b : ℕ → ℝ) (F : Family) : Prop :=
  (∀ i ∈ P, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L) ∧
  (∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j) ∧
  (∀ S ∈ F, S ⊆ P ∧ ∀ f : ℕ → ℝ, (∀ i ∈ S, f i ∈ Set.Ioc (a i) (b i)) →
      Free w S f)

theorem upperBoxes {A : ℝ} (ha : 1 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ P a b F,
      BoxFamily (log A/2) (2*log N) P a b F ∧
      ((exceptions A N).card : ℝ) * log N ≤
        K * N * (∑ S ∈ F, ∏ i ∈ S, (b i-a i)/b i) := by
  let d := log A
  have hd : 0 < d := log_pos ha
  let Y := d+64/d^2
  have y1 : d ≤ Y := le_add_of_nonneg_right (by positivity)
  have yp := hd.trans_le y1
  have y2 : 4/(d*Y) ≤ d/16 := by unfold Y;field_simp; nlinarith [pow_pos hd 3]
  have tl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.1 (psiEstimate.and (tl.eventually (eventually_ge_atTop (max Y 256))))
  let B := ps m
  have pr (p) (hp : p ∈ B) := ((memps (Nat.cast_nonneg m)).mp hp).1
  have bf : 0 ≤ factor B :=
    sum_nonneg fun _ h => prod_nonneg fun _ hi => intNN (pr _ (mem_powerset.mp h hi))

  have h4 := log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨(log 4+5)*(factor B+1)*exp (d/2),by positivity,?_⟩
  filter_upwards [tl.eventually (eventually_ge_atTop 2)] with N hn
  let P := ps N \ B
  let F := tail B (admissible A N)
  have facts (p) (h : p ∈ P) : Valid p ∧ Y ≤ log p ∧ p.Prime ∧ p ≤ N := by
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨q,e⟩ := (memps (Nat.cast_nonneg N)).mp a
    have u : m ≤ p := le_of_not_ge (fun h => b
      ((memps (Nat.cast_nonneg m)).mpr ⟨q,by exact_mod_cast h⟩))
    obtain ⟨v,w⟩ := hm p u
    exact ⟨valid q (le_trans (le_max_right _ _) w) v,
      le_trans (le_max_left _ _) w,q,by exact_mod_cast e⟩
  have good (S) (h : S ∈ F) : S ⊆ P ∧ Free d S (fun i => log i) := by
    obtain ⟨T,t,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_filter.mp t
    exact ⟨sdiff_subset_sdiff (mem_powerset.mp u) (Subset.refl _),
      restrict v sdiff_subset⟩
  have small (S) (h : S ∈ F) : ∑ p ∈ S, eps p ≤ d/16 :=
    (sumEps hd _ (good S h).2
      Y y1 (fun p hp => (facts p ((good S h).1 hp)).2.1)).trans y2

  refine ⟨P,left,right,F,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨v,_,pp,pn⟩ := facts p hp
    have hpn := log_le_log (show 0 < (p:ℝ) by exact_mod_cast pp.pos) (show (p:ℝ) ≤ N by exact_mod_cast pn)
    exact ⟨v.lo,v.lt,by linarith [v.hi]⟩
  · intro p hp q _ pq
    have v := (facts p hp).1
    have po : 0 < Chebyshev.psi p :=
      lt_of_le_of_ne (Chebyshev.psi_nonneg _) (fun e => by
        have b := v.lt;unfold right at b;rw [← e,log_zero] at b;linarith [v.lo])
    exact log_le_log po (Chebyshev.psi_mono (by exact_mod_cast (show p ≤ q-1 by omega)))

  · exact fun S h => ⟨(good S h).1,safeBox (good S h).2 (fun p hp =>
      (facts p ((good S h).1 hp)).1) (small S h)⟩
  have lift : (∑ S ∈ F, ∏ p ∈ S, intensity p) ≤ exp (d/2) * (∑ S ∈ F, ∏ p ∈ S, box p) := by
    rw [mul_sum]
    exact sum_le_sum fun S h => weightBox (fun p hp => (facts p ((good S h).1 hp)).1) (small S h)
  have hi := (remove A N B pr (support ha N)).trans (mul_le_mul_of_nonneg_left lift bf)
  have nn : 0 ≤ reciprocal (exceptions A N) := sum_nonneg fun _ _ => by positivity
  have high := hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    (nonneg_of_mul_nonneg_right (nn.trans hi) (by
      have one : 1 ≤ factor B := by
        unfold factor
        simpa using (single_le_sum (f:=fun S => ∏ p ∈ S, intensity p)
          (fun s hs => prod_nonneg fun p hp => intNN (pr p (mem_powerset.mp hs hp)))
          (empty_mem_powerset B))
      linarith)))
  exact (transfer N A).trans ((mul_le_mul_of_nonneg_left high (by positivity :
    0 ≤ (log 4+5)*(N:ℝ))).trans_eq (by unfold box; ring))
end
end TripleCount
#print axioms TripleCount.upperBoxes
