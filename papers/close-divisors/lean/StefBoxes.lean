import StefPacking
namespace StefPrime
open Real Finset Filter StefCount DivisorMean
open scoped Classical
noncomputable section

def tail (B : Finset ℕ) (F : Family) := F.image fun S => S \ B
def factor (B : Finset ℕ) := ∑ S ∈ B.powerset, ∏ p ∈ S, intensity p
lemma intNN {p : ℕ} (hp : Nat.Prime p) : 0 ≤ intensity p :=
  one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.pos))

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

/-- Continuous input. Intervals are disjoint and every representative
of each retained box must work. Events for different subsets are disjoint. -/
def BoxBound : Prop := ∀ w : ℝ, 0 < w → ∃ C : ℝ, 0 < C ∧
  ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (a b : ℕ → ℝ) (F : Family),
    (∀ i ∈ P, 1 ≤ a i ∧ a i < b i ∧ b i ≤ L) →
    (∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j) →
    (∀ S ∈ F, S ⊆ P ∧ ∀ f : ℕ → ℝ, (∀ i ∈ S, f i ∈ Set.Ioc (a i) (b i)) →
      Apart w S f) →
    (∑ S ∈ F, ∏ i ∈ S, (b i-a i)/b i) ≤ C * (L^(1-beta)/(log L)^((3:ℝ)/2))

theorem reduction {A : ℝ} (ha : 1 < A) (pnt : PsiEstimate) (boxes : BoxBound) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ N : ℕ in atTop,
      reciprocal (exceptions A N) ≤ u * scale N := by
  let d := log A
  have hd : 0 < d := log_pos ha
  let Y := d+32/d^2
  have y1 : d ≤ Y := le_add_of_nonneg_right (by positivity)
  have yp := hd.trans_le y1
  have y2 : 2/(d*Y) ≤ d/16 := by unfold Y;field_simp; nlinarith [pow_pos hd 3]
  have tl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.1 (pnt.and (tl.eventually (eventually_ge_atTop (max Y 256))))
  let B := ps m
  have pr (p) (hp : p ∈ B) := ((memps (Nat.cast_nonneg m)).mp hp).1
  have bf : 0 ≤ factor B :=
    sum_nonneg fun _ h => prod_nonneg fun _ hi => intNN (pr _ (mem_powerset.mp h hi))
  obtain ⟨C,hc,hbox⟩ := boxes (d/2) (by positivity)
  refine ⟨(factor B+1)*exp (d/2)*C*2^(1-beta),by positivity,?_⟩
  obtain ⟨L₀,hL⟩ := eventually_atTop.1 hbox
  filter_upwards [tl.eventually (eventually_ge_atTop (max L₀ 2))] with N hn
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
  have good (S) (h : S ∈ F) : S ⊆ P ∧ Apart d S (fun i => log i) := by
    obtain ⟨T,t,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_filter.mp t
    exact ⟨sdiff_subset_sdiff (mem_powerset.mp u) (Subset.refl _),
      fun _ h1 _ h2 => v _ (h1.trans sdiff_subset) _ (h2.trans sdiff_subset)⟩
  have small (S) (h : S ∈ F) : ∑ p ∈ S, eps p ≤ d/16 :=
    (sumEps hd _ (good S h).2 (fun p hp => (facts p ((good S h).1 hp)).2.2.1.pos)
      Y y1 (fun p hp => (facts p ((good S h).1 hp)).2.1)).trans y2
  have h1 : 2 ≤ log N := (le_max_right _ _).trans hn
  have a : 0 < log N := by linarith
  have bb := hL (2*log N) (by linarith [(le_max_left _ _).trans hn]) P left right F
    (by
      intro p hp
      obtain ⟨v,_,pp,pn⟩ := facts p hp
      have hpn := log_le_log (show 0 < (p:ℝ) by exact_mod_cast pp.pos) (show (p:ℝ) ≤ N by exact_mod_cast pn)
      exact ⟨v.lo,v.lt,by linarith [v.hi]⟩)
    (by
      intro p hp q _ pq
      have v := (facts p hp).1
      have po : 0 < Chebyshev.psi p :=
        lt_of_le_of_ne (Chebyshev.psi_nonneg _) (fun e => by
          have b := v.lt;unfold right at b;rw [← e,log_zero] at b;linarith [v.lo])
      exact log_le_log po (Chebyshev.psi_mono (by exact_mod_cast (show p ≤ q-1 by omega))))
    (fun S h => ⟨(good S h).1,robust (good S h).2 (fun p hp =>
      (facts p ((good S h).1 hp)).1) (small S h)⟩)
  have lift : (∑ S ∈ F, ∏ p ∈ S, intensity p) ≤ exp (d/2) *
      (C * ((2*log N)^(1-beta)/(log (2*log N))^((3:ℝ)/2))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left bb (exp_pos _).le)
    rw [mul_sum]
    exact sum_le_sum fun S h => weightBox (fun p hp => (facts p ((good S h).1 hp)).1) (small S h)
  have ll : 0 < log (log N) := log_pos (by linarith)
  have denom := rpow_le_rpow ll.le (log_le_log a (by linarith : log N ≤ 2*log N))
    (show (0:ℝ) ≤ 3/2 by norm_num)
  apply (remove A N B pr (support ha N)).trans
  apply (mul_le_mul_of_nonneg_left lift bf).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) a.le]
  apply le_trans (b:=factor B * (exp (d/2) * (C *
      (2^(1-beta)*(log N)^(1-beta)/(log (log N))^((3:ℝ)/2)))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) denom) hc.le) (exp_pos _).le) bf
  rw [scale]
  have q : 0 ≤ exp (d/2)*C*2^(1-beta)*((log N)^(1-beta)/(log (log N))^((3:ℝ)/2)) := by positivity
  simp only [div_eq_mul_inv] at q ⊢
  linarith only [q]

theorem fromBoxes {A : ℝ} (ha : 1 < A) (walk : Ballot) (pnt : PsiEstimate)
    (boxes : BoxBound) : Matching A := by
  obtain ⟨l,hl,low⟩ := lowerTransfer ha walk
  obtain ⟨u,hu,high⟩ := reduction ha pnt boxes
  exact ⟨l/4,(log 4+5)*u,by positivity,mul_pos (by linarith [log_pos (by norm_num : (1:ℝ)<4)]) hu,
    order ha l u low high⟩
end
end StefPrime
#print axioms StefPrime.reduction
#print axioms StefPrime.fromBoxes
