import StefCyclic
namespace StefPrime
open Real Finset StefGrid StefWalk StefOrder
open scoped Classical
noncomputable section

def soft (c : ℕ → ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, m => StefGrid.path 0 x m
  | n+1, x, m => soft (suffix c 1) n (loc 1 x (c 0)) (top x m)

lemma softPos (c : ℕ → ℕ) (n : ℕ) (x m : ℝ) : 0 < soft c n x m := by
  induction n generalizing c x m with
  | zero => rw [soft];exact (path_bds _ _ _).1
  | succ n ih => rw [soft];exact ih _ _ _

lemma soft_le (n : ℕ) (F : Paths) (d : distinct F n) (x m : ℝ) :
    ∑ c ∈ F, weight c n * soft c n x m ≤ StefGrid.path n x m := by
  induction n generalizing F x m with
  | zero =>
    have e : F.card ≤ 1 := card_le_one.mpr fun c hc f hf => d c hc f hf (by simp)
    simp only [weight,range_zero,prod_empty,one_mul,soft,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (path_bds _ _ _).1.le (by exact_mod_cast e)
  | succ n ih =>
    let S := F.image (fun c => c 0)
    have mem (c) (h : c ∈ F) : c 0 ∈ S := mem_image_of_mem _ h
    rw [StefGrid.path,← sum_fiberwise_of_maps_to (g:=fun c => c 0) mem]
    have sm := (weighted bpos.le (fun k => path_bds n (loc 1 x k) (top x m))).1
    refine le_trans ?_ (sm.sum_le_tsum S (fun k _ =>
      mul_nonneg (mn bpos.le k) (path_bds _ _ _).1.le))
    apply sum_le_sum
    intro k _
    let G := F.filter (fun c => c 0 = k)
    let f := fun c => suffix c 1
    have uniq (c) (hc : c ∈ G) (a) (ha : a ∈ G) (e : ∀ i < n, f c i = f a i) : c=a := by
      apply d c (mem_filter.mp hc).1 a (mem_filter.mp ha).1
      intro i hi
      cases i with
      | zero => exact (mem_filter.mp hc).2.trans (mem_filter.mp ha).2.symm
      | succ i => simpa [f,suffix,add_comm] using e i (by omega)
    have inj : Set.InjOn f G := fun c hc a ha e => uniq c hc a ha (fun i _ => congrFun e i)
    have dis : distinct (G.image f) n := by
      intro c hc a ha
      obtain ⟨c,hc1,rfl⟩ := mem_image.mp hc
      obtain ⟨a,ha1,rfl⟩ := mem_image.mp ha
      exact fun e => congrArg f (uniq c hc1 a ha1 e)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih _ dis _ _) (mn bpos.le k))
    rw [sum_image inj,mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro c hc
    rw [single_weight,soft,(mem_filter.mp hc).2,mul_assoc]

lemma soft_lower (c : ℕ → ℕ) (n : ℕ) (x m H : ℝ) (hh : 0 ≤ H) (hm : m ≤ H)
    (cap : ∀ i ≤ n, x + pos c i ≤ H) :
    exp (-(1/1000)*H - (1/1000)*|x + pos c n|) ≤ soft c n x m := by
  induction n generalizing x m c with
  | zero =>
    have h := cap 0 le_rfl
    simp [pos,count] at h
    have e : top x m ≤ H := max_le hh (max_le h hm)
    rw [soft,StefGrid.path,exp_le_exp]
    simp only [pos,count,range_zero,sum_empty,Nat.cast_zero,mul_zero,sub_zero,add_zero]
    linarith
  | succ n ih =>
    have e (i : ℕ) : x + pos c (i+1) = loc 1 x (c 0) + pos (suffix c 1) i := by
      unfold loc pos
      rw [single_count];push_cast;ring
    have h := cap 0 (by omega)
    simp [pos,count] at h
    rw [soft,e]
    apply ih _ _ _ (max_le hh (max_le h hm))
    intro i hi
    rw [← e]
    exact cap _ (by omega)

def valAt (n : ℕ) (c : ℕ → ℕ) := weight c n * soft c n 0 0

lemma val_nn (n : ℕ) (c : ℕ → ℕ) : 0 ≤ valAt n c :=
  mul_nonneg (wnn _ _) (softPos _ _ _ _).le

lemma join_pos (c : ℕ → ℕ) (j r : ℕ) :
    pos c (j+r) = pos c j + pos (suffix c j) r := by
  unfold pos;rw [cut_count]; push_cast;ring

lemma soft_split {n j r : ℕ} (e : j+r=n) (c : ℕ → ℕ) (h : below n c)
    (z : -log 3 ≤ pos c n) :
    weight c n * exp (pos c j) ≤ exp 1 *
      (valAt j (trunc c j) * valAt r (suffix c j)) := by
  have u : pos c j ≤ 0 := h _ (by omega)
  have v := h n le_rfl
  have a := soft_lower (trunc c j) j 0 0 0 le_rfl le_rfl (by
    intro i hi;rw [zero_add,pos,(cut_eq c hi).1];exact h i (by omega))
  rw [zero_add,show pos (trunc c j) j = pos c j by rw [pos,pos,(cut_eq c le_rfl).1],
    abs_of_nonpos u] at a
  have b := soft_lower (suffix c j) r 0 0 (-pos c j) (neg_nonneg.mpr u) (neg_nonneg.mpr u)
    (by intro i hi;have l := h (j+i) (by omega);rw [join_pos] at l;linarith)
  have t := join_pos c j r
  rw [e] at t
  have l : |0+pos (suffix c j) r| ≤ 2-pos c j := by
    rw [abs_le];constructor <;> linarith [log_three_lt_d9]
  have w : exp (pos c j) ≤ exp 1 * (soft (trunc c j) j 0 0 * soft (suffix c j) r 0 0) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul a b (exp_pos _).le (softPos _ _ _ _).le) (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp];linarith
  apply (mul_le_mul_of_nonneg_left w (wnn c n)).trans
  unfold valAt
  rw [(cut_eq c le_rfl).2,← e,cut_weight]
  exact le_of_eq (by ring)

lemma split_bound {n j r : ℕ} (e : j+r=n) (hn : 6 ≤ n) :
    ∑ c ∈ pool n (endpt n), weight c n * exp (pos c j) ≤
      exp 1 * (StefGrid.path j 0 0 * StefGrid.path r 0 0) := by
  let F := pool n (endpt n)
  let a := fun c => trunc c j
  let b := fun c => suffix c j
  let f := fun c => (a c,b c)
  have d : distinct F n := fun c hc x hx => distinct_slice _ _ c
    (mem_filter.mp hc).1 x (mem_filter.mp hx).1
  have inj : Set.InjOn f F := by
    intro c hc x hx eq
    apply d c hc x hx
    intro i hi
    by_cases h : i < j
    · simpa [a,f,trunc,h] using congrFun (congrArg Prod.fst eq) i
    · simpa [b,f,suffix,Nat.add_sub_of_le (not_lt.mp h)] using
        congrFun (congrArg Prod.snd eq) (i-j)
  have da : distinct (F.image a) j := by
    intro c hc x hx u
    obtain ⟨y,_,rfl⟩ := mem_image.mp hc
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    funext i;by_cases l : i < j
    · exact u i l
    · simp [a,trunc,l]
  have db : distinct (F.image b) r := by
    intro c hc x hx u
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    funext i;by_cases l : i < r
    · exact u i l
    · exact ((mem_slice.mp (mem_filter.mp hy).1).2 (j+i) (by omega)).trans
        ((mem_slice.mp (mem_filter.mp hz).1).2 _ (by omega)).symm
  have sb : F.image f ⊆ F.image a ×ˢ F.image b := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hc,mem_image_of_mem _ hc⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul
    (soft_le _ _ da 0 0) (soft_le _ _ db 0 0)
    (sum_nonneg fun c _ => val_nn _ c) (path_bds _ _ _).1.le) (exp_pos _).le)
  rw [sum_mul_sum]
  have aux := sum_le_sum_of_subset_of_nonneg (f:=fun p => valAt j p.1 * valAt r p.2)
    sb (fun p _ _ => mul_nonneg (val_nn _ _) (val_nn _ _))
  rw [sum_image inj,sum_product] at aux
  apply le_trans _ (mul_le_mul_of_nonneg_left aux (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  apply soft_split e c (mem_filter.mp hc).2
  rw [pos,(mem_slice.mp (mem_filter.mp hc).1).1,mul_comm]
  exact (endpt_bounds hn).2.2.1
#print axioms split_bound
end
end StefPrime
