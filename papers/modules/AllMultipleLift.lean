import AllMultipleQuestion

/-! Lift odd inputs to 2n and 2n+2, giving disjoint cases modulo 4. -/
namespace AllMultipleQuestion
open MultipleQuestion Finset
noncomputable section
variable {w : List ℕ} {n k x : ℕ}

lemma sum_dvd {d : ℕ} (h : ∀ e ∈ w, d ≤ e) : 2^d ∣ value w := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    rw [show value (a::w) = 2^a + value w by simp [value]]
    exact dvd_add (pow_dvd_pow 2 (h a (by simp))) (ih fun e he => h e (by simp [he]))

theorem forced (q : 4 ∣ n) (h : valid k n w) : 1 ∈ w := by
  by_contra bad
  have div : 4 ∣ value w := sum_dvd (d:=2) fun e he => by
    have := h.2.2.1 e he
    have ne : e ≠ 1 := by rintro rfl; exact bad he
    omega
  exact Nat.squarefree_iff_prime_squarefree.mp h.2.2.2.2 2 Nat.prime_two (by omega)

def raiseAll (w : List ℕ) := w.map Nat.succ
def attach (w : List ℕ) := raiseAll w ++ [1]

lemma raise_inj : Function.Injective raiseAll := Nat.succ_injective.list_map
lemma attach_inj : Function.Injective attach :=
  fun _ _ eq => raise_inj (List.append_cancel_right eq)

lemma doubled (w : List ℕ) : value (raiseAll w) = 2*value w := by
  induction w with
  | nil => simp [value,raiseAll]
  | cons i w ih =>
    change 2^(i+1) + value (raiseAll w) = 2*(2^i+value w)
    rw [ih,pow_succ]
    ring

lemma above (h : valid k n w) : ∀ i ∈ raiseAll w, 1 < i := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  exact Nat.succ_lt_succ (h.2.2.1 e he)

lemma scaled (odd : Odd n) (h : valid k n w) : valid k (2*n) (raiseAll w) := by
  refine ⟨by simp [raiseAll,h.1],List.pairwise_map.mpr ?_,fun i hi =>
    Nat.lt_trans (by decide) (above h i hi),?_,?_⟩
  · exact h.2.1.imp fun lt => Nat.succ_lt_succ lt
  · rw [doubled]
    exact Nat.mul_lt_mul_of_pos_left h.2.2.2.1 (by decide)
  rw [doubled,← Nat.mul_sub]
  have dv : 2 ∣ value w := sum_dvd (d:=1) h.2.2.1
  exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr
    (Nat.Odd.sub_even h.2.2.2.1.le odd (even_iff_two_dvd.mpr dv)),
    Nat.prime_two.squarefree,h.2.2.2.2⟩

lemma attached (odd : Odd n) (h : valid k n w) : valid (k+1) (2*n+2) (attach w) := by
  obtain ⟨le,pa,pos,lt,sq⟩ := scaled odd h
  have eq : value (attach w) = value (raiseAll w)+2 := by simp [value,attach]
  refine ⟨by simp [attach,le],List.pairwise_append.mpr ⟨pa,by simp,?_⟩,?_,by omega,?_⟩
  · intro i hi j hj
    have := List.mem_singleton.mp hj
    exact this.symm ▸ above h i hi
  · intro i hi
    rcases List.mem_append.mp hi with a|a
    · exact pos i a
    rw [List.mem_singleton.mp a]
    decide
  rwa [eq,Nat.add_sub_add_right]

lemma depth (lo : 2 ≤ n) (hi : x ≤ 2*n+2) :
    (Nat.log 2 x:ℝ) ≤ 3*(Nat.log 2 n:ℝ) := by
  have b := Nat.log_mono_right (b:=2) (show x ≤ n*2*2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at b
  have a : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) lo
  exact_mod_cast (show Nat.log 2 x ≤ 3*Nat.log 2 n by omega)

lemma transport {j : ℕ} {b c : ℝ} {f : List ℕ → List ℕ}
    (lo : 2 ≤ n) (hi : x ≤ 2*n+2) (pos : 0 < c) (cap : c*3^k ≤ b)
    (inj : Function.Injective f) (good : ∀ {w}, valid k n w → valid j x (f w))
    (richn : rich k k b n) : rich j k c x := by
  obtain ⟨W,num,ok⟩ := richn
  refine ⟨W.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    calc
      _ ≤ c*(3*(Nat.log 2 n:ℝ))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (depth lo hi) k) pos.le
      _ = c*3^k*(Nat.log 2 n:ℝ)^k := by rw [mul_pow,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right cap (by positivity)).trans num
  intro w hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  exact good (ok a ha)

end
end AllMultipleQuestion
