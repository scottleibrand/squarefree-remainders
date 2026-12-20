import FibreWindow

/-! Round the variable endpoint up to a member of the common finite list. The variation costs a factor of two at this step. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma at_scale (big : 30 ≤ L) (near : size L (1/5) ≤ 2*q)
    (kl : k ≤ L) (lower : (q:ℝ)^(211/50:ℝ) ≤ (2:ℝ)^k) : k ∈ scales L := by
  have t := tenth_pos L
  have m : tenth L ≤ q := by
    have z : 36*(tenth L:ℝ)^2 ≤ 2*(q:ℝ) := (within big).trans near
    have g : 36*(tenth L)^2 ≤ 2*q := by exact_mod_cast z
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (tenth L)]
  have p : 1 ≤ (q:ℝ) := by exact_mod_cast t.trans_le m
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩
  · apply (Nat.pow_le_pow_left m 3).trans
    have h := (rpow_le_rpow_of_exponent_le p (by norm_num : (↑(3:ℕ):ℝ) ≤ 211/50)).trans lower
    rw [rpow_natCast] at h
    exact_mod_cast h
  have e : size L (211/250) = size L (1/5)^(211/50:ℝ) := by
    unfold size
    rw [← Real.rpow_mul (by positivity),show (1:ℝ)/5*(211/50)=211/250 by norm_num]
  rw [e]
  apply (rpow_le_rpow (size_pos ..).le near (by norm_num : (0:ℝ) ≤ 211/50)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (211:ℝ)/50 ≤ ↑(5:ℕ) by norm_num)
  norm_num at h
  exact mul_le_mul h lower (by positivity) (by norm_num)

lemma drawn_mono (S : ℕ → Prop) (le : n ≤ X) (q a : ℕ) :
    drawn S n q a ⊆ drawn S X q a := by
  intro t ht
  obtain ⟨r,u⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp r).1,(mem_Ioc.mp r).2.trans le⟩,u⟩

lemma prime_weight {x : ℝ} (cp : 0 < C) (dp : 0 < δ) (xp : 1 ≤ x)
    (xl : x ≤ (2:ℝ)^k) (top : x ≤ (2:ℝ)^L) (short : (2:ℝ)^k ≤ 2*x)
    (cost : 2*C*log ((2:ℝ)^L) ≤ size L δ)
    (h : x^(1-δ) ≤ C * q.totient * log x * (drawn Nat.Prime ⌊x⌋₊ q a).card) :
    (2:ℝ)^k ≤ size L (2*δ)*q*(drawn Nat.Prime (2^k) q a).card := by
  have xx : 0 < x := by linarith
  have le : ⌊x⌋₊ ≤ 2^k := by exact_mod_cast (Nat.floor_le xx.le).trans xl
  have sub := drawn_mono Nat.Prime le q a
  have ll := Real.log_nonneg xp
  have tl := log_le_log xx top
  have gl := ll.trans tl
  have t := Nat.totient_le q
  have l := card_le_card sub
  have sz := size_pos L δ
  have xp' : x^δ ≤ size L δ := rpow_le_rpow xx.le top dp.le
  calc
    _ ≤ 2*x := short
    _ = 2*x^(1-δ)*x^δ := by rw [mul_assoc,← rpow_add xx,sub_add_cancel,rpow_one]
    _ ≤ 2*(C*q.totient*log x*(drawn Nat.Prime ⌊x⌋₊ q a).card)*x^δ := by gcongr
    _ ≤ 2*(C*q*log ((2:ℝ)^L)*(drawn Nat.Prime (2^k) q a).card)*size L δ := by gcongr
    _ = 2*C*log ((2:ℝ)^L)*size L δ*q*(drawn Nat.Prime (2^k) q a).card := by ring
    _ ≤ size L δ*size L δ*q*(drawn Nat.Prime (2^k) q a).card := by gcongr
    _ = _ := by rw [two_mul,add]

theorem scaled (h : windowInput) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ q a : ℕ, q^5 ≤ 2^L → size L (1/5) ≤ 2*q →
      0 < a → a < q → a.Coprime q →
      ∃ k ∈ scales L, (2:ℝ)^k ≤ size L ε*q*(drawn Nat.Prime (2^k) q a).card := by
  have dp : 0 < ε/2 := by positivity
  obtain ⟨B,b,C,cp,main⟩ := h _ dp
  filter_upwards [large (show (0:ℝ) < 1/5 by norm_num) (2*B),
    eventually_ge_atTop 30,log_cost dp (show 0 < 2*C by positivity)] with L bigger big cost
  intro q a lim near pos lt co
  have lo : B ≤ q := by exact_mod_cast (show (B:ℝ) ≤ q by linarith)
  obtain ⟨x,xl,xu,ok⟩ := main q a lo pos lt co
  have xp : 1 ≤ x := (one_le_rpow (show 1 ≤ (q:ℝ) by exact_mod_cast
    (show 1 ≤ q by omega)) (by norm_num : (0:ℝ) ≤ 211/50)).trans xl
  have top : x ≤ (2:ℝ)^L := xu.trans (by exact_mod_cast lim)
  obtain ⟨k,kl,kx,short⟩ := dyadic xp top
  refine ⟨k,at_scale big near kl (xl.trans kx),?_⟩
  have w := prime_weight cp dp xp kx top short cost ok
  rwa [show 2*(ε/2)=ε by ring] at w

end
end ShiftGap.Price.Fibre
