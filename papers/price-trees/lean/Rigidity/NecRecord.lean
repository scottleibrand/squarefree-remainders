import Rigidity.NecWitness
import Rigidity.NecMoment
import Rigidity.NecKraft
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


abbrev NecRecord (k r N : ℕ) :=
  (Fin (r+1) → BitColumn k) × (Fin (r+1) → Fin (N+1)) ×
    (Fin (r+1) → BitColumn k → Fin (2*N+1))

def necTable {N : ℕ} (R : NecRecord k r N) (i : Fin (r+1)) (x : BitColumn k) :=
  (R.2.2 i x).val

def necFits {N : ℕ} (b : ℝ) (A : Finset ℕ) (R : NecRecord k r N) : Prop :=
  NecRanked R.1 ∧ Antitone (necTimes R.2.1) ∧ b ≤ necTimes R.2.1 (Fin.last r) ∧
  ∃ w : NecSample R.1 (necTimes R.2.1) b N A,
    necHist (ambient (exp N)) w = necTable R

def necSmall (f : ℕ → ℝ) : Prop := ∀ u : ℝ, 0 < u →
  ∀ᶠ N : ℕ in atTop, f N ≤ u*N

theorem necSmall_const (a : ℝ) : necSmall (fun _ => a) := by
  intro u hu
  exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hu).eventually (eventually_ge_atTop a)

theorem necSmall_add {f g : ℕ → ℝ} (hf : necSmall f) (hg : necSmall g) :
    necSmall (fun N => f N + g N) := by
  intro u hu
  filter_upwards [hf (u/2) (by positivity),hg (u/2) (by positivity)] with N h h'
  linarith

theorem necSmall_mul {f : ℕ → ℝ} (c : ℝ) (hc : 0 < c) (hf : necSmall f) :
    necSmall (fun N => c * f N) := by
  intro u hu
  filter_upwards [hf (u/c) (by positivity)] with N h
  calc
    _ ≤ c * (u / c * N) := mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by rw [←mul_assoc,mul_div_cancel₀ _ hc.ne']

theorem necSmall_log (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    necSmall (fun N => log (a*N+d)) := by
  intro u hu
  let θ := (u/2)/a
  have hθ : 0 < θ := by unfold θ; positivity
  filter_upwards [necSmall_const (θ*d-1-log θ) (u/2) (by positivity)] with N h
  have he := log_le_sub_one_of_pos (show 0 < θ*(a*N+d) by positivity)
  rw [log_mul hθ.ne' (by positivity)] at he
  have e : θ*(a*N+d) = (u/2)*N + θ*d := by unfold θ; field_simp
  rw [e] at he
  linarith

theorem necFee_small (k : ℕ) (hc : 1 ≤ C) : necSmall (fun N => necFee k N C) := by
  have hc' : 0 < C := by linarith
  have he (N : ℕ) : necFee k N C = ((k:ℝ)+1) *
      (2+log (4*C*N+(2*((k:ℝ)+1)*C+1))) := by
    unfold necFee; congr 3; ring
  simp_rw [he]
  exact necSmall_mul _ (by positivity) (necSmall_add (necSmall_const _)
    (necSmall_log _ _ (by positivity) (by positivity)))

theorem necRecord_small (k r : ℕ) :
    necSmall (fun N => log ((2:ℝ)*(k+1)*(Fintype.card (NecRecord k r N):ℝ))) := by
  let B := Fintype.card (BitColumn k)
  have hb : 0 < B := Fintype.card_pos
  have h (N : ℕ) : log ((2:ℝ)*(k+1)*(Fintype.card (NecRecord k r N):ℝ)) =
      log ((2:ℝ)*(k+1)) +
      (log ((B:ℝ)^(r+1)) + (((r:ℝ)+1)*log (1*N+1) +
        ((r:ℝ)+1)*((B:ℝ)*log (2*N+1)))) := by
    have he : Fintype.card (NecRecord k r N) =
        B^(r+1) * ((N+1)^(r+1) * ((2*N+1)^B)^(r+1)) := by
      simp only [B,NecRecord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [he]; push_cast
    rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity : (B:ℝ)^(r+1) ≠ 0) (by positivity),
      log_mul (by positivity : ((N:ℝ)+1)^(r+1) ≠ 0) (by positivity)]
    simp only [log_pow,Nat.cast_add,Nat.cast_one,one_mul]
  simp_rw [h]
  exact necSmall_add (necSmall_const _) (necSmall_add (necSmall_const _)
    (necSmall_add (necSmall_mul _ (by positivity) (necSmall_log _ _ (by norm_num) (by norm_num)))
    (necSmall_mul _ (by positivity) (necSmall_mul _ (by positivity)
      (necSmall_log _ _ (by norm_num) (by norm_num))))))

theorem nec_record_exists (hk : 2 ≤ k) {N : ℕ} (hN : 0 < (N:ℝ))
    {b c : ℝ} (hbc : b < c) (hc : 2 ≤ N*c)
    (hA : A ⊆ ambient (exp N)) (he : indexedEvent k c (exp N) A)
    (hs : (A.card:ℝ) ≤ 2*N) :
    ∃ d : Fin (k+1), ∃ R : NecRecord k d.val N, necFits b A R := by
  obtain ⟨r,hr,v,h,hv,ht,hl,⟨w⟩⟩ := nec_sample_exists hk hN hbc hc hA he
  let z := necHist (ambient (exp N)) w
  have hz (i : Fin (r+1)) (x : BitColumn k) : z i x < 2*N+1 := by
    have hm : z i x ≤ ∑ x, z i x := single_le_sum (f:=z i) (by intros; omega) (mem_univ x)
    have hn : A.card ≤ 2*N := by exact_mod_cast hs
    exact Nat.lt_succ_of_le (hm.trans ((nec_hist_bound _ _ _).trans
      ((card_le_card (filter_subset _ _)).trans hn)))
  exact ⟨⟨r,Nat.lt_succ_of_le hr⟩,(v,h,fun i x => ⟨z i x,hz i x⟩),hv,ht,hl,w,rfl⟩

private theorem nec_many {N : ℕ} (hN : 256 ≤ (N:ℝ)) {u : ℝ}
    (E : Finset ℕ → Prop) (he : 3/4 ≤ logProb (exp N) E)
    (J : Fin (k+1) → Type) [∀ d, Fintype (J d)] [∀ d, Nonempty (J d)]
    (F : ∀ d, Finset ℕ → J d → Prop)
    (h : ∀ A ⊆ ambient (exp N), E A → (A.card:ℝ) ≤ 2*N → ∃ d, ∃ R : J d, F d A R)
    (hsmall : ∀ d, log (2*((k:ℝ)+1)*(Fintype.card (J d):ℝ)) ≤ u^2*N) :
    ∃ (d : Fin (k+1)) (R : J d) (Ω : Finset (Finset ℕ)),
      Ω ⊆ (ambient (exp N)).powerset ∧
      (∀ A ∈ Ω, (A.card:ℝ) ≤ 2*N ∧ F d A R) ∧
      exp (-(u^2*N)) ≤ ∑ A ∈ Ω, atomWeight (ambient (exp N)) A := by
  let S := ambient (exp N)
  let G := S.powerset.filter (fun A => E A ∧ (A.card:ℝ) ≤ 2*N)
  let P (A : Finset ℕ) (d : Fin (k+1)) := ∃ R : J d, F d A R
  have hG : ∀ A ∈ G, ∃ d, P A d := by
    intro A ha
    obtain ⟨hs,he0,h'⟩ := mem_filter.mp ha
    exact h _ (mem_powerset.mp hs) he0 h'
  obtain ⟨d,hd⟩ := nec_pigeon G (atomWeight S) (fun _ _ => atomWeight_nonneg _ _) P hG
  let Z := G.filter fun A => P A d
  obtain ⟨R,hR⟩ := nec_pigeon Z (atomWeight S) (fun _ _ => atomWeight_nonneg _ _)
    (fun A (R : J d) => F d A R) (fun _ h => (mem_filter.mp h).2)
  let Ω := Z.filter (fun A => F d A R)
  refine ⟨d,R,Ω,?_,?_,?_⟩
  · exact (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  · intro A ha
    obtain ⟨hz,hf⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp (mem_filter.mp hz).1).2.2,hf⟩
  have h' := (nec_small_success hN _ he).trans (hd.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h'
  let X := 2*((k:ℝ)+1)*(Fintype.card (J d):ℝ)
  have hx : 0 < X := by unfold X; positivity
  rw [exp_neg]
  rw [← one_div]
  apply le_trans (one_div_le_one_div_of_le hx ((log_le_iff_le_exp hx).mp (hsmall d)))
  rw [div_le_iff₀ hx]
  change 1 ≤ (∑ A ∈ Ω, atomWeight S A) * X
  change 1 / 2 ≤ ((k:ℝ)+1)*((Fintype.card (J d):ℝ) * ∑ A ∈ Ω, atomWeight S A) at h'
  unfold X
  have heq : ∀ x y z : ℝ, 1/2 ≤ x*(y*z) → 1 ≤ z*(2*x*y) := by intros; linarith
  exact heq _ _ _ h'

theorem nec_mass_record {N : ℕ} (hk : 2 ≤ k) (hN : 256 ≤ (N:ℝ))
    {b c u : ℝ} (hbc : b < c) (hc : 2 ≤ N*c)
    (he : 3/4 ≤ logProb (exp N) (indexedEvent k c (exp N)))
    (hsmall : ∀ d : Fin (k+1),
      log (2*((k:ℝ)+1)*(Fintype.card (NecRecord k d.val N):ℝ)) ≤ u^2*N) :
    ∃ (r : ℕ) (_ : r ≤ k) (R : NecRecord k r N) (Ω : Finset (Finset ℕ)),
      Ω ⊆ (ambient (exp N)).powerset ∧
      (∀ A ∈ Ω, (A.card:ℝ) ≤ 2*N ∧ necFits b A R) ∧
      exp (-(u^2*N)) ≤ ∑ A ∈ Ω, atomWeight (ambient (exp N)) A := by
  obtain ⟨d,R,Ω,hs,hf,hm⟩ := nec_many hN _ he (fun d : Fin (k+1) => NecRecord k d.val N)
    (fun _ A R => necFits b A R)
    (fun _ ha h h' => nec_record_exists hk (by linarith) hbc hc ha h h') hsmall
  exact ⟨d.val,Nat.le_of_lt_succ d.isLt,R,Ω,hs,hf,hm⟩

end
end Rigidity
