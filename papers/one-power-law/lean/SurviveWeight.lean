import SurviveCount
import Mathlib.Analysis.PSeries

/-! Payment for the flexible classes, including loss of one ordinary label. -/
namespace ResidueFloor
open Finset
noncomputable section

def tax (p : ℕ) : ℝ := 2*((p-1:ℕ):ℝ)/p
def mass (S O : Finset ℕ) : ℝ := (∏ p ∈ O, tax p) / 2^S.card

variable {p j k : ℕ} {F T S O : Finset ℕ}

lemma pay (hp : j ≤ p-1) (hj : 1 ≤ j) (hk : j ≤ k) :
    2*(p-1) ≤ (p-j)*2^k := by
  have alg : p-1 ≤ (p-j)*j := by
    have pos := Nat.zero_le ((p-j-1)*(j-1))
    have prod : (p-j-1)*(j-1) + (p-1) = (p-j)*j := by
      rw [show (p-j)*j = (p-j-1+1)*(j-1+1) from congrArg₂ Nat.mul (by omega) (by omega)]
      rw [mul_add,add_mul,mul_one,one_mul]
      omega
    omega
  have pw : 2*j ≤ 2^k := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 2>0) hk)
    have r := Nat.lt_two_pow_self (n:=j-1)
    rw [show 2^j = 2^(j-1)*2 by rw [← pow_succ,show j-1+1 = j by omega]]
    omega
  exact (Nat.mul_le_mul_left 2 alg).trans
    ((show 2*((p-j)*j) = (p-j)*(2*j) by ring).le.trans (Nat.mul_le_mul_left _ pw))

lemma tax_one (pr : p.Prime) : 1 ≤ tax p := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  rw [tax,le_div_iff₀ pos,one_mul]
  exact_mod_cast (show p ≤ 2*(p-1) by have := pr.two_le;omega)

lemma tax_nonneg (q : ℕ) : 0 ≤ tax q := by unfold tax; positivity

lemma cut_price (pr : p.Prime) (d : debit p F ≤ T.card)
    (one : ∀ q ∈ O ∩ F, q = p) :
    (p:ℝ) * (∏ q ∈ O ∩ F, tax q) ≤ ((p-debit p F:ℕ):ℝ) * 2^T.card := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  rcases F.eq_empty_or_nonempty with rfl|nf
  · simp only [inter_empty,prod_empty,mul_one,debit,card_empty,zero_min,Nat.sub_zero]
    exact le_mul_of_one_le_right pos.le (one_le_pow₀ (by norm_num))
  have prod : (∏ q ∈ O ∩ F, tax q) ≤ tax p := by
    rcases (O ∩ F).eq_empty_or_nonempty with e|ne
    · rw [e,prod_empty];exact tax_one pr
    obtain ⟨q,hq⟩ := ne
    have eq : O ∩ F = {p} := by
      apply Subset.antisymm (fun i hi => mem_singleton.mpr (one i hi))
      exact singleton_subset_iff.mpr (one q hq ▸ hq)
    rw [eq,prod_singleton]
  apply le_trans (mul_le_mul_of_nonneg_left prod pos.le)
  rw [tax,mul_div_cancel₀ _ pos.ne']
  exact_mod_cast pay (min_le_right _ _) (show 1 ≤ debit p F from
    le_min (card_pos.mpr nf) (by have := pr.two_le; omega)) d

lemma step (pr : p.Prime) (sub : T ⊆ S) (d : debit p F ≤ T.card)
    (one : ∀ q ∈ O ∩ F, q = p) :
    (p:ℝ)*mass S O ≤ ((p-debit p F:ℕ):ℝ)*mass (S\T) (O\F) := by
  have a : O \ (O ∩ F) = O \ F := by ext; simp
  have b := prod_sdiff (f:=tax) (inter_subset_left (s₁:=O) (s₂:=F))
  rw [a] at b
  rw [mass,mass,← b,← card_sdiff_add_card_eq_card sub,pow_add]
  have nn := prod_nonneg (s:=O\F) (fun i _ => tax_nonneg i)
  have bound := mul_le_mul_of_nonneg_left (cut_price pr d one) nn
  field_simp
  linarith only [bound]

lemma mass_eq (sub : O ⊆ S) :
    mass S O = (∏ q ∈ O, ((q-1:ℕ):ℝ)/q) / 2^(S\O).card := by
  have e : tax = fun q : ℕ => 2*(((q-1:ℕ):ℝ)/q) := by funext;rw [tax,mul_div_assoc]
  rw [mass,e,prod_mul_distrib,prod_const,← card_sdiff_add_card_eq_card sub,pow_add]
  field_simp

end
end ResidueFloor
