import Model
import CertLucas

namespace CloseRecords
open ShiftCertificates ShiftGap Finset
open scoped Classical
noncomputable section
-- The infimum over natural numbers is a minimum whenever a witness exists.
def A (k : ℕ) := sInf {n : ℕ | waiting k n}
theorem least {k n : ℕ} (h : waiting k n) : A k ≤ n :=
  Nat.sInf_le (s:={m : ℕ | waiting k m}) h

theorem attained {k n : ℕ} (h : waiting k n) : waiting k (A k) :=
  Nat.sInf_mem (s:={m : ℕ | waiting k m}) ⟨n,h⟩

def cert (n k : ℕ) (xs : List ℕ) :=
  Odd n ∧ 2^k < n ∧ ∀ i : Fin k, Allowed xs[i.val]! ∧ Hit xs[i.val]! n (i.val+1)

lemma sound {n k : ℕ} {xs : List ℕ} (h : cert n k xs) : waiting k n := by
  obtain ⟨odd,large,proof⟩ := h
  refine ⟨lt_of_le_of_lt (Nat.one_le_two_pow) large,odd,?_⟩
  intro i hi
  obtain ⟨l,u⟩ := mem_Icc.mp hi
  obtain ⟨hp,v⟩ := proof ⟨i-1,by omega⟩
  change Hit _ n (i-1+1) at v
  rw [Nat.sub_add_cancel l] at v
  exact blocked hp v

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem p5 : Nat.Prime 5 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p6529 : Nat.Prime 6529 := by norm_num
theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p937 : Nat.Prime 937 := by norm_num
theorem p36706039 : Nat.Prime 36706039 :=
  lucas 3 [2, 3, 937, 6529] (by decide +kernel) (by decide +kernel)
    ⟨p2, p3, p937, p6529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p367060391 : Nat.Prime 367060391 :=
  lucas 11 [2, 5, 36706039] (by decide +kernel) (by decide +kernel)
    ⟨p2, p5, p36706039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p59 : Nat.Prime 59 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p15313 : Nat.Prime 15313 :=
  lucas 5 [2, 2, 2, 2, 3, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p2, p2, p3, p11, p29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p61253 : Nat.Prime 61253 :=
  lucas 2 [2, 2, 15313] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p15313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p318638107 : Nat.Prime 318638107 :=
  lucas 3 [2, 3, 3, 17, 17, 61253] (by decide +kernel) (by decide +kernel)
    ⟨p2, p3, p3, p17, p17, p61253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p1691968348171 : Nat.Prime 1691968348171 :=
  lucas 3 [2, 3, 3, 5, 59, 318638107] (by decide +kernel) (by decide +kernel)
    ⟨p2, p3, p3, p5, p59, p318638107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem at223017588458225161538135083 : works 19 223017588458225161538135083 :=
  ⟨by decide,success [5, 11, 6529, 367060391, 1691968348171] ⟨p5, p11, p6529, p367060391, p1691968348171, trivial⟩ (by decide +kernel)⟩
theorem p31 : Nat.Prime 31 := by norm_num
theorem p353 : Nat.Prime 353 := by norm_num
theorem p67 : Nat.Prime 67 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p137 : Nat.Prime 137 := by norm_num
theorem p37813 : Nat.Prime 37813 :=
  lucas 2 [2, 2, 3, 23, 137] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p3, p23, p137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p19 : Nat.Prime 19 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p73 : Nat.Prime 73 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p221261 : Nat.Prime 221261 :=
  lucas 2 [2, 2, 5, 13, 23, 37] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p5, p13, p23, p37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p68853617610521 : Nat.Prime 68853617610521 :=
  lucas 3 [2, 2, 2, 5, 19, 71, 73, 79, 221261] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p2, p5, p19, p71, p73, p79, p221261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p137707235221043 : Nat.Prime 137707235221043 :=
  lucas 2 [2, 68853617610521] (by decide +kernel) (by decide +kernel)
    ⟨p2, p68853617610521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem p8373054886144584726073 : Nat.Prime 8373054886144584726073 :=
  lucas 5 [2, 2, 2, 3, 67, 37813, 137707235221043] (by decide +kernel) (by decide +kernel)
    ⟨p2, p2, p2, p3, p67, p37813, p137707235221043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem at458131698095400953288132771 : works 20 458131698095400953288132771 :=
  ⟨by decide,success [5, 31, 353, 8373054886144584726073] ⟨p5, p31, p353, p8373054886144584726073, trivial⟩ (by decide +kernel)⟩


theorem run18 : waiting 18 223017588458225161538135083 := by
  apply sound (xs:=[13, 17, 5, 3, 47, 31, 137, 109, 11, 3, 29, 23, 19, 61, 37, 3, 7, 107])
  unfold cert Allowed Hit
  decide +kernel

theorem result18 : A 18 ≤ 223017588458225161538135083 ∧ 223017588458225161538135083 < 515708506729544668942859993 ∧
    waiting 18 223017588458225161538135083 ∧ works 19 223017588458225161538135083 :=
  ⟨least run18,by decide,run18,at223017588458225161538135083⟩

#print axioms result18

theorem run19 : waiting 19 458131698095400953288132771 := by
  apply sound (xs:=[3, 37, 359, 7, 31, 29, 3, 17, 11, 23, 43, 5, 3, 13, 89, 53, 19, 103, 3])
  unfold cert Allowed Hit
  decide +kernel

theorem result19 : A 19 ≤ 458131698095400953288132771 ∧ 458131698095400953288132771 < 515708506729544668942859993 ∧
    waiting 19 458131698095400953288132771 ∧ works 20 458131698095400953288132771 :=
  ⟨least run19,by decide,run19,at458131698095400953288132771⟩

#print axioms result19
end
end CloseRecords
