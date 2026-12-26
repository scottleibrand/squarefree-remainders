import TowellStatement
import FarDraw

/-! Two probes detect even inputs. Every retained residue decodes to all
the shifts in its class. No disjointness condition on the classes is used. -/
namespace TowellComparison
open TowellStatement Finset PairBound.Law PairBound.Correlation Filter
open scoped Classical
noncomputable section

variable {P H U : Finset ℕ} {b N p q h t n X : ℕ} {F : Score} {S : Record}

def probes (H : Finset ℕ) := insert 0 (insert 2 H)

def decode (U H : Finset ℕ) (S : Record) : Labels :=
  (U ×ˢ H).filter fun x => (x.1, x.2%(x.1^2)) ∈ S

def test (U H : Finset ℕ) (F : Score) : Test := fun S =>
  if (2,0) ∉ S ∧ (2,2) ∉ S then F (decode U H S) else 0

lemma test_bound (U H : Finset ℕ) (ok : ∀ s, |F s| ≤ 1) : Bounded (test U H F) 1 := by
  intro S
  unfold test
  split
  · exact ok _
  norm_num

lemma included (hh : h ∈ H) : h ∈ probes H :=
  mem_insert_of_mem (mem_insert_of_mem hh)

lemma decode_actual (U H : Finset ℕ) (n : ℕ) :
    decode U H (emit 2 (mask 1 (probes H)) (insert 2 U) n) = observed U H n := by
  ext ⟨p,h⟩
  simp only [decode,observed,mem_filter,mem_product]
  apply and_congr_right
  intro m
  rw [Runs.member (included m.2),and_iff_right (mem_insert_of_mem m.1)]

lemma actual (U H : Finset ℕ) (F : Score) (n : ℕ) :
    test U H F (emit 2 (mask 1 (probes H)) (insert 2 U) n) =
    if Odd n then F (observed U H n) else 0 := by
  have zero : (2,0) ∈ emit 2 (mask 1 (probes H)) (insert 2 U) n ↔ n%4 = 0 :=
    (Runs.member (p:=2) (n:=n) (P:=insert 2 U)
      (show 0 ∈ probes H by simp [probes])).trans
      (by rw [and_iff_right (mem_insert_self ..)];exact eq_comm)
  have two : (2,2) ∈ emit 2 (mask 1 (probes H)) (insert 2 U) n ↔ n%4 = 2 :=
    (Runs.member (p:=2) (n:=n) (P:=insert 2 U)
      (show 2 ∈ probes H by simp [probes])).trans
      (by rw [and_iff_right (mem_insert_self ..)];exact eq_comm)
  rw [test,decode_actual]
  apply if_congr _ rfl rfl
  rw [zero,two,Nat.odd_iff]
  omega

lemma decode_draw (mem : p ∈ U) (lt : t < p^2) (H : Finset ℕ) (S : Record) :
    decode U H (Far.draw (mask 1 (probes H)) p t S) = decode U H S ∪ row H p t := by
  ext ⟨q,h⟩
  simp only [decode,row,observed,mem_union,mem_filter,mem_product,mem_singleton]
  by_cases hh : h ∈ H
  · rw [Far.mark (included hh) lt]
    by_cases e : q = p
    · simp [e,mem,hh]
    simp [e,hh]
  simp [hh]

lemma draw_step (mem : p ∈ U) (gt : 2 < p) (lt : t < p^2) (H : Finset ℕ) (F : Score) :
    (fun S => test U H F (Far.draw (mask 1 (probes H)) p t S)) =
      test U H (fun s => F (s ∪ row H p t)) := by
  funext S
  have fixed (j : ℕ) : (2,j) ∈ Far.draw (mask 1 (probes H)) p t S ↔ (2,j) ∈ S := by
    unfold Far.draw
    split <;> simp [gt.ne]
  simp only [test,fixed,decode_draw mem lt]

end
end TowellComparison
