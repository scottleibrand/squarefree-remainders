import Rigidity.SliceProof
namespace Rigidity
noncomputable section

variable {k : ℕ}

def rowMap (L : SplitRows k) : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun x i := if h : i < k-1 then x (L.right ⟨i,h⟩) - x (L.left ⟨i,h⟩) else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> ring
  map_smul' c x := by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp [mul_sub]

def rowSpace (L : SplitRows k) (n : ℕ) : RowSpace k where
  carrier := {x | ∀ i : Fin (k-1), n ≤ i.val → x (L.left i) = x (L.right i)}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  zero_mem' := by intro i hi; simp
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

def extendPath (v : Fin (k-1) → List Bool) (i : ℕ) :=
  if h : i < k-1 then v ⟨i,h⟩ else []

structure RowPaths (k : ℕ) (B : ℝ) where
  L : SplitRows k
  v : Fin (k-1) → List Bool
  leaf : Fin k → List Bool
  seed : ∀ i, ∃ w, v i = blockSeed ++ w
  distinct : Function.Injective v
  times : ∀ i, B ≤ blockTime blockScale (v i)
  left : ∀ i, ∃ n : ℕ, leaf (L.left i) = v i ++ [false] ++ List.replicate n false
  right : ∀ i, ∃ n : ℕ, leaf (L.right i) = v i ++ [true] ++ List.replicate n false

def rowOrdered {B : ℝ} (P : RowPaths k B) :=
  ∀ i j, i < j → blockBefore (blockTime blockScale) (P.v i) (P.v j)

end
end Rigidity
