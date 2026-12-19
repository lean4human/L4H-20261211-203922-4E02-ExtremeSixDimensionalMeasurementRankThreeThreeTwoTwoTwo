import Mathlib

open Matrix
open scoped Matrix ComplexOrder

namespace SixPovm

/-- Reading a choice of standard coordinate rows gives a left inverse of
the column matrix for an outcome. -/
theorem exists_left_inverse_of_coordinate_rows {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (U : Matrix α ι ℂ) (row : ι → α)
    (hrow : ∀ i j, U (row i) j = (1 : Matrix ι ι ℂ) i j) :
    ∃ W : Matrix ι α ℂ, W * U = 1 := by
  classical
  refine ⟨Matrix.of (fun i k => if k = row i then 1 else 0), ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  simp_rw [ite_mul, one_mul, zero_mul]
  simpa using hrow i j

/-- Two complementary coordinate Gram matrices give a positive definite
lower bound for the sum of the five Gram matrices. -/
theorem frame_posDef_of_first_two {α : Type*} [Fintype α] [DecidableEq α]
    (r : Fin 5 → ℕ) (U : (j : Fin 5) → Matrix α (Fin (r j)) ℂ)
    (h : U 0 * (U 0)ᴴ + U 1 * (U 1)ᴴ = 1) :
    (∑ j, U j * (U j)ᴴ).PosDef := by
  have hp (j : Fin 5) : (U j * (U j)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  rw [Fin.sum_univ_five, h]
  exact ((Matrix.PosDef.one.add_posSemidef (hp 2)).add_posSemidef (hp 3)).add_posSemidef (hp 4)


end SixPovm
