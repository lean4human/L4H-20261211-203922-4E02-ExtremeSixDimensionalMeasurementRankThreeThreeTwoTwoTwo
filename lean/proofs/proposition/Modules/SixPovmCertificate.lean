import Mathlib

namespace SixPovm

open Matrix

def blockRank (j : Fin 5) : ℕ := if j.val < 2 then 3 else 2

def columns (j : Fin 5) : Matrix (Fin 6) (Fin (blockRank j)) ℂ :=
  match j with
  | ⟨0, _⟩ => !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 0; 0, 0, 0; 0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1]
  | ⟨2, _⟩ => !![1, 0; 0, 1; 0, 0; 1, 0; 0, 1; 0, 0]
  | ⟨3, _⟩ => !![1, 0; 0, 0; 0, 1; 0, 0; 0, 1; 1, 0]
  | ⟨4, _⟩ => !![0, 0; 1, 0; 0, 1; 0, 1; 1, 0; 1, 0]
  | ⟨n + 5, h⟩ => False.elim (by omega)


private theorem rawBlock2_eq_zero
    (D : ∀ j, Matrix (Fin (blockRank j)) (Fin (blockRank j)) ℂ)
    (hsum : (∑ j, columns j * D j * (columns j)ᴴ) = 0) : D 2 = 0 := by
  let D0 : Matrix (Fin 3) (Fin 3) ℂ := D 0
  let D1 : Matrix (Fin 3) (Fin 3) ℂ := D 1
  let D2 : Matrix (Fin 2) (Fin 2) ℂ := D 2
  let D3 : Matrix (Fin 2) (Fin 2) ℂ := D 3
  let D4 : Matrix (Fin 2) (Fin 2) ℂ := D 4
  let U0 : Matrix (Fin 6) (Fin 3) ℂ := columns 0
  let U1 : Matrix (Fin 6) (Fin 3) ℂ := columns 1
  let U2 : Matrix (Fin 6) (Fin 2) ℂ := columns 2
  let U3 : Matrix (Fin 6) (Fin 2) ℂ := columns 3
  let U4 : Matrix (Fin 6) (Fin 2) ℂ := columns 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
  change U0 * D0 * U0ᴴ + (U1 * D1 * U1ᴴ + (U2 * D2 * U2ᴴ +
    (U3 * D3 * U3ᴴ + (U4 * D4 * U4ᴴ + 0)))) = 0 at hsum
  have entry04 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 4) hsum
  have entry13 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 3) hsum
  have entry14 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 4) hsum
  have entry15 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 5) hsum
  have entry24 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 4) hsum
  have entry30 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 0) hsum
  have entry31 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 1) hsum
  have entry42 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 2) hsum
  have entry52 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 2) hsum
  simp [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
    Matrix.col, U0, U1, U2, U3, U4, columns, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply] at entry04 entry13 entry14 entry15 entry24 entry30 entry31 entry42 entry52
  change D2 = 0
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · change D2 0 0 = 0
    linear_combination entry30
  · change D2 0 1 = 0
    linear_combination (1 / 2 : ℂ) * entry04 - (1 / 2 : ℂ) * entry24 + (1 / 2 : ℂ) * entry31 + (1 / 2 : ℂ) * entry42 - (1 / 2 : ℂ) * entry52
  · change D2 1 0 = 0
    linear_combination (1 / 2 : ℂ) * entry04 + entry13 + (1 / 2 : ℂ) * entry24 - (1 / 2 : ℂ) * entry31 - (1 / 2 : ℂ) * entry42 - (1 / 2 : ℂ) * entry52
  · change D2 1 1 = 0
    linear_combination entry14 - entry15

private theorem rawBlock3_eq_zero
    (D : ∀ j, Matrix (Fin (blockRank j)) (Fin (blockRank j)) ℂ)
    (hsum : (∑ j, columns j * D j * (columns j)ᴴ) = 0) : D 3 = 0 := by
  let D0 : Matrix (Fin 3) (Fin 3) ℂ := D 0
  let D1 : Matrix (Fin 3) (Fin 3) ℂ := D 1
  let D2 : Matrix (Fin 2) (Fin 2) ℂ := D 2
  let D3 : Matrix (Fin 2) (Fin 2) ℂ := D 3
  let D4 : Matrix (Fin 2) (Fin 2) ℂ := D 4
  let U0 : Matrix (Fin 6) (Fin 3) ℂ := columns 0
  let U1 : Matrix (Fin 6) (Fin 3) ℂ := columns 1
  let U2 : Matrix (Fin 6) (Fin 2) ℂ := columns 2
  let U3 : Matrix (Fin 6) (Fin 2) ℂ := columns 3
  let U4 : Matrix (Fin 6) (Fin 2) ℂ := columns 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
  change U0 * D0 * U0ᴴ + (U1 * D1 * U1ᴴ + (U2 * D2 * U2ᴴ +
    (U3 * D3 * U3ᴴ + (U4 * D4 * U4ᴴ + 0)))) = 0 at hsum
  have entry04 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 4) hsum
  have entry05 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 5) hsum
  have entry13 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 3) hsum
  have entry24 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 4) hsum
  have entry31 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 1) hsum
  have entry40 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 0) hsum
  have entry42 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 2) hsum
  have entry52 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 2) hsum
  simp [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
    Matrix.col, U0, U1, U2, U3, U4, columns, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply] at entry04 entry05 entry13 entry24 entry31 entry40 entry42 entry52
  change D3 = 0
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · change D3 0 0 = 0
    linear_combination entry05
  · change D3 0 1 = 0
    linear_combination (1 / 2 : ℂ) * entry04 + (1 / 2 : ℂ) * entry24 - (1 / 2 : ℂ) * entry31 - (1 / 2 : ℂ) * entry42 + (1 / 2 : ℂ) * entry52
  · change D3 1 0 = 0
    linear_combination -(1 / 2 : ℂ) * entry04 - entry13 - (1 / 2 : ℂ) * entry24 + (1 / 2 : ℂ) * entry31 + entry40 + (1 / 2 : ℂ) * entry42 + (1 / 2 : ℂ) * entry52
  · change D3 1 1 = 0
    linear_combination (1 / 2 : ℂ) * entry04 + (1 / 2 : ℂ) * entry24 - (1 / 2 : ℂ) * entry31 + (1 / 2 : ℂ) * entry42 - (1 / 2 : ℂ) * entry52

private theorem rawBlock4_eq_zero
    (D : ∀ j, Matrix (Fin (blockRank j)) (Fin (blockRank j)) ℂ)
    (hsum : (∑ j, columns j * D j * (columns j)ᴴ) = 0) : D 4 = 0 := by
  let D0 : Matrix (Fin 3) (Fin 3) ℂ := D 0
  let D1 : Matrix (Fin 3) (Fin 3) ℂ := D 1
  let D2 : Matrix (Fin 2) (Fin 2) ℂ := D 2
  let D3 : Matrix (Fin 2) (Fin 2) ℂ := D 3
  let D4 : Matrix (Fin 2) (Fin 2) ℂ := D 4
  let U0 : Matrix (Fin 6) (Fin 3) ℂ := columns 0
  let U1 : Matrix (Fin 6) (Fin 3) ℂ := columns 1
  let U2 : Matrix (Fin 6) (Fin 2) ℂ := columns 2
  let U3 : Matrix (Fin 6) (Fin 2) ℂ := columns 3
  let U4 : Matrix (Fin 6) (Fin 2) ℂ := columns 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
  change U0 * D0 * U0ᴴ + (U1 * D1 * U1ᴴ + (U2 * D2 * U2ᴴ +
    (U3 * D3 * U3ᴴ + (U4 * D4 * U4ᴴ + 0)))) = 0 at hsum
  have entry04 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 4) hsum
  have entry15 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 5) hsum
  have entry24 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 4) hsum
  have entry31 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 1) hsum
  have entry32 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 2) hsum
  have entry42 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 2) hsum
  have entry52 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 2) hsum
  simp [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
    Matrix.col, U0, U1, U2, U3, U4, columns, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply] at entry04 entry15 entry24 entry31 entry32 entry42 entry52
  change D4 = 0
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · change D4 0 0 = 0
    linear_combination entry15
  · change D4 0 1 = 0
    linear_combination -(1 / 2 : ℂ) * entry04 - (1 / 2 : ℂ) * entry24 + (1 / 2 : ℂ) * entry31 + (1 / 2 : ℂ) * entry42 + (1 / 2 : ℂ) * entry52
  · change D4 1 0 = 0
    linear_combination -(1 / 2 : ℂ) * entry04 + (1 / 2 : ℂ) * entry24 + (1 / 2 : ℂ) * entry31 - (1 / 2 : ℂ) * entry42 + (1 / 2 : ℂ) * entry52
  · change D4 1 1 = 0
    linear_combination entry32

private theorem rawDiagonalBlocks_eq_zero
    (D : ∀ j, Matrix (Fin (blockRank j)) (Fin (blockRank j)) ℂ)
    (hsum : (∑ j, columns j * D j * (columns j)ᴴ) = 0) :
    D 0 = 0 ∧ D 1 = 0 := by
  let D0 : Matrix (Fin 3) (Fin 3) ℂ := D 0
  let D1 : Matrix (Fin 3) (Fin 3) ℂ := D 1
  let U0 : Matrix (Fin 6) (Fin 3) ℂ := columns 0
  let U1 : Matrix (Fin 6) (Fin 3) ℂ := columns 1
  have h2 := rawBlock2_eq_zero D hsum
  have h3 := rawBlock3_eq_zero D hsum
  have h4 := rawBlock4_eq_zero D hsum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsum
  change U0 * D0 * U0ᴴ + (U1 * D1 * U1ᴴ + (columns 2 * D 2 * (columns 2)ᴴ +
    (columns 3 * D 3 * (columns 3)ᴴ + (columns 4 * D 4 * (columns 4)ᴴ + 0)))) = 0 at hsum
  simp only [h2, h3, h4, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hsum
  constructor
  · change D0 = 0
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b
    · change D0 0 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 0) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 0 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 1) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 0 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 2) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 1 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 0) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 1 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 1) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 1 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 2) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 2 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 0) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 2 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 1) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D0 2 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 2) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
  · change D1 = 0
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b
    · change D1 0 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 3) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 0 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 4) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 0 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 5) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 1 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 3) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 1 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 4) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 1 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 5) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 2 0 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 3) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 2 1 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 4) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h
    · change D1 2 2 = 0
      have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 5 5) hsum
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.col, U0, U1, columns, Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h

/-- The 30 within-block outer products of the five explicit frames are independent. -/
theorem rawCoefficients_eq_zero
    (D : ∀ j, Matrix (Fin (blockRank j)) (Fin (blockRank j)) ℂ)
    (hsum : (∑ j, columns j * D j * (columns j)ᴴ) = 0) (j : Fin 5) : D j = 0 := by
  fin_cases j
  · exact (rawDiagonalBlocks_eq_zero D hsum).1
  · exact (rawDiagonalBlocks_eq_zero D hsum).2
  · exact rawBlock2_eq_zero D hsum
  · exact rawBlock3_eq_zero D hsum
  · exact rawBlock4_eq_zero D hsum

end SixPovm
