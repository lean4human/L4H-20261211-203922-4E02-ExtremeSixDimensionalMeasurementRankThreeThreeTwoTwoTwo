/- SPDX-License-Identifier: Apache-2.0
   Copyright 2026 The Omega Institute (original normalization and support proofs). -/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Normalization and the support argument are generalized from the seven-dimensional
framework in trureturing commit a516467419a25a2bbf2400f9efd1955034d8e415,
D5/S3/Quantum/Measurement/ExtremePOVMRankThreeThreeTwoSix.lean.
-/

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace SixPovm

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem normalizer_exists {T : Matrix α α ℂ} (hT : T.PosDef) :
    ∃ R : Matrix α α ℂ, IsUnit R.det ∧ R * T * Rᴴ = 1 := by
  rcases (CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hT.isStrictlyPositive) with ⟨b, hb, hframe⟩
  have hdet : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  have hstardet : IsUnit bᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hdet.star
  refine ⟨b⁻¹, ?_, ?_⟩
  · exact Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.isUnit_nonsing_inv_iff.mpr hb)
  · rw [hframe, Matrix.conjTranspose_nonsing_inv]
    calc
      b⁻¹ * (b * bᴴ) * bᴴ⁻¹ = (b⁻¹ * b) * (bᴴ * bᴴ⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul b hdet, Matrix.mul_nonsing_inv bᴴ hstardet]
        simp

omit [DecidableEq α] in
private theorem supported_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Matrix α ι ℂ) (w : Matrix ι α ℂ) (hwu : w * u = 1)
    (a b : Matrix α α ℂ) (ha : a.PosSemidef) (hb : b.PosSemidef)
    (hm : u * uᴴ = (1 / 2 : ℂ) • (a + b)) :
    a - u * uᴴ = u * (w * (a - u * uᴴ) * wᴴ) * uᴴ := by
  have hs : a + b = (2 : ℂ) • (u * uᴴ) := by
    rw [hm, smul_smul]
    norm_num
  have hk : ∀ y, uᴴ *ᵥ y = 0 → a *ᵥ y = 0 := by
    intro y hy
    apply ha.dotProduct_mulVec_zero_iff.mp
    have hq : star y ⬝ᵥ a *ᵥ y + star y ⬝ᵥ b *ᵥ y = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hs, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hy]
      simp
    exact (add_eq_zero_iff_of_nonneg (ha.dotProduct_mulVec_nonneg y)
      (hb.dotProduct_mulVec_nonneg y)).mp hq |>.1
  let d := a - u * uᴴ
  have hd : d.IsHermitian := ha.isHermitian.sub (isHermitian_mul_conjTranspose_self u)
  have hdk : ∀ y, uᴴ *ᵥ y = 0 → d *ᵥ y = 0 := by
    intro y hy
    change (a - u * uᴴ) *ᵥ y = 0
    rw [Matrix.sub_mulVec, hk y hy, ← Matrix.mulVec_mulVec, hy]
    simp
  have hstar : uᴴ * wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hwu, Matrix.conjTranspose_one]
  have hr : d = d * wᴴ * uᴴ := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    have hz : uᴴ *ᵥ (z - wᴴ *ᵥ (uᴴ *ᵥ z)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hstar, Matrix.one_mulVec, sub_self]
    have hh := hdk _ hz
    rw [Matrix.mulVec_sub] at hh
    simpa only [← Matrix.mulVec_mulVec] using sub_eq_zero.mp hh
  have hl : d = u * w * d := by
    have hh := congrArg Matrix.conjTranspose hr
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hd.eq, Matrix.mul_assoc] using hh
  change d = u * (w * d * wᴴ) * uᴴ
  calc
    d = u * w * d := hl
    _ = u * w * (d * wᴴ * uᴴ) := congrArg (fun t => u * w * t) hr
    _ = _ := by simp only [Matrix.mul_assoc]


/-- A positive frame of Gram effects defines an extreme POVM of the same ranks if
the associated conjugation map on block coefficients has trivial kernel. -/
theorem exists_extreme_povm_of_gram_frame {κ : Type*} [Fintype κ]
    {ι : κ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (U : ∀ j, Matrix α (ι j) ℂ) (L : ∀ j, Matrix (ι j) α ℂ)
    (hL : ∀ j, L j * U j = 1)
    (hFrame : (∑ j, U j * (U j)ᴴ).PosDef)
    (hInd : ∀ D : ∀ j, Matrix (ι j) (ι j) ℂ,
      (∑ j, U j * D j * (U j)ᴴ) = 0 → ∀ j, D j = 0) :
    ∃ M : κ → Matrix α α ℂ,
      ((∀ j, (M j).PosSemidef) ∧ (∑ j, M j) = 1) ∧
      (∀ A B : κ → Matrix α α ℂ,
        ((∀ j, (A j).PosSemidef) ∧ (∑ j, A j) = 1) →
        ((∀ j, (B j).PosSemidef) ∧ (∑ j, B j) = 1) →
        (∀ j, M j = (1 / 2 : ℂ) • (A j + B j)) → A = M ∧ B = M) ∧
      ∀ j, (M j).rank = Fintype.card (ι j) := by
  classical
  obtain ⟨R, hR, hNorm⟩ := normalizer_exists hFrame
  have hRstar : IsUnit Rᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hR.star
  let u (j : κ) := R * U j
  let w (j : κ) := L j * R⁻¹
  let M (j : κ) := u j * (u j)ᴴ
  have hw (j : κ) : w j * u j = 1 := by
    dsimp only [w, u]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R,
      Matrix.nonsing_inv_mul R hR, Matrix.one_mul, hL]
  have hMsum : ∑ j, M j = 1 := by
    simpa only [Matrix.sum_mul, Matrix.mul_sum, M, u, Matrix.conjTranspose_mul,
      Matrix.mul_assoc] using hNorm
  refine ⟨M, ⟨fun j => posSemidef_self_mul_conjTranspose (u j), hMsum⟩, ?_, ?_⟩
  · intro A B hA hB hmid
    let D (j : κ) := w j * (A j - M j) * (w j)ᴴ
    have hRep (j : κ) : A j - M j = u j * D j * (u j)ᴴ :=
      supported_decomposition (u j) (w j) (hw j) (A j) (B j)
        (hA.1 j) (hB.1 j) (hmid j)
    have hSum : (∑ j, u j * D j * (u j)ᴴ) = 0 := by
      simp_rw [← hRep]
      rw [Finset.sum_sub_distrib, hA.2, hMsum, sub_self]
    have hNormZero : R * (∑ j, U j * D j * (U j)ᴴ) * Rᴴ = 0 := by
      simpa only [Matrix.sum_mul, Matrix.mul_sum, u, Matrix.conjTranspose_mul,
        Matrix.mul_assoc] using hSum
    have hRawZero : (∑ j, U j * D j * (U j)ᴴ) = 0 := by
      have hRight := Matrix.mul_left_injective_of_inv (l := α) Rᴴ (Rᴴ)⁻¹
        (Matrix.mul_nonsing_inv Rᴴ hRstar)
      have hLeft := Matrix.mul_right_injective_of_inv (l := α) R⁻¹ R
        (Matrix.nonsing_inv_mul R hR)
      apply hLeft
      apply hRight
      simpa only [Matrix.mul_zero, Matrix.zero_mul] using hNormZero
    have hD := hInd D hRawZero
    have hEq : A = M := by
      funext j
      apply sub_eq_zero.mp
      rw [hRep j, hD j, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨hEq, ?_⟩
    funext j
    have h := congrArg (fun X : Matrix α α ℂ => (2 : ℂ) • X) (hmid j)
    rw [hEq] at h
    norm_num [smul_smul, two_smul] at h
    exact h.symm
  · intro j
    change (u j * (u j)ᴴ).rank = _
    rw [Matrix.rank_self_mul_conjTranspose]
    apply le_antisymm
    · exact (u j).rank_le_card_width
    · have h := Matrix.rank_mul_le_right (w j) (u j)
      rw [hw, Matrix.rank_one] at h
      exact h

end SixPovm
