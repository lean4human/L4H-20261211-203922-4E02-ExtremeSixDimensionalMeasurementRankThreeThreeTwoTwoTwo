import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  let Effect := Matrix (Fin 6) (Fin 6) ℂ
  ∃ (n : ℕ) (M : Fin n → Effect),
    let isPOVM (P : Fin n → Effect) : Prop :=
      (∀ j, Matrix.PosSemidef (P j)) ∧ Finset.univ.sum P = (1 : Effect)
    isPOVM M ∧
      (∀ A B : Fin n → Effect,
        isPOVM A → isPOVM B →
        (∀ j, M j = (1 / 2 : ℂ) • (A j + B j)) →
        A = M ∧ B = M) ∧
      ((Finset.univ : Finset (Fin n)).val.map (fun j => Matrix.rank (M j))).filter
        (fun r => 2 ≤ r) = ({3, 3, 2, 2, 2} : Multiset ℕ)
