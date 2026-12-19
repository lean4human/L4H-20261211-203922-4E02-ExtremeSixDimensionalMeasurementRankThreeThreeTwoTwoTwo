import FrameConditions
import SixPovmCertificate

open Matrix
open scoped Matrix ComplexOrder

namespace SixPovm

theorem columns_left_inverse (j : Fin 5) :
    ∃ W : Matrix (Fin (blockRank j)) (Fin 6) ℂ, W * columns j = 1 := by
  fin_cases j
  · apply exists_left_inverse_of_coordinate_rows _ ![0, 1, 2]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [columns, Matrix.one_apply, Fin.ext_iff]
  · apply exists_left_inverse_of_coordinate_rows _ ![3, 4, 5]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [columns, Matrix.one_apply, Fin.ext_iff]
  · apply exists_left_inverse_of_coordinate_rows _ ![0, 1]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [columns, Matrix.one_apply, Fin.ext_iff]
  · apply exists_left_inverse_of_coordinate_rows _ ![0, 2]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [columns, Matrix.one_apply, Fin.ext_iff]
  · apply exists_left_inverse_of_coordinate_rows _ ![1, 2]
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [columns, Matrix.one_apply, Fin.ext_iff]

theorem columns_frame_posDef : (∑ j, columns j * (columns j)ᴴ).PosDef := by
  apply frame_posDef_of_first_two blockRank columns
  ext i k
  change (∑ j : Fin 3, columns 0 i j * star (columns 0 k j)) +
    (∑ j : Fin 3, columns 1 i j * star (columns 1 k j)) = (1 : Matrix (Fin 6) (Fin 6) ℂ) i k
  fin_cases i <;> fin_cases k <;>
    norm_num [columns, Matrix.one_apply, blockRank,
      Fin.sum_univ_three, Fin.ext_iff]

theorem blockRank_multiset :
    ((Finset.univ : Finset (Fin 5)).val.map blockRank).filter (fun r => 2 ≤ r) =
      ({3, 3, 2, 2, 2} : Multiset ℕ) := by decide


end SixPovm
