import Target
import ExtremeGramFrame
import ConcreteFrameConditions
import SixPovmCertificate

open SixPovm

theorem wishpool_solution : wishpool_target_prop := by
  classical
  choose L hL using columns_left_inverse
  obtain ⟨M, hPOVM, hExtreme, hRanks⟩ :=
    exists_extreme_povm_of_gram_frame columns L hL columns_frame_posDef rawCoefficients_eq_zero
  refine ⟨5, M, hPOVM, hExtreme, ?_⟩
  have hr : (fun j => Matrix.rank (M j)) = blockRank := by
    funext j
    exact (hRanks j).trans (Fintype.card_fin _)
  rw [hr]
  exact blockRank_multiset
