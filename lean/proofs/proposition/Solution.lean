-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.QuantumChannels.PauliThreeWeightBayesianInverseUniqueness

open scoped ComplexOrder MatrixOrder
open D5.S3.QuantumChannels
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

private theorem pauliChannel_eq (p : Fin 4 → ℝ) :
    threeWeightPauliChannel p = PauliThreeWeightBayesianInverseUniqueness.pauliChannel p :=
  rfl

private theorem jam_eq (F : ThreeWeightQubitMap) :
    threeWeightJam F = PauliThreeWeightBayesianInverseUniqueness.jam F :=
  rfl

private theorem cptp_iff (F : ThreeWeightQubitMap) :
    threeWeightCPTP F ↔ CoPRelativeQuantumnessRefutation.IsCPTP F := by
  have hChoi : MatrixMap.IsCompletelyPositive F ↔ (threeWeightChoi F).PosSemidef := by
    simpa only [threeWeightChoi, MatrixMap.choi_matrix] using
      MatrixMap.choi_PSD_iff_CP_map F
  exact and_congr hChoi.symm Iff.rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp hsum hsupport
  rw [pauliChannel_eq]
  obtain ⟨hAdjoint, hInverse⟩ :=
    PauliThreeWeightBayesianInverseUniqueness.result p hp hsum hsupport
  constructor
  · exact hAdjoint
  · intro ρ hρ
    refine Iff.trans ?_ (hInverse ρ hρ)
    apply exists_congr
    intro F
    unfold threeWeightBayesianInverse PauliThreeWeightBayesianInverseUniqueness.IsBayesianInverse
    simp only [jam_eq]
    exact and_congr (cptp_iff F) Iff.rfl
