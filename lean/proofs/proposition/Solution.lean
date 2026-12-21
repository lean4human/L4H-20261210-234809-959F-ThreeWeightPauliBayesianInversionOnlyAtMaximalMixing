import Target
import Necessity
import ChannelProperties

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp0 hp hc
  refine ⟨ThreeWeightProof.self_adjoint p,?_⟩
  intro ρ hρ
  constructor
  · rintro ⟨F,hF⟩
    exact ThreeWeightProof.necessary p hp0 hp hc ρ hρ F hF
  · intro h
    rw [h]
    exact ⟨threeWeightPauliChannel p,ThreeWeightProof.maximally_mixed p hp0 hp⟩
