import Quad

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

noncomputable def shuffle (J : M) : M := fun i j => J (j.2,i.1) (i.2,j.1)

theorem shuffle_jam (F : ThreeWeightQubitMap) :
    shuffle (threeWeightJam F) = threeWeightChoi F := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact (jam_choi F a i b j).symm

theorem shuffle_left (U : Q) (J : M) :
    shuffle (tensor U 1 * J) = shuffle J * tensor 1 Uᵀ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [shuffle,tensor,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  ring

theorem shuffle_right (U : Q) (J : M) :
    shuffle (J * tensor U 1) = tensor 1 Uᵀ * shuffle J := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [shuffle,tensor,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  ring

theorem shuffle_conj (U : Q) (J : M) :
    shuffle (tensor U 1 * J * tensor U 1) =
      tensor 1 Uᵀ * shuffle J * tensor 1 Uᵀ := by
  rw [shuffle_right, shuffle_left, mul_assoc]

theorem qReal_nonneg_matrix (J : M) (hJ : (shuffle J).PosSemidef)
    (a b c : ℝ) : 0 ≤ qReal J a b c := by
  let w : Fin 2 × Fin 2 → ℂ := fun i => witness a b c i.1 i.2
  have h := hJ.dotProduct_mulVec_nonneg w
  have he : star w ⬝ᵥ (shuffle J *ᵥ w) = quad J a b c := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, quad, w, shuffle, mul_assoc]
  rw [he] at h
  exact (Complex.nonneg_iff.mp h).1

theorem shuffle_psd (U : Q) (J : M) (hU : (tensor 1 Uᵀ).IsHermitian)
    (hJ : (shuffle J).PosSemidef) :
    (shuffle (tensor U 1 * J * tensor U 1)).PosSemidef := by
  rw [shuffle_conj]
  have h := hJ.conjTranspose_mul_mul_same (tensor 1 Uᵀ)
  rw [hU.eq] at h
  exact h

end ThreeWeightProof
