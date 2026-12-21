import Pauli

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem pauli_trace (i : Fin 4) (A : Q) : trace (U i*A*U i)=trace A := by
  rw [trace_mul_comm,←mul_assoc,pauli_sq,one_mul]

theorem trace_preserving (p : Fin 4 → ℝ) (hp : ∑ μ, p μ=1) :
    ∀ A, trace (P p A)=trace A := by
  intro A
  change trace (∑ μ, (p μ:ℂ) • (U μ*A*U μ))=trace A
  simp only [trace_sum,trace_smul,pauli_trace,smul_eq_mul,←Finset.sum_mul,←Complex.ofReal_sum,hp]
  norm_num

theorem adjoint_term (i : Fin 4) (A B : Q) :
    trace (Aᴴ*(U i*B*U i)) = trace ((U i*A*U i)ᴴ*B) := by
  rw [conjTranspose_mul,conjTranspose_mul,(pauli_herm i).eq]
  calc
    trace (Aᴴ*(U i*B*U i)) = trace ((Aᴴ*U i*B)*U i) := by simp only [mul_assoc]
    _ = trace (U i*(Aᴴ*U i*B)) := trace_mul_comm _ _
    _ = trace (U i*(Aᴴ*(U i*B))) := by rw [mul_assoc Aᴴ]
    _ = trace (U i*(Aᴴ*U i)*B) := by simp only [mul_assoc]

theorem self_adjoint (p : Fin 4 → ℝ) (A B : Q) :
    trace (Aᴴ*P p B)=trace ((P p A)ᴴ*B) := by
  change trace (Aᴴ*∑ μ, (p μ:ℂ) • (U μ*B*U μ)) =
    trace ((∑ μ, (p μ:ℂ) • (U μ*A*U μ))ᴴ*B)
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,
    trace_smul,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    adjoint_term]
  simp

noncomputable def pauliVec (i : Fin 4) : Fin 2 × Fin 2 → ℂ := fun v => U i v.1 v.2

theorem single_conj (μ : Fin 4) (i j a b : Fin 2) :
    ((U μ * (Matrix.single i j (1:ℂ) : Q) * U μ) : Q) a b =
      (U μ a i) * star (U μ b j) := by
  have h : U μ j b = star (U μ b j) := by
    have h' := congrArg (fun A : Q => A j b) (pauli_herm μ).eq
    exact h'.symm
  rw [←h]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.single_apply,Fin.sum_univ_two]

theorem choi_sum (p : Fin 4 → ℝ) :
    threeWeightChoi (P p) =
      ∑ μ, (p μ:ℂ) • vecMulVec (pauliVec μ) (star (pauliVec μ)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change ((∑ μ : Fin 4, (p μ:ℂ) • (U μ * (Matrix.single i j (1:ℂ) : Q) * U μ)) : Q) a b =
    (∑ μ, (p μ:ℂ) • vecMulVec (pauliVec μ) (star (pauliVec μ))) (a,i) (b,j)
  simp [Matrix.sum_apply,Matrix.smul_apply,single_conj,pauliVec,vecMulVec_apply]

theorem channel_psd (p : Fin 4 → ℝ) (hp0 : ∀ μ, 0≤p μ) : (threeWeightChoi (P p)).PosSemidef := by
  rw [choi_sum]
  apply Matrix.posSemidef_sum
  intro μ _
  have h := Matrix.posSemidef_vecMulVec_self_star (pauliVec μ)
  have h' := h.smul (hp0 μ)
  exact h'

theorem channel_cptp (p : Fin 4 → ℝ) (hp0 : ∀ μ, 0≤p μ) (hp : ∑ μ, p μ=1) :
    threeWeightCPTP (P p) := ⟨channel_psd p hp0,trace_preserving p hp⟩

theorem central_bloch : bloch 0 0 0=(1/2:ℂ) • (1:Q) := by
  have h : spin 0 0 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spin]
  simp [bloch,h]

theorem maximally_mixed (p : Fin 4 → ℝ) (hp0 : ∀ μ, 0≤p μ) (hp : ∑ μ, p μ=1) :
    threeWeightBayesianInverse (P p) (P p) (P p) ((1/2:ℂ) • (1:Q)) := by
  refine ⟨channel_cptp p hp0 hp,?_⟩
  have he : P p ((1/2:ℂ) • (1:Q))=(1/2:ℂ) • (1:Q) := by
    rw [←central_bloch,channel_bloch p hp]
    simp only [mul_zero]
  rw [he]
  change tensor ((1/2:ℂ) • (1:Q)) 1 * threeWeightJam (P p) +
    threeWeightJam (P p) * tensor ((1/2:ℂ) • (1:Q)) 1 =
    tensor 1 ((1/2:ℂ) • (1:Q)) * threeWeightJam (P p) +
    threeWeightJam (P p) * tensor 1 ((1/2:ℂ) • (1:Q))
  simp only [tensor_smul_left,tensor_smul_right]

end ThreeWeightProof
