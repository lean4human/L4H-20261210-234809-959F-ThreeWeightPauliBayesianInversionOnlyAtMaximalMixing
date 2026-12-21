import Tensor

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

noncomputable def U (i : Fin 4) : Q := threeWeightPauliMatrices i

def perm (i j : Fin 4) : Fin 4 :=
  (![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] : Fin 4 → Fin 4 → Fin 4) i j

noncomputable def phase (i j : Fin 4) : ℂ :=
  (![![1,1,1,1], ![1,1,Complex.I,-Complex.I],
     ![1,-Complex.I,1,Complex.I], ![1,Complex.I,-Complex.I,1]] : Fin 4 → Fin 4 → ℂ) i j

def shift (p : Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ := fun j => p (perm i j)

theorem perm_symm (i j : Fin 4) : perm i j=perm j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem perm_invol (i j : Fin 4) : perm i (perm i j)=j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem perm_zero (i : Fin 4) : perm i 0=i := by fin_cases i <;> rfl

theorem perm_self (i : Fin 4) : perm i i=0 := by fin_cases i <;> rfl

theorem shift_sum (p : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j, shift p i j = ∑ j, p j := by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  fin_cases i <;> simp [shift,perm] <;> abel

theorem pauli_mul (i j : Fin 4) : U i * U j = phase i j • U (perm i j) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [-Matrix.cons_mul,U,pauli_values,phase,perm,sx,sy,sz,spin,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem phase_cancel (i j : Fin 4) : phase i j * phase j i = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [phase,Complex.I_mul_I]

theorem pauli_conj_term (i j : Fin 4) (A : Q) :
    U i * (U j * A * U j) * U i = U (perm i j) * A * U (perm i j) := by
  calc
    U i * (U j * A * U j) * U i = (U i * U j) * A * (U j * U i) := by noncomm_ring
    _ = _ := by
      rw [pauli_mul i j, pauli_mul j i, perm_symm j i]
      rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,phase_cancel,one_smul]

theorem pauli_sq (i : Fin 4) : U i * U i = 1 := by
  rw [pauli_mul,perm_self]
  fin_cases i <;> simp [phase,U,pauli_values]

theorem pauli_herm (i : Fin 4) : (U i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [U,pauli_values,sx,sy,sz,spin,Matrix.conjTranspose_apply]

theorem pauli_transpose_herm (i : Fin 4) : (tensor 1 (U i)ᵀ).IsHermitian := by
  fin_cases i <;> ext ⟨a,b⟩ ⟨c,d⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [tensor,U,pauli_values,sx,sy,sz,spin,Matrix.conjTranspose_apply]

theorem shifted_channel (p : Fin 4 → ℝ) (i : Fin 4) (A : Q) :
    P (shift p i) A = U i * P p A * U i := by
  change (∑ j, ((shift p i) j:ℂ) • (U j * A * U j)) =
    U i * (∑ j, (p j:ℂ) • (U j * A * U j)) * U i
  rw [Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,pauli_conj_term]
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  fin_cases i <;> simp [shift,perm] <;> abel

end ThreeWeightProof
