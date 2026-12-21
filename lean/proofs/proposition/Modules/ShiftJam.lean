import Pauli
import Candidate

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem conjugate_pauli (i j : Fin 4) :
    U i * U j * U i = (phase i j * phase (perm i j) i) • U j := by
  rw [pauli_mul i j,Matrix.smul_mul,pauli_mul (perm i j) i,smul_smul,
    perm_symm (perm i j) i,perm_invol]

theorem left_tensor_conj (A B C : Q) :
    tensor A 1 * tensor B C * tensor A 1 = tensor (A*B*A) C := by
  rw [tensor_mul,tensor_mul,one_mul,mul_one]

theorem right_tensor_conj (A B C : Q) :
    tensor 1 A * tensor B C * tensor 1 A = tensor B (A*C*A) := by
  rw [tensor_mul,tensor_mul,one_mul,mul_one]

noncomputable def conjM (A B : M) := A*B*A

theorem conjM_add (A B C : M) : conjM A (B+C)=conjM A B+conjM A C := by
  simp [conjM,mul_add,add_mul]

theorem conjM_smul (A B : M) (x : ℂ) : conjM A (x • B)=x • conjM A B := by
  simp [conjM]

theorem diag_conj_term (i j : Fin 4) :
    conjM (tensor (U i) 1) (tensor (U j) (U j)) =
      conjM (tensor 1 (U i)) (tensor (U j) (U j)) := by
  rw [conjM,conjM,left_tensor_conj,right_tensor_conj,conjugate_pauli,tensor_smul_left,tensor_smul_right]

theorem diag_as_U (l1 l2 l3 : ℝ) :
    diagonalJam l1 l2 l3 =
      (1/2:ℂ) • (tensor (U 0) (U 0) + (l1:ℂ) • tensor (U 1) (U 1) +
        (l2:ℂ) • tensor (U 2) (U 2) + (l3:ℂ) • tensor (U 3) (U 3)) := by
  simp [diagonalJam,U,pauli_values]

theorem diag_conj_symm (i : Fin 4) (l1 l2 l3 : ℝ) :
    conjM (tensor (U i) 1) (diagonalJam l1 l2 l3) =
      conjM (tensor 1 (U i)) (diagonalJam l1 l2 l3) := by
  rw [diag_as_U]
  simp only [conjM_smul,conjM_add,diag_conj_term]

theorem shifted_jam_right (p : Fin 4 → ℝ) (i : Fin 4) :
    threeWeightJam (P (shift p i)) = conjM (tensor 1 (U i)) (threeWeightJam (P p)) := by
  change (∑ a : Fin 2, ∑ b : Fin 2, tensor (Matrix.single a b 1) (P (shift p i) (Matrix.single b a 1))) =
    tensor 1 (U i) * (∑ a : Fin 2, ∑ b : Fin 2, tensor (Matrix.single a b 1) (P p (Matrix.single b a 1))) * tensor 1 (U i)
  simp only [Matrix.mul_sum,Matrix.sum_mul,right_tensor_conj,shifted_channel]

theorem shifted_jam_left (p : Fin 4 → ℝ) (i : Fin 4) (hp : ∑ j, p j=1) :
    threeWeightJam (P (shift p i)) = conjM (tensor (U i) 1) (threeWeightJam (P p)) := by
  rw [shifted_jam_right,channel_jam p hp,diag_conj_symm]

theorem conjM_mul (A B C : M) (hA : A*A=1) :
    conjM A B * conjM A C = conjM A (B*C) := by
  unfold conjM
  calc
    A*B*A*(A*C*A) = A*B*(A*A)*C*A := by noncomm_ring
    _ = A*(B*C)*A := by rw [hA,mul_one,mul_assoc A B C]

theorem conjM_anti (A B C : M) (hA : A*A=1) :
    anti (conjM A B) (conjM A C) = conjM A (anti B C) := by
  rw [anti,conjM_mul A B C hA,conjM_mul A C B hA,←conjM_add,anti]

theorem left_pauli_square (i : Fin 4) :
    tensor (U i) 1 * tensor (U i) 1 = 1 := by
  rw [tensor_mul,pauli_sq,mul_one,tensor_id]

theorem left_pauli_preserve_right (i : Fin 4) (A : Q) :
    conjM (tensor (U i) 1) (tensor 1 A) = tensor 1 A := by
  rw [conjM,left_tensor_conj,mul_one,pauli_sq]

theorem shifted_bayes (p : Fin 4 → ℝ) (i : Fin 4) (ρ : Q) (J : M)
    (hp : ∑ j, p j=1)
    (h : anti (tensor (P p ρ) 1) J = anti (tensor 1 ρ) (threeWeightJam (P p))) :
    anti (tensor (P (shift p i) ρ) 1) (conjM (tensor (U i) 1) J) =
      anti (tensor 1 ρ) (threeWeightJam (P (shift p i))) := by
  have e : tensor (P (shift p i) ρ) 1 = conjM (tensor (U i) 1) (tensor (P p ρ) 1) := by
    rw [shifted_channel,conjM,left_tensor_conj]
  rw [e,conjM_anti _ _ _ (left_pauli_square i),h,
    ←conjM_anti _ _ _ (left_pauli_square i),left_pauli_preserve_right,←shifted_jam_left p i hp]

end ThreeWeightProof
