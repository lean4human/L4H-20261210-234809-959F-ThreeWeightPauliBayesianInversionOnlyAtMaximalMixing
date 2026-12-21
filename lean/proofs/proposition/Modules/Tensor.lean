import Jam

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem tensor_mul (A B C D : Q) : tensor A B * tensor C D = tensor (A*C) (B*D) := by
  exact (Matrix.mul_kronecker_mul A C B D).symm

theorem tensor_id : tensor (1:Q) (1:Q) = (1:M) := Matrix.one_kronecker_one

theorem tensor_add_left (A B C : Q) :
    tensor (A+B) C = tensor A C + tensor B C := Matrix.add_kronecker A B C

theorem tensor_add_right (A B C : Q) :
    tensor A (B+C) = tensor A B + tensor A C := Matrix.kronecker_add A B C

theorem tensor_smul_left (c : ℂ) (A B : Q) :
    tensor (c • A) B = c • tensor A B := Matrix.smul_kronecker c A B

theorem tensor_smul_right (c : ℂ) (A B : Q) :
    tensor A (c • B) = c • tensor A B := Matrix.kronecker_smul c A B

theorem cross_commute (A B : Q) :
    tensor A 1 * tensor 1 B = tensor 1 B * tensor A 1 := by
  rw [tensor_mul, tensor_mul, mul_one, one_mul, one_mul, mul_one]

theorem tensor_spin_square (x y z : ℝ) :
    tensor (spin x y z) 1 * tensor (spin x y z) 1 =
      ((x^2+y^2+z^2 : ℝ):ℂ) • (1:M) := by
  rw [tensor_mul, spin_square, mul_one, tensor_smul_left, tensor_id]

theorem spin_linear (x y z : ℝ) :
    spin x y z = (x:ℂ) • sx + (y:ℂ) • sy + (z:ℂ) • sz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,sx,sy,sz,sub_eq_add_neg]

theorem spin_ax (x y z : ℝ) :
    spin x y z * sx + sx * spin x y z = (2*(x:ℂ)) • (1:Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [-Matrix.cons_mul, spin,sx,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem spin_ay (x y z : ℝ) :
    spin x y z * sy + sy * spin x y z = (2*(y:ℂ)) • (1:Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [-Matrix.cons_mul, spin,sy,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem spin_az (x y z : ℝ) :
    spin x y z * sz + sz * spin x y z = (2*(z:ℂ)) • (1:Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [-Matrix.cons_mul, spin,sz,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

end ThreeWeightProof
