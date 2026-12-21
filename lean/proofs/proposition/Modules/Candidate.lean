import Tensor

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

def anti {n : Type*} [Fintype n] (A B : Matrix n n ℂ) := A*B+B*A

theorem anti_add (A B C : M) : anti A (B+C) = anti A B + anti A C := by
  simp only [anti,mul_add,add_mul]
  abel

theorem anti_smul (A B : M) (c : ℂ) : anti A (c • B) = c • anti A B := by
  simp [anti,smul_add]

theorem anti_symm (A B : M) : anti A B = anti B A := by simp [anti,add_comm]

theorem anti_left_tensor (A B C : Q) :
    anti (tensor A 1) (tensor B C) = tensor (anti A B) C := by
  rw [anti,tensor_mul,tensor_mul,one_mul,mul_one,←tensor_add_left,anti]

theorem anti_right_tensor (A B C : Q) :
    anti (tensor 1 A) (tensor B C) = tensor B (anti A C) := by
  rw [anti,tensor_mul,tensor_mul,one_mul,mul_one,←tensor_add_right,anti]

noncomputable def corr (l1 l2 l3 : ℝ) : M :=
  (l1:ℂ) • tensor sx sx + (l2:ℂ) • tensor sy sy + (l3:ℂ) • tensor sz sz

theorem diagonal_form (l1 l2 l3 : ℝ) : diagonalJam l1 l2 l3 = (1/2:ℂ) • (1+corr l1 l2 l3) := by
  rw [diagonalJam,tensor_id,corr]
  abel

theorem anti_left_corr (l1 l2 l3 x y z : ℝ) :
    anti (tensor (spin x y z) 1) (corr l1 l2 l3) =
      (2:ℂ) • tensor 1 (spin (l1*x) (l2*y) (l3*z)) := by
  simp only [corr,anti_add,anti_smul,anti_left_tensor]
  simp only [anti,spin_ax,spin_ay,spin_az,tensor_smul_left]
  rw [spin_linear (l1*x) (l2*y) (l3*z)]
  simp only [tensor_add_right,tensor_smul_right,smul_add,smul_smul,Complex.ofReal_mul]
  module

theorem anti_right_corr (l1 l2 l3 x y z : ℝ) :
    anti (tensor 1 (spin x y z)) (corr l1 l2 l3) =
      (2:ℂ) • tensor (spin (l1*x) (l2*y) (l3*z)) 1 := by
  simp only [corr,anti_add,anti_smul,anti_right_tensor]
  simp only [anti,spin_ax,spin_ay,spin_az,tensor_smul_right]
  rw [spin_linear (l1*x) (l2*y) (l3*z)]
  simp only [tensor_add_left,tensor_smul_left,smul_add,smul_smul,Complex.ofReal_mul]
  module

theorem left_bloch (x y z : ℝ) :
    tensor (bloch x y z) 1 = (1/2:ℂ) • ((1:M)+tensor (spin x y z) 1) := by
  rw [bloch,tensor_smul_left,tensor_add_left,tensor_id]

theorem right_bloch (x y z : ℝ) :
    tensor 1 (bloch x y z) = (1/2:ℂ) • ((1:M)+tensor 1 (spin x y z)) := by
  rw [bloch,tensor_smul_right,tensor_add_right,tensor_id]

theorem anti_left_main (T V L : M) (s : ℂ) (hT : T*T=s • (1:M)) (hTV : T*V=V*T) :
    anti (1+T) (1+V+L-T*V) =
      (2:ℂ) • (1+T+V-s • V+L) + anti T L := by
  have hTTV : T*(T*V) = s • V := by rw [←mul_assoc,hT,Matrix.smul_mul,one_mul]
  have hTVT : T*V*T = s • V := by rw [hTV,mul_assoc,hT,Matrix.mul_smul,mul_one]
  simp only [anti,add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one, hTTV,hTVT]
  rw [hTV]
  module

theorem anti_right_main (R L : M) :
    anti (1+R) (1+L) = (2:ℂ) • (1+R+L) + anti R L := by
  simp only [anti,add_mul,mul_add,one_mul,mul_one]
  module

end ThreeWeightProof
