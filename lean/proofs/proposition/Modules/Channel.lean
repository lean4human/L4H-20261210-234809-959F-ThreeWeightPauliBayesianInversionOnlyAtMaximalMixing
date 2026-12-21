import Basis

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

noncomputable def P (p : Fin 4 → ℝ) := threeWeightPauliChannel p

noncomputable def sx : Q := spin 1 0 0
noncomputable def sy : Q := spin 0 1 0
noncomputable def sz : Q := spin 0 0 1

theorem pauli_values : threeWeightPauliMatrices = ![1, sx, sy, sz] := by
  funext μ
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [threeWeightPauliMatrices, threeWeightPauliX, threeWeightPauliZ,
      sx, sy, sz, spin, Matrix.mul_apply, Fin.sum_univ_two]

theorem channel_apply (p : Fin 4 → ℝ) (A : Q) :
    P p A = (p 0 : ℂ) • A + (p 1 : ℂ) • (sx * A * sx) +
      (p 2 : ℂ) • (sy * A * sy) + (p 3 : ℂ) • (sz * A * sz) := by
  change ∑ μ, (p μ : ℂ) • (threeWeightPauliMatrices μ * A * threeWeightPauliMatrices μ) = _
  rw [pauli_values, Fin.sum_univ_four]
  simp [add_assoc]

theorem channel_bloch (p : Fin 4 → ℝ) (hp : ∑ μ, p μ = 1) (x y z : ℝ) :
    P p (bloch x y z) =
      bloch ((2*(p 0+p 1)-1)*x) ((2*(p 0+p 2)-1)*y) ((2*(p 0+p 3)-1)*z) := by
  have he : p 3 = 1-p 0-p 1-p 2 := by
    rw [Fin.sum_univ_four] at hp
    linarith
  rw [channel_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Matrix.cons_mul, sx,sy,sz,bloch,spin, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    rw [he] <;> ring

noncomputable def tensor (A B : Q) : M := Matrix.kronecker A B

noncomputable def diagonalJam (l1 l2 l3 : ℝ) : M :=
  (1 / 2 : ℂ) • (tensor 1 1 + (l1 : ℂ) • tensor sx sx +
    (l2 : ℂ) • tensor sy sy + (l3 : ℂ) • tensor sz sz)

end ThreeWeightProof
