import Channel

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem jam_apply (F : ThreeWeightQubitMap) (i a j b : Fin 2) :
    threeWeightJam F (i,a) (j,b) = F (Matrix.single j i 1) a b := by
  fin_cases i <;> fin_cases j <;> simp [threeWeightJam]

theorem jam_choi (F : ThreeWeightQubitMap) (a i b j : Fin 2) :
    threeWeightChoi F (a,i) (b,j) = threeWeightJam F (j,a) (i,b) := by
  rw [jam_apply]
  rfl

private theorem channel_jam_block (p : Fin 4 → ℝ) (hp : ∑ μ, p μ = 1) (i j : Fin 2) :
    P p (Matrix.single j i 1) =
      fun a b => diagonalJam (2*(p 0+p 1)-1) (2*(p 0+p 2)-1) (2*(p 0+p 3)-1) (i,a) (j,b) := by
  have he : p 3 = 1-p 0-p 1-p 2 := by
    rw [Fin.sum_univ_four] at hp
    linarith
  rw [channel_apply]
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;>
    simp [-Matrix.cons_mul, diagonalJam, tensor, sx, sy, sz, spin,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Complex.mul_re, Complex.mul_im] <;>
    (try rw [he]) <;> ring

theorem channel_jam (p : Fin 4 → ℝ) (hp : ∑ μ, p μ = 1) :
    threeWeightJam (P p) =
      diagonalJam (2*(p 0+p 1)-1) (2*(p 0+p 2)-1) (2*(p 0+p 3)-1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [jam_apply, channel_jam_block p hp]

end ThreeWeightProof
