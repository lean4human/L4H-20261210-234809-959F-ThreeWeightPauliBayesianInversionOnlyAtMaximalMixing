import Target

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

abbrev Q := ThreeWeightQubitMatrix
abbrev M := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

noncomputable def spin (x y z : ℝ) : Q :=
  !![(z : ℂ), (x : ℂ) - (y : ℂ) * Complex.I;
     (x : ℂ) + (y : ℂ) * Complex.I, -(z : ℂ)]

noncomputable def bloch (x y z : ℝ) : Q :=
  (1 / 2 : ℂ) • (1 + spin x y z)

theorem spin_square (x y z : ℝ) : spin x y z * spin x y z = ((x^2+y^2+z^2 : ℝ) : ℂ) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [pow_two, Complex.I_mul_I]

theorem bloch_det (x y z : ℝ) : (bloch x y z).det = (((1-(x^2+y^2+z^2))/4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [bloch, spin]
  linear_combination ((y : ℂ)^2/4) * Complex.I_mul_I

theorem density_coordinates (ρ : Q) (h : threeWeightDensity ρ) :
    ∃ x y z : ℝ, ρ = bloch x y z ∧ x^2+y^2+z^2 ≤ 1 := by
  let x := 2 * (ρ 0 1).re
  let y := -2 * (ρ 0 1).im
  let z := 2 * (ρ 0 0).re - 1
  have he := h.1.isHermitian.eq
  have h00 : star (ρ 0 0) = ρ 0 0 := congrArg (fun A : Q => A 0 0) he
  have h11 : star (ρ 1 1) = ρ 1 1 := congrArg (fun A : Q => A 1 1) he
  have h10 : star (ρ 0 1) = ρ 1 0 := congrArg (fun A : Q => A 1 0) he
  have htr : ρ 0 0 + ρ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using h.2
  have hi00 : (ρ 0 0).im = 0 := by
    have hh := congrArg Complex.im h00
    simp at hh
    linarith
  have hi11 : (ρ 1 1).im = 0 := by
    have hh := congrArg Complex.im h11
    simp at hh
    linarith
  have hre := congrArg Complex.re htr
  have hre10 := congrArg Complex.re h10
  have him10 := congrArg Complex.im h10
  simp at hre hre10 him10
  have heq : ρ = bloch x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [bloch,spin,x,y,z,Complex.mul_re,Complex.mul_im, hi00,hi11] <;>
      linarith
  refine ⟨x,y,z,heq,?_⟩
  have hd := h.1.det_nonneg
  rw [heq,bloch_det] at hd
  have hr : 0 ≤ (1-(x^2+y^2+z^2))/4 := by
    simpa only [Complex.ofReal_re] using (Complex.nonneg_iff.mp hd).1
  linarith only [hr]

end ThreeWeightProof
