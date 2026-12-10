import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

abbrev ThreeWeightQubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev ThreeWeightQubitMap := ThreeWeightQubitMatrix →ₗ[ℂ] ThreeWeightQubitMatrix

def threeWeightPauliX : ThreeWeightQubitMatrix := !![0, 1; 1, 0]
def threeWeightPauliZ : ThreeWeightQubitMatrix := !![1, 0; 0, -1]

noncomputable def threeWeightPauliMatrices : Fin 4 → ThreeWeightQubitMatrix :=
  ![1, threeWeightPauliX, Complex.I • (threeWeightPauliX * threeWeightPauliZ),
    threeWeightPauliZ]

noncomputable def threeWeightPauliChannel (p : Fin 4 → ℝ) : ThreeWeightQubitMap where
  toFun A := ∑ μ, (p μ : ℂ) • (threeWeightPauliMatrices μ * A * threeWeightPauliMatrices μ)
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Finset.smul_sum, mul_comm]

noncomputable def threeWeightJam (N : ThreeWeightQubitMap) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i, ∑ j, Matrix.kronecker (Matrix.single i j 1) (N (Matrix.single j i 1))

noncomputable def threeWeightChoi (N : ThreeWeightQubitMap) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun (j₁, i₁) (j₂, i₂) ↦ N (Matrix.single i₁ i₂ 1) j₁ j₂

def threeWeightCPTP (N : ThreeWeightQubitMap) : Prop :=
  (threeWeightChoi N).PosSemidef ∧ ∀ A, Matrix.trace (N A) = Matrix.trace A

def threeWeightDensity (ρ : ThreeWeightQubitMatrix) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

def threeWeightBayesianInverse (E Eadj F : ThreeWeightQubitMap)
    (ρ : ThreeWeightQubitMatrix) : Prop :=
  threeWeightCPTP F ∧
    (Matrix.kronecker (E ρ) 1 * threeWeightJam F + threeWeightJam F * Matrix.kronecker (E ρ) 1 =
      Matrix.kronecker 1 ρ * threeWeightJam Eadj + threeWeightJam Eadj * Matrix.kronecker 1 ρ)

def wishpool_target_prop : Prop :=
  ∀ p : Fin 4 → ℝ, (∀ μ, 0 ≤ p μ) → ∑ μ, p μ = 1 →
    (Finset.univ.filter fun μ => p μ ≠ 0).card = 3 →
      (∀ A B : ThreeWeightQubitMatrix,
        Matrix.trace (Aᴴ * threeWeightPauliChannel p B) =
          Matrix.trace ((threeWeightPauliChannel p A)ᴴ * B)) ∧
      ∀ ρ : ThreeWeightQubitMatrix, threeWeightDensity ρ →
        ((∃ F, threeWeightBayesianInverse
          (threeWeightPauliChannel p) (threeWeightPauliChannel p) F ρ) ↔
          ρ = (1 / 2 : ℂ) • 1)
