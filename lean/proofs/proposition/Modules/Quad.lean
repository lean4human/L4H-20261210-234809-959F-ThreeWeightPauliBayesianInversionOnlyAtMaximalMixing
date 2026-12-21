import Unique

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

noncomputable def witness (a b c : ℝ) : Q := 1 - (1/2:ℂ) • spin a b c

noncomputable def quad (J : M) (a b c : ℝ) : ℂ :=
  ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2,
    star (witness a b c i.1 i.2) * J (j.2,i.1) (i.2,j.1) * witness a b c j.1 j.2

noncomputable def qReal (J : M) (a b c : ℝ) := (quad J a b c).re

theorem quad_add (J K : M) (a b c : ℝ) :
    quad (J+K) a b c = quad J a b c + quad K a b c := by
  simp [quad, mul_add, add_mul, Finset.sum_add_distrib]

theorem quad_smul (J : M) (a b c : ℝ) (z : ℂ) :
    quad (z • J) a b c = z * quad J a b c := by
  unfold quad
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem qReal_add (J K : M) (a b c : ℝ) :
    qReal (J+K) a b c = qReal J a b c + qReal K a b c := by
  rw [qReal, quad_add, Complex.add_re]
  rfl

theorem qReal_smul (J : M) (a b c z : ℝ) :
    qReal ((z:ℂ) • J) a b c = z * qReal J a b c := by
  rw [qReal, quad_smul, Complex.mul_re]
  simp [qReal]

theorem qReal_sub (J K : M) (a b c : ℝ) :
    qReal (J-K) a b c = qReal J a b c - qReal K a b c := by
  rw [sub_eq_add_neg, qReal_add, ←neg_one_smul ℂ K]
  have h : (-1:ℂ)=((-1:ℝ):ℂ) := by norm_num
  rw [h,qReal_smul]
  ring

theorem qReal_nonneg (F : ThreeWeightQubitMap) (hF : (threeWeightChoi F).PosSemidef)
    (a b c : ℝ) : 0 ≤ qReal (threeWeightJam F) a b c := by
  let w : Fin 2 × Fin 2 → ℂ := fun i => witness a b c i.1 i.2
  have h := hF.dotProduct_mulVec_nonneg w
  have he : star w ⬝ᵥ (threeWeightChoi F *ᵥ w) = quad (threeWeightJam F) a b c := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, quad, w, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases i with ⟨i₁,i₂⟩
    rcases j with ⟨j₁,j₂⟩
    rw [jam_choi]
  rw [he] at h
  exact (Complex.nonneg_iff.mp h).1

theorem q_id (a b c : ℝ) :
    qReal (tensor 1 1) a b c = 2+(a^2+b^2+c^2)/2 := by
  simp [qReal,quad,witness,tensor,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

theorem q_x (a b c : ℝ) :
    qReal (tensor sx sx) a b c = 2+(a^2-b^2-c^2)/2 := by
  simp [qReal,quad,witness,tensor,sx,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

theorem q_y (a b c : ℝ) :
    qReal (tensor sy sy) a b c = 2+(b^2-a^2-c^2)/2 := by
  simp [qReal,quad,witness,tensor,sy,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

theorem q_z (a b c : ℝ) :
    qReal (tensor sz sz) a b c = 2+(c^2-a^2-b^2)/2 := by
  simp [qReal,quad,witness,tensor,sz,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

theorem q_v (a b c v1 v2 v3 : ℝ) :
    qReal (tensor 1 (spin v1 v2 v3)) a b c = -2*(a*v1+b*v2+c*v3) := by
  simp [qReal,quad,witness,tensor,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

theorem q_tv (a b c t1 t2 t3 v1 v2 v3 : ℝ) :
    qReal (tensor (spin t1 t2 t3) (spin v1 v2 v3)) a b c =
      (2-(a^2+b^2+c^2)/2)*(t1*v1+t2*v2+t3*v3) +
      (a*t1+b*t2+c*t3)*(a*v1+b*v2+c*v3) := by
  simp [qReal,quad,witness,tensor,spin,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  ring

end ThreeWeightProof
