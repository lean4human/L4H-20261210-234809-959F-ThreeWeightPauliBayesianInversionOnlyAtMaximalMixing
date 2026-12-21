import CandidateEq

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem anti_difference (T A B : M) :
    anti T (A-B) = anti T A-anti T B := by
  simp only [anti,mul_sub,sub_mul]
  abel

theorem anti_kernel_zero (T D : M) (s : ℂ) (hs : s ≠ 1)
    (hT : T*T=s • (1:M)) (h : anti (1+T) D = 0) : D = 0 := by
  have e : T*D+D*T=(-2:ℂ) • D := by
    calc
      T*D+D*T = anti (1+T) D - (2:ℂ) • D := by
        simp only [anti,add_mul,mul_add,one_mul,mul_one]
        module
      _ = _ := by rw [h,zero_sub,neg_smul]
  have hL : s • D + T*D*T = (-2:ℂ) • (T*D) := by
    have h' := congrArg (fun X : M => T*X) e
    simpa only [mul_add,←mul_assoc,hT,Matrix.smul_mul,one_mul,Matrix.mul_smul] using h'
  have hR : T*D*T + s • D = (-2:ℂ) • (D*T) := by
    have h' := congrArg (fun X : M => X*T) e
    simp only [add_mul, Matrix.smul_mul] at h'
    rw [mul_assoc D T T,hT,Matrix.mul_smul,mul_one] at h'
    exact h'
  have equal : (-2:ℂ) • (T*D) = (-2:ℂ) • (D*T) :=
    hL.symm.trans ((add_comm _ _).trans hR)
  have commute : T*D = D*T := by
    have hh := congrArg (fun X : M => ((-2:ℂ)⁻¹) • X) equal
    simpa [smul_smul] using hh
  have two : (2:ℂ) • (T*D) = (2:ℂ) • (-D) := by
    rw [←commute] at e
    calc
      (2:ℂ) • (T*D) = T*D+T*D := by module
      _ = (-2:ℂ) • D := e
      _ = (2:ℂ) • (-D) := by module
  have neg : T*D = -D := by
    have hh := congrArg (fun X : M => ((2:ℂ)⁻¹) • X) two
    simpa [smul_smul] using hh
  have scale : s • D = D := by
    calc
      s • D = T*(T*D) := by rw [←mul_assoc,hT,Matrix.smul_mul,one_mul]
      _ = D := by rw [neg,mul_neg,neg,neg_neg]
  have zero : (s-1) • D=0 := by rw [sub_smul,one_smul,scale,sub_self]
  exact (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hs)

theorem anti_uniq (T A B : M) (s : ℂ) (hs : s ≠ 1)
    (hT : T*T=s • (1:M)) (h : anti (1+T) A=anti (1+T) B) : A=B := by
  apply sub_eq_zero.mp
  apply anti_kernel_zero T (A-B) s hs hT
  rw [anti_difference,h,sub_self]

theorem candidate_unique (r1 r2 r3 l1 l2 l3 v1 v2 v3 : ℝ) (J : M)
    (hs : (l1*r1)^2+(l2*r2)^2+(l3*r3)^2 < 1)
    (hv1 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v1=(1-l1^2)*r1)
    (hv2 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v2=(1-l2^2)*r2)
    (hv3 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v3=(1-l3^2)*r3)
    (h : anti (tensor (bloch (l1*r1) (l2*r2) (l3*r3)) 1) J =
      anti (tensor 1 (bloch r1 r2 r3)) (diagonalJam l1 l2 l3)) :
    J = candidateJam r1 r2 r3 l1 l2 l3 v1 v2 v3 := by
  rw [←candidate_equation r1 r2 r3 l1 l2 l3 v1 v2 v3 hv1 hv2 hv3,
    left_bloch,anti_smul_left,anti_smul_left] at h
  have hh := congrArg (fun X : M => (2:ℂ) • X) h
  have eq : anti (1+tensor (spin (l1*r1) (l2*r2) (l3*r3)) 1) J =
      anti (1+tensor (spin (l1*r1) (l2*r2) (l3*r3)) 1) (candidateJam r1 r2 r3 l1 l2 l3 v1 v2 v3) := by
    simpa [smul_smul] using hh
  apply anti_uniq _ _ _ (((l1*r1)^2+(l2*r2)^2+(l3*r3)^2 : ℝ):ℂ) _ (tensor_spin_square _ _ _) eq
  exact_mod_cast hs.ne

end ThreeWeightProof
