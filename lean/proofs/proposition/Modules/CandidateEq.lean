import Candidate

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem anti_smul_left (A B : M) (c : ℂ) : anti (c • A) B = c • anti A B := by
  rw [anti_symm, anti_smul, anti_symm B A]

noncomputable def candidateJam (r1 r2 r3 l1 l2 l3 v1 v2 v3 : ℝ) : M :=
  (1/2:ℂ) • (1 + tensor 1 (spin v1 v2 v3) + corr l1 l2 l3 -
    tensor (spin (l1*r1) (l2*r2) (l3*r3)) 1 * tensor 1 (spin v1 v2 v3))

theorem spin_relation (r1 r2 r3 l1 l2 l3 v1 v2 v3 S : ℝ)
    (h1 : (1-S)*v1=(1-l1^2)*r1)
    (h2 : (1-S)*v2=(1-l2^2)*r2)
    (h3 : (1-S)*v3=(1-l3^2)*r3) :
    spin v1 v2 v3 - (S:ℂ) • spin v1 v2 v3 +
      spin (l1*(l1*r1)) (l2*(l2*r2)) (l3*(l3*r3)) = spin r1 r2 r3 := by
  have e1 : v1-S*v1+l1*(l1*r1)=r1 := by linear_combination h1
  have e2 : v2-S*v2+l2*(l2*r2)=r2 := by linear_combination h2
  have e3 : v3-S*v3+l3*(l3*r3)=r3 := by linear_combination h3
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin,Complex.mul_re,Complex.mul_im] <;>
    linarith only [e1,e2,e3]

theorem candidate_equation (r1 r2 r3 l1 l2 l3 v1 v2 v3 : ℝ)
    (hv1 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v1=(1-l1^2)*r1)
    (hv2 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v2=(1-l2^2)*r2)
    (hv3 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v3=(1-l3^2)*r3) :
    anti (tensor (bloch (l1*r1) (l2*r2) (l3*r3)) 1)
      (candidateJam r1 r2 r3 l1 l2 l3 v1 v2 v3) =
    anti (tensor 1 (bloch r1 r2 r3)) (diagonalJam l1 l2 l3) := by
  let T := tensor (spin (l1*r1) (l2*r2) (l3*r3)) 1
  let V := tensor 1 (spin v1 v2 v3)
  let R := tensor 1 (spin r1 r2 r3)
  let L := corr l1 l2 l3
  let S := (l1*r1)^2+(l2*r2)^2+(l3*r3)^2
  have hT : T*T=(S:ℂ) • (1:M) := tensor_spin_square _ _ _
  have hTV : T*V=V*T := cross_commute _ _
  have hleft : anti T L=(2:ℂ) • tensor 1 (spin (l1*(l1*r1)) (l2*(l2*r2)) (l3*(l3*r3))) := anti_left_corr _ _ _ _ _ _
  have hright : anti R L=(2:ℂ) • T := anti_right_corr _ _ _ _ _ _
  have hV : V-(S:ℂ) • V+tensor 1 (spin (l1*(l1*r1)) (l2*(l2*r2)) (l3*(l3*r3)))=R := by
    have e := congrArg (tensor (1:Q)) (spin_relation r1 r2 r3 l1 l2 l3 v1 v2 v3 S hv1 hv2 hv3)
    change tensor 1 (_ + _) = _ at e
    rw [tensor_add_right, sub_eq_add_neg, tensor_add_right, ← neg_one_smul ℂ ((S:ℂ) • spin v1 v2 v3),
      tensor_smul_right, tensor_smul_right] at e
    simpa [V,R,sub_eq_add_neg] using e
  rw [left_bloch,right_bloch,diagonal_form,candidateJam]
  change anti ((1/2:ℂ) • (1+T)) ((1/2:ℂ) • (1+V+L-T*V)) =
    anti ((1/2:ℂ) • (1+R)) ((1/2:ℂ) • (1+L))
  rw [anti_smul_left,anti_smul,anti_smul_left,anti_smul,anti_left_main T V L (S:ℂ) hT hTV,
    anti_right_main R L,hleft,hright]
  have he : 1+T+V-(S:ℂ) • V+L + tensor 1 (spin (l1*(l1*r1)) (l2*(l2*r2)) (l3*(l3*r3))) =
      1+R+L+T := by
    rw [←hV]
    abel
  rw [←smul_add,←smul_add,he]

end ThreeWeightProof
