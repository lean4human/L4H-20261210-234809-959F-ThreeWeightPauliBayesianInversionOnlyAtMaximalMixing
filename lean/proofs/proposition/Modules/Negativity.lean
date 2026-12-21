import Quad
import Scalar

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem candidate_quad (r1 r2 r3 l1 l2 l3 v1 v2 v3 a b c : ℝ) :
    qReal (candidateJam r1 r2 r3 l1 l2 l3 v1 v2 v3) a b c =
      1+l1+l2+l3 +
      ((1+l1-l2-l3)*a^2+(1+l2-l1-l3)*b^2+(1+l3-l1-l2)*c^2)/4 -
      (a*v1+b*v2+c*v3) -
      (1-(a^2+b^2+c^2)/4)*(l1*r1*v1+l2*r2*v2+l3*r3*v3) -
      (a*(l1*r1)+b*(l2*r2)+c*(l3*r3))*(a*v1+b*v2+c*v3)/2 := by
  rw [candidateJam, show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num, qReal_smul,
    qReal_sub, tensor_mul, mul_one, one_mul, q_tv, qReal_add, qReal_add,
    ←tensor_id, q_id, q_v, corr]
  simp only [qReal_add,qReal_smul,q_x,q_y,q_z]
  ring

theorem candidate_scalar (r1 r2 r3 l1 l2 l3 v1 v2 v3 : ℝ)
    (hl : l1+l2+l3 = -1)
    (hv1 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v1=(1-l1^2)*r1)
    (hv2 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v2=(1-l2^2)*r2)
    (hv3 : (1-((l1*r1)^2+(l2*r2)^2+(l3*r3)^2))*v3=(1-l3^2)*r3) :
    qReal (candidateJam r1 r2 r3 l1 l2 l3 v1 v2 v3)
      (r1-l1*r1) (r2-l2*r2) (r3-l3*r3) =
      (r1^2+r2^2+r3^2+((l1*r1)^2+(l2*r2)^2+(l3*r3)^2)-2) *
        (l1*r1*v1+l2*r2*v2+l3*r3*v3)/4 -
      (1+(l1*r1^2+l2*r2^2+l3*r3^2))*(r1*v1+r2*v2+r3*v3)/2 := by
  rw [candidate_quad]
  linear_combination
    (1 - ((r1-l1*r1)^2+(r2-l2*r2)^2+(r3-l3*r3)^2)/4)*hl -
    (r1-l1*r1)/2*hv1 -
    (r2-l2*r2)/2*hv2 -
    (r3-l3*r3)/2*hv3

theorem no_jam_zero_weight (p : Fin 4 → ℝ) (hp : ∑ μ, p μ=1) (h0 : p 0=0)
    (h1 : 0 < p 1 ∧ p 1 < 1) (h2 : 0 < p 2 ∧ p 2 < 1) (h3 : 0 < p 3 ∧ p 3 < 1)
    (r1 r2 r3 : ℝ) (hR : r1^2+r2^2+r3^2≤1) (hne : r1^2+r2^2+r3^2≠0)
    (J : M) (hJ : ∀ a b c, 0≤qReal J a b c)
    (hEq : anti (tensor (P p (bloch r1 r2 r3)) 1) J =
      anti (tensor 1 (bloch r1 r2 r3)) (threeWeightJam (P p))) : False := by
  let l1 := 2*p 1-1
  let l2 := 2*p 2-1
  let l3 := 2*p 3-1
  let S := (l1*r1)^2+(l2*r2)^2+(l3*r3)^2
  have hl1 : -1<l1 ∧ l1<1 := by dsimp [l1]; constructor <;> linarith [h1.1,h1.2]
  have hl2 : -1<l2 ∧ l2<1 := by dsimp [l2]; constructor <;> linarith [h2.1,h2.2]
  have hl3 : -1<l3 ∧ l3<1 := by dsimp [l3]; constructor <;> linarith [h3.1,h3.2]
  have hl : l1+l2+l3 = -1 := by
    rw [Fin.sum_univ_four,h0] at hp
    dsimp [l1,l2,l3]
    linarith
  have hs : S<1 := squared_output_lt_one r1 r2 r3 l1 l2 l3 hR hl1 hl2 hl3
  let v1 := (1-l1^2)*r1/(1-S)
  let v2 := (1-l2^2)*r2/(1-S)
  let v3 := (1-l3^2)*r3/(1-S)
  have hD : 1-S≠0 := (sub_pos.mpr hs).ne'
  have hv1 : (1-S)*v1=(1-l1^2)*r1 := by dsimp [v1]; field_simp
  have hv2 : (1-S)*v2=(1-l2^2)*r2 := by dsimp [v2]; field_simp
  have hv3 : (1-S)*v3=(1-l3^2)*r3 := by dsimp [v3]; field_simp
  have eq : anti (tensor (bloch (l1*r1) (l2*r2) (l3*r3)) 1) J =
      anti (tensor 1 (bloch r1 r2 r3)) (diagonalJam l1 l2 l3) := by
    have h := hEq
    rw [channel_bloch p hp, channel_jam p hp, h0, zero_add,zero_add,zero_add] at h
    exact h
  have hu := candidate_unique r1 r2 r3 l1 l2 l3 v1 v2 v3 J hs hv1 hv2 hv3 eq
  have hn := hJ (r1-l1*r1) (r2-l2*r2) (r3-l3*r3)
  rw [hu,candidate_scalar r1 r2 r3 l1 l2 l3 v1 v2 v3 hl hv1 hv2 hv3] at hn
  exact (not_lt_of_ge hn) (scalar_negative r1 r2 r3 l1 l2 l3 v1 v2 v3 hR hne hl1 hl2 hl3 hv1 hv2 hv3)

end ThreeWeightProof
