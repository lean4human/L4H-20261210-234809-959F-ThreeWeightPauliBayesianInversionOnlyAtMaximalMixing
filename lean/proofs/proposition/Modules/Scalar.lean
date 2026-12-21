import Mathlib

namespace ThreeWeightProof

private theorem weight_pos (l : ℝ) (hl : -1 < l ∧ l < 1) : 0 < 1-l^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hl.2) (show 0 < 1+l by linarith only [hl.1])]

private theorem sum_weighted_pos (r1 r2 r3 a1 a2 a3 : ℝ)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hn : r1^2+r2^2+r3^2 ≠ 0) : 0 < a1*r1^2+a2*r2^2+a3*r3^2 := by
  have h1 := mul_nonneg ha1.le (sq_nonneg r1)
  have h2 := mul_nonneg ha2.le (sq_nonneg r2)
  have h3 := mul_nonneg ha3.le (sq_nonneg r3)
  by_contra! h
  have e1 : a1*r1^2 = 0 := by linarith only [h,h1,h2,h3]
  have e2 : a2*r2^2 = 0 := by linarith only [h,h1,h2,h3]
  have e3 : a3*r3^2 = 0 := by linarith only [h,h1,h2,h3]
  rw [(mul_eq_zero.mp e1).resolve_left ha1.ne', (mul_eq_zero.mp e2).resolve_left ha2.ne',
    (mul_eq_zero.mp e3).resolve_left ha3.ne'] at hn
  exact hn (by norm_num)

theorem squared_output_lt_one (r1 r2 r3 l1 l2 l3 : ℝ)
    (hR : r1^2 + r2^2 + r3^2 ≤ 1)
    (hl1 : -1 < l1 ∧ l1 < 1) (hl2 : -1 < l2 ∧ l2 < 1)
    (hl3 : -1 < l3 ∧ l3 < 1) :
    (l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2 < 1 := by
  by_cases hn : r1^2+r2^2+r3^2 = 0
  · have e1 : r1^2 = 0 := by nlinarith only [hn,sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
    have e2 : r2^2 = 0 := by nlinarith only [hn,sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
    have e3 : r3^2 = 0 := by nlinarith only [hn,sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
    have u1 : r1 = 0 := by nlinarith only [e1]
    have u2 : r2 = 0 := by nlinarith only [e2]
    have u3 : r3 = 0 := by nlinarith only [e3]
    simp [u1,u2,u3]
  · have h := sum_weighted_pos r1 r2 r3 (1-l1^2) (1-l2^2) (1-l3^2)
      (weight_pos l1 hl1) (weight_pos l2 hl2) (weight_pos l3 hl3) hn
    nlinarith only [h,hR]

private theorem signed_dot_nonneg (D r l v : ℝ) (hD : 0 < D)
    (hl : -1 < l ∧ l < 1) (hv : D*v=(1-l^2)*r) : 0 ≤ r*v := by
  apply nonneg_of_mul_nonneg_right _ hD
  calc D*(r*v) = r*(D*v) := by ring
    _ = (1-l^2)*r^2 := by rw [hv]; ring
    _ ≥ 0 := mul_nonneg (weight_pos l hl).le (sq_nonneg r)

private theorem scalar_comparison (R S T V W : ℝ) (hs : S < 1) (hr : R ≤ 1)
    (hv : 0 < V) (hw : 0 ≤ V+W) (hplus : 0 < R+S+2*T) :
    (R+S-2)*W/4 - (1+T)*V/2 < 0 := by
  have hbound := mul_nonpos_of_nonpos_of_nonneg (show R+S-2 ≤ 0 by linarith only [hs,hr]) hw
  have hstrict := mul_pos hplus hv
  nlinarith only [hbound,hstrict]

/-- The scalar expression obtained by a real Bell-basis test vector. -/
theorem scalar_negative (r1 r2 r3 l1 l2 l3 v1 v2 v3 : ℝ)
    (hR : r1^2 + r2^2 + r3^2 ≤ 1)
    (hne : r1^2 + r2^2 + r3^2 ≠ 0)
    (hl1 : -1 < l1 ∧ l1 < 1) (hl2 : -1 < l2 ∧ l2 < 1)
    (hl3 : -1 < l3 ∧ l3 < 1)
    (hv1 : (1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v1 = (1-l1^2)*r1)
    (hv2 : (1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v2 = (1-l2^2)*r2)
    (hv3 : (1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v3 = (1-l3^2)*r3) :
    let R := r1^2+r2^2+r3^2
    let S := (l1*r1)^2+(l2*r2)^2+(l3*r3)^2
    let T := l1*r1^2+l2*r2^2+l3*r3^2
    let V := r1*v1+r2*v2+r3*v3
    let W := l1*r1*v1+l2*r2*v2+l3*r3*v3
    (R+S-2)*W/4 - (1+T)*V/2 < 0 := by
  dsimp
  let S := (l1*r1)^2+(l2*r2)^2+(l3*r3)^2
  have hs : S < 1 := squared_output_lt_one r1 r2 r3 l1 l2 l3 hR hl1 hl2 hl3
  have hd : 0 < 1-S := sub_pos.mpr hs
  have h1 := signed_dot_nonneg (1-S) r1 l1 v1 hd hl1 hv1
  have h2 := signed_dot_nonneg (1-S) r2 l2 v2 hd hl2 hv2
  have h3 := signed_dot_nonneg (1-S) r3 l3 v3 hd hl3 hv3
  apply scalar_comparison _ S _ _ _ hs hR
  · have eq : (1-S)*(r1*v1+r2*v2+r3*v3) = (1-l1^2)*r1^2+(1-l2^2)*r2^2+(1-l3^2)*r3^2 := by
      calc (1-S)*(r1*v1+r2*v2+r3*v3) = r1*((1-S)*v1)+r2*((1-S)*v2)+r3*((1-S)*v3) := by ring
        _ = _ := by change r1 * ((1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v1) + r2 * ((1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v2) + r3 * ((1 - ((l1*r1)^2 + (l2*r2)^2 + (l3*r3)^2)) * v3) = _; rw [hv1,hv2,hv3]; ring
    apply pos_of_mul_pos_right _ hd.le
    rw [eq]
    exact sum_weighted_pos r1 r2 r3 (1-l1^2) (1-l2^2) (1-l3^2)
      (weight_pos l1 hl1) (weight_pos l2 hl2) (weight_pos l3 hl3) hne
  · have z1 := mul_nonneg (show 0 ≤ 1+l1 by linarith only [hl1.1]) h1
    have z2 := mul_nonneg (show 0 ≤ 1+l2 by linarith only [hl2.1]) h2
    have z3 := mul_nonneg (show 0 ≤ 1+l3 by linarith only [hl3.1]) h3
    nlinarith only [z1,z2,z3]
  · have e : r1^2+r2^2+r3^2+S+2*(l1*r1^2+l2*r2^2+l3*r3^2) =
        (1+l1)^2*r1^2+(1+l2)^2*r2^2+(1+l3)^2*r3^2 := by dsimp [S]; ring
    rw [e]
    exact sum_weighted_pos r1 r2 r3 ((1+l1)^2) ((1+l2)^2) ((1+l3)^2)
      (sq_pos_of_pos (by linarith only [hl1.1])) (sq_pos_of_pos (by linarith only [hl2.1]))
      (sq_pos_of_pos (by linarith only [hl3.1])) hne

end ThreeWeightProof
