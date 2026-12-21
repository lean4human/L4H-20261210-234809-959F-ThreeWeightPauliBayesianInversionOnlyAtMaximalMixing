import Negativity
import ShiftJam
import Shuffle

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace ThreeWeightProof

theorem unique_zero_weight (p : Fin 4 → ℝ)
    (hc : (Finset.univ.filter fun μ => p μ ≠ 0).card=3) :
    ∃ i : Fin 4, p i=0 ∧ ∀ j, j≠i → p j≠0 := by
  classical
  have hz : ∃ i : Fin 4, p i=0 := by
    by_contra! h
    have hf : Finset.univ.filter (fun μ : Fin 4 => p μ≠0) = Finset.univ := by
      ext μ
      simp [h μ]
    rw [hf] at hc
    norm_num at hc
  obtain ⟨i,hi⟩ := hz
  refine ⟨i,hi,?_⟩
  have hs : Finset.univ.filter (fun μ : Fin 4 => p μ≠0) ⊆ Finset.univ.erase i := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hn : j≠i := by intro e; subst j; exact hj' hi
    simp [hn]
  have he : Finset.univ.filter (fun μ : Fin 4 => p μ≠0) = Finset.univ.erase i := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [hc, Finset.card_erase_of_mem (Finset.mem_univ i)]
    norm_num
  intro j hj
  have hj' : j∈Finset.univ.filter (fun μ : Fin 4 => p μ≠0) := by rw [he]; simp [hj]
  exact (Finset.mem_filter.mp hj').2

theorem nonzero_radius (r1 r2 r3 : ℝ)
    (h : bloch r1 r2 r3 ≠ (1/2:ℂ) • (1:Q)) :
    r1^2+r2^2+r3^2≠0 := by
  intro e
  have x : r1=0 := by nlinarith [sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
  have y : r2=0 := by nlinarith [sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
  have z : r3=0 := by nlinarith [sq_nonneg r1,sq_nonneg r2,sq_nonneg r3]
  apply h
  rw [x,y,z]
  simp [bloch,spin]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem necessary (p : Fin 4 → ℝ) (hp0 : ∀ μ, 0≤p μ)
    (hp : ∑ μ, p μ=1)
    (hc : (Finset.univ.filter fun μ => p μ≠0).card=3)
    (ρ : Q) (hρ : threeWeightDensity ρ) (F : ThreeWeightQubitMap)
    (hF : threeWeightBayesianInverse (P p) (P p) F ρ) :
    ρ=(1/2:ℂ) • (1:Q) := by
  obtain ⟨r1,r2,r3,rfl,hR⟩ := density_coordinates ρ hρ
  by_contra hne
  have hn := nonzero_radius r1 r2 r3 hne
  obtain ⟨i,hi,hu⟩ := unique_zero_weight p hc
  let q := shift p i
  have hq : ∑ j, q j=1 := (shift_sum p i).trans hp
  have hq0 : q 0=0 := by dsimp [q,shift]; rwa [perm_zero]
  have hqpos (j : Fin 4) (hj : j≠0) : 0<q j := by
    have he : perm i j≠i := by
      intro h
      have h' := congrArg (perm i) h
      rw [perm_invol,perm_self] at h'
      exact hj h'
    exact lt_of_le_of_ne (hp0 (perm i j)) (Ne.symm (hu _ he))
  have hq1 := hqpos 1 (by decide)
  have hq2 := hqpos 2 (by decide)
  have hq3 := hqpos 3 (by decide)
  have hsum : q 1+q 2+q 3=1 := by
    rw [Fin.sum_univ_four,hq0] at hq
    linarith
  have hJ : (shuffle (conjM (tensor (U i) 1) (threeWeightJam F))).PosSemidef := by
    apply shuffle_psd (U i) (threeWeightJam F) (pauli_transpose_herm i)
    rw [shuffle_jam]
    exact hF.1.1
  have eq : anti (tensor (P q (bloch r1 r2 r3)) 1)
      (conjM (tensor (U i) 1) (threeWeightJam F)) =
      anti (tensor 1 (bloch r1 r2 r3)) (threeWeightJam (P q)) :=
    shifted_bayes p i (bloch r1 r2 r3) (threeWeightJam F) hp hF.2
  exact no_jam_zero_weight q hq hq0 ⟨hq1,by linarith⟩ ⟨hq2,by linarith⟩ ⟨hq3,by linarith⟩
    r1 r2 r3 hR hn _ (fun a b c => qReal_nonneg_matrix _ hJ a b c) eq

end ThreeWeightProof
