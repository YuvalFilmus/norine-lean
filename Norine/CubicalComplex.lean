import Norine.CubicalBoundary

/-! # The augmented involutive boundary-cube complex -/

namespace Norine

theorem boundaryCubeAugmentation_boundary (K : ℕ) (z : BoundaryCubeChain K 1) :
    boundaryCubeAugmentation K (boundaryCubeBoundary K 0 z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, ih, add_zero, boundaryCubeBoundary_single_smul, map_smul]
      apply (smul_eq_zero).2
      right
      rw [BoundaryCubeCell.boundaryChain_eq_sum_bool, map_sum]
      simp_rw [map_sum, boundaryCubeAugmentation_single]
      simp
      right
      decide

theorem BoundaryCubeCell.antipode_fixed {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) (i : Fin K)
    (hi : i ∈ F.face.freeCoords) (b : Bool) :
    (F.fixed i hi b).antipode =
      F.antipode.fixed i (by
        change i ∈ F.face.antipode.freeCoords
        rw [CubeFace.freeCoords_antipode]
        exact hi) (!b) := by
  apply BoundaryCubeCell.ext
  funext k
  by_cases hki : k = i
  · subst k
    simp [BoundaryCubeCell.antipode, BoundaryCubeCell.fixed, CubeFace.antipode, CubeFace.fix]
  · simp [BoundaryCubeCell.antipode, BoundaryCubeCell.fixed, CubeFace.antipode,
      CubeFace.fix, hki]

theorem boundaryCubeBoundary_antipode (K j : ℕ)
    (z : BoundaryCubeChain K (j + 1)) :
    boundaryCubeBoundary K j (boundaryCubeAntipode K (j + 1) z) =
      boundaryCubeAntipode K j (boundaryCubeBoundary K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [boundaryCubeAntipode_single, boundaryCubeBoundary_single_smul,
        boundaryCubeBoundary_single_smul, map_smul]
      congr 1
      rw [BoundaryCubeCell.boundaryChain_eq_sum_bool,
        BoundaryCubeCell.boundaryChain_eq_sum_bool, map_sum]
      simp_rw [map_sum, boundaryCubeAntipode_single,
        BoundaryCubeCell.antipode_fixed]
      let e : {i // i ∈ F.face.antipode.freeCoords} ≃
          {i // i ∈ F.face.freeCoords} := Equiv.setCongr (by
        ext i
        simp [CubeFace.freeCoords_antipode])
      apply Fintype.sum_equiv e
      intro i
      rw [Fintype.sum_bool, Fintype.sum_bool]
      have hei : (e i).1 ∈ F.antipode.face.freeCoords := by
        change (e i).1 ∈ F.face.antipode.freeCoords
        simpa only [CubeFace.freeCoords_antipode] using (e i).2
      have hfalse : F.antipode.fixed i.1 i.2 false =
          F.antipode.fixed (e i).1 hei false := by
        apply BoundaryCubeCell.ext
        rfl
      have htrue : F.antipode.fixed i.1 i.2 true =
          F.antipode.fixed (e i).1 hei true := by
        apply BoundaryCubeCell.ext
        rfl
      rw [hfalse, htrue]
      trans Finsupp.single (F.antipode.fixed (e i).1 hei false) 1 +
          Finsupp.single (F.antipode.fixed (e i).1 hei true) 1
      · exact add_comm _ _
      · congr 1 <;> apply BoundaryCubeCell.ext <;> rfl

noncomputable def boundaryCubeComplex (K : ℕ) : AugmentedChainComplex where
  V j := BoundaryCubeChain K j
  boundary j := boundaryCubeBoundary K j
  boundary_boundary j := boundaryCubeBoundary_boundary K j
  augmentation := boundaryCubeAugmentation K
  augmentation_boundary := boundaryCubeAugmentation_boundary K

noncomputable def boundaryCubeComplexInvolution (K : ℕ) :
    (boundaryCubeComplex K).Involution where
  map j := boundaryCubeAntipode K j
  involutive j := boundaryCubeAntipode_involutive K j
  boundary_commute j := boundaryCubeBoundary_antipode K j
  augmentation_invariant := boundaryCubeAugmentation_antipode K

end Norine
