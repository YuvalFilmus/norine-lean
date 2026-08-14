import Norine.FullCubeChains

/-! # Boundary identities for the full cubical complex -/

namespace Norine

theorem CubeCell.boundaryChain_eq_sum_bool {K j : ℕ}
    (F : CubeCell K (j + 1)) :
    F.boundaryChain = ∑ i : F.face.freeCoords, ∑ b : Bool,
      Finsupp.single (F.fixed i.1 i.2 b) 1 := by
  rw [CubeCell.boundaryChain]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- The two facets at a coordinate, or zero when that coordinate is not
free.  This nondependent presentation is convenient for splitting prism
boundaries. -/
noncomputable def CubeCell.facetAt {K j : ℕ} (F : CubeCell K (j + 1))
    (i : Fin K) : FullCubeChain K j :=
  if hi : i ∈ F.face.freeCoords then
    Finsupp.single (F.fixed i hi false) 1 +
      Finsupp.single (F.fixed i hi true) 1
  else 0

theorem CubeCell.boundaryChain_eq_sum_facetAt {K j : ℕ}
    (F : CubeCell K (j + 1)) :
    F.boundaryChain = ∑ i : Fin K, F.facetAt i := by
  classical
  rw [CubeCell.boundaryChain]
  calc
    (∑ x : F.face.freeCoords,
        (Finsupp.single (F.fixed x.1 x.2 false) 1 +
          Finsupp.single (F.fixed x.1 x.2 true) 1)) =
        ∑ x : F.face.freeCoords, F.facetAt x.1 := by
          apply Fintype.sum_congr
          intro x
          simp [CubeCell.facetAt, x.2]
    _ = ∑ i ∈ F.face.freeCoords, F.facetAt i :=
      by
        rw [← Finset.attach_eq_univ]
        exact Finset.sum_attach F.face.freeCoords F.facetAt
    _ = ∑ i : Fin K, F.facetAt i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      simp [CubeCell.facetAt, hnot]

structure FullFixPair {K j : ℕ} (F : CubeCell K (j + 2)) where
  first : {i // i ∈ F.face.freeCoords}
  firstValue : Bool
  second : {i // i ∈ (F.fixed first.1 first.2 firstValue).face.freeCoords}
  secondValue : Bool

noncomputable instance {K j : ℕ} (F : CubeCell K (j + 2)) :
    Fintype (FullFixPair F) :=
  Fintype.ofInjective
    (fun p => (p.first.1, p.firstValue, p.second.1, p.secondValue)) (by
      intro p q h
      rcases p with ⟨pfirst, pb, psecond, pc⟩
      rcases q with ⟨qfirst, qb, qsecond, qc⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hfirst, hb, hsecond, hc⟩
      have hfirst' : pfirst = qfirst := Subtype.ext hfirst
      subst qfirst
      subst qb
      subst qc
      have hsecond' : psecond = qsecond := Subtype.ext hsecond
      subst qsecond
      rfl)

namespace FullFixPair

abbrev Nested {K j : ℕ} (F : CubeCell K (j + 2)) :=
  Σ i : {i // i ∈ F.face.freeCoords},
    Σ b : Bool, {k // k ∈ (F.fixed i.1 i.2 b).face.freeCoords} × Bool

def equivNested {K j : ℕ} (F : CubeCell K (j + 2)) :
    FullFixPair F ≃ Nested F where
  toFun p := ⟨p.first, p.firstValue, p.second, p.secondValue⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem second_mem_original {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : p.second.1 ∈ F.face.freeCoords := by
  have h := p.second.2
  change p.second.1 ∈ (F.face.fix p.first.1 p.firstValue).freeCoords at h
  rw [CubeFace.freeCoords_fix F.face p.first.2 p.firstValue] at h
  exact (Finset.mem_erase.mp h).2

theorem second_ne_first {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : p.second.1 ≠ p.first.1 := by
  have h := p.second.2
  change p.second.1 ∈ (F.face.fix p.first.1 p.firstValue).freeCoords at h
  rw [CubeFace.freeCoords_fix F.face p.first.2 p.firstValue] at h
  exact (Finset.mem_erase.mp h).1

def swap {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : FullFixPair F where
  first := ⟨p.second.1, p.second_mem_original⟩
  firstValue := p.secondValue
  second := ⟨p.first.1, by
    change p.first.1 ∈ (F.face.fix p.second.1 p.secondValue).freeCoords
    rw [CubeFace.freeCoords_fix F.face p.second_mem_original p.secondValue]
    exact Finset.mem_erase.mpr ⟨p.second_ne_first.symm, p.first.2⟩⟩
  secondValue := p.firstValue

@[simp] theorem swap_involutive {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : p.swap.swap = p := by
  cases p
  simp [swap]

theorem swap_ne {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : p.swap ≠ p := by
  intro h
  exact p.second_ne_first (congrArg (fun q : FullFixPair F => q.first.1) h)

def result {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : CubeCell K j :=
  (F.fixed p.first.1 p.first.2 p.firstValue).fixed
    p.second.1 p.second.2 p.secondValue

theorem result_swap {K j : ℕ} {F : CubeCell K (j + 2)}
    (p : FullFixPair F) : p.swap.result = p.result := by
  cases p with
  | mk first firstValue second secondValue =>
      cases first with
      | mk i hi =>
        cases second with
        | mk k hk =>
          have hne : k ≠ i :=
            second_ne_first ⟨⟨i, hi⟩, firstValue, ⟨k, hk⟩, secondValue⟩
          simp [result, swap, CubeCell.fixed, CubeFace.fix, Function.update_comm hne]

end FullFixPair

theorem fullCubeBoundary_boundary (K j : ℕ) (z : FullCubeChain K (j + 2)) :
    fullCubeBoundary K j (fullCubeBoundary K (j + 1) z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, ih, add_zero, fullCubeBoundary_single,
        CubeCell.boundaryChain_eq_sum_bool, map_smul, map_sum, Finset.smul_sum]
      simp only [map_sum, fullCubeBoundary_single, one_smul]
      simp_rw [CubeCell.boundaryChain_eq_sum_bool, Finset.smul_sum]
      let g : FullFixPair.Nested F → FullCubeChain K j := fun p =>
        a • Finsupp.single
          ((F.fixed p.1.1 p.1.2 p.2.1).fixed p.2.2.1.1 p.2.2.1.2 p.2.2.2) 1
      have hpair : (∑ p : FullFixPair F, g (FullFixPair.equivNested F p)) = 0 := by
        apply Finset.sum_ninvolution FullFixPair.swap
        · intro p
          rw [show g (FullFixPair.equivNested F p) =
              a • Finsupp.single p.result 1 by rfl,
            show g (FullFixPair.equivNested F p.swap) =
              a • Finsupp.single p.swap.result 1 by rfl,
            p.result_swap]
          ext G
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply]
          split_ifs <;> simp
          fin_cases a <;> rfl
        · intro p hp
          exact p.swap_ne
        · intro p
          simp
        · exact FullFixPair.swap_involutive
      calc
        _ = ∑ p : FullFixPair.Nested F, g p := by
          simp only [FullFixPair.Nested, Fintype.sum_sigma,
            Fintype.sum_prod_type]
          rfl
        _ = ∑ p : FullFixPair F, g (FullFixPair.equivNested F p) :=
          ((FullFixPair.equivNested F).sum_comp g).symm
        _ = 0 := hpair

noncomputable def fullCubeAugmentation (K : ℕ) :
    FullCubeChain K 0 →ₗ[F₂] F₂ :=
  (Finsupp.lsum F₂) (fun _ : CubeCell K 0 => LinearMap.id)

@[simp] theorem fullCubeAugmentation_single (K : ℕ)
    (v : CubeCell K 0) (a : F₂) :
    fullCubeAugmentation K (Finsupp.single v a) = a := by
  simp [fullCubeAugmentation]

theorem fullCubeAugmentation_boundary (K : ℕ) (z : FullCubeChain K 1) :
    fullCubeAugmentation K (fullCubeBoundary K 0 z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, ih, add_zero, fullCubeBoundary_single, map_smul]
      apply (smul_eq_zero).2
      right
      rw [CubeCell.boundaryChain_eq_sum_bool, map_sum]
      simp_rw [map_sum, fullCubeAugmentation_single]
      simp
      right
      decide

noncomputable def fullCubeComplex (K : ℕ) : AugmentedChainComplex where
  V j := FullCubeChain K j
  boundary j := fullCubeBoundary K j
  boundary_boundary j := fullCubeBoundary_boundary K j
  augmentation := fullCubeAugmentation K
  augmentation_boundary := fullCubeAugmentation_boundary K

theorem CubeCell.zero_prefixFixed {K : ℕ} (F : CubeCell K 0) (r : ℕ) :
    F.face.PrefixFixed r := by
  intro k hk
  intro hfree
  have hmem : k ∈ F.face.freeCoords := (CubeFace.mem_freeCoords _ _).mpr hfree
  have hcard : F.face.freeCoords.card = 0 := F.degree
  have hempty : F.face.freeCoords = ∅ := Finset.card_eq_zero.mp hcard
  rw [hempty] at hmem
  exact Finset.notMem_empty k hmem

theorem CubeCell.zero_canConeAt_iff {K : ℕ} (F : CubeCell K 0) (i : Fin K) :
    F.face.CanConeAt i ↔ F.face i = some true := by
  exact and_iff_left fun k hk => F.zero_prefixFixed i.val k hk

/-- The degree-zero part of the tensor contraction identity at one cube
coordinate. -/
theorem cubeCoordinateContraction_zero_identity (K : ℕ) (i : Fin K)
    (F : CubeCell K 0) :
    fullCubeBoundary K 0
        (cubeCoordinateContraction K 0 i (Finsupp.single F 1)) =
      cubePrefixProjection K 0 i.val (Finsupp.single F 1) +
        cubePrefixProjection K 0 (i.val + 1) (Finsupp.single F 1) := by
  classical
  by_cases hi : F.face i = some true
  · have hcone : F.face.CanConeAt i := (F.zero_canConeAt_iff i).mpr hi
    rw [cubeCoordinateContraction_single, dif_pos hcone, one_smul,
      fullCubeBoundary_single, one_smul, CubeCell.boundaryChain_eq_sum_bool]
    have hfree : (F.coneAt i hcone).face.freeCoords = {i} := by
      have hempty : F.face.freeCoords = ∅ := Finset.card_eq_zero.mp F.degree
      simpa [CubeCell.coneAt, hempty] using F.face.freeCoords_coneAt i hcone
    have hi_mem : i ∈ (F.coneAt i hcone).face.freeCoords := by
      rw [hfree]
      simp
    letI : Unique {k // k ∈ (F.coneAt i hcone).face.freeCoords} :=
      { default := ⟨i, hi_mem⟩
        uniq := fun k => by
          apply Subtype.ext
          have hk : (k : Fin K) ∈ ({i} : Finset (Fin K)) := by
            simpa only [hfree] using k.property
          simpa using hk }
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hd :
        (default : {k // k ∈ (F.coneAt i hcone).face.freeCoords}) =
          ⟨i, hi_mem⟩ := Unique.eq_default _
    rw [hd]
    rw [Fintype.sum_bool]
    rw [cubePrefixProjection_single, cubePrefixProjection_single,
      dif_pos (F.zero_prefixFixed i.val), dif_pos (F.zero_prefixFixed (i.val + 1)),
      one_smul, one_smul, F.coneAt_fixed_false i hcone,
      F.coneAt_fixed_true i hcone, add_comm]
  · have hcone : ¬ F.face.CanConeAt i := by
      simpa [F.zero_canConeAt_iff i] using hi
    rw [cubeCoordinateContraction_single, dif_neg hcone, map_zero,
      cubePrefixProjection_single, cubePrefixProjection_single,
      dif_pos (F.zero_prefixFixed i.val), dif_pos (F.zero_prefixFixed (i.val + 1)),
      one_smul, one_smul]
    have hfalse : F.face i = some false := by
      cases h : F.face i with
      | none =>
          exact (F.zero_prefixFixed (i.val + 1) i (by omega) h).elim
      | some b =>
          cases b
          · rfl
          · exact (hi h).elim
    have hproj : F.projectPrefix i.val (F.zero_prefixFixed i.val) =
        F.projectPrefix (i.val + 1) (F.zero_prefixFixed (i.val + 1)) := by
      apply CubeCell.ext
      funext k
      by_cases hki : k = i
      · subst k
        change F.face.projectPrefix i.val i = F.face.projectPrefix (i.val + 1) i
        simp [CubeFace.projectPrefix, hfalse]
      · change F.face.projectPrefix i.val k = F.face.projectPrefix (i.val + 1) k
        simp only [CubeFace.projectPrefix]
        by_cases hk : k.val < i.val
        · have hkplus : k.val < i.val + 1 := by omega
          simp [hk, hkplus]
        · have hk' : ¬ k.val < i.val + 1 := by
            intro h
            have : k.val = i.val := by omega
            exact hki (Fin.ext this)
          simp [hk, hk']
    rw [hproj]
    ext G
    simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> decide

theorem CubeFace.prefixFixed_all_iff_freeCoords_empty {K : ℕ} (F : CubeFace K) :
    F.PrefixFixed K ↔ F.freeCoords = ∅ := by
  constructor
  · intro h
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨i, hi⟩
    exact h i i.isLt ((CubeFace.mem_freeCoords F i).mp hi)
  · intro h i hi hfree
    have hmem : i ∈ F.freeCoords := (CubeFace.mem_freeCoords F i).mpr hfree
    simpa [h] using hmem

theorem cubePrefixProjection_all_positive (K j : ℕ) :
    cubePrefixProjection K (j + 1) K = 0 := by
  ext F G
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply]
  rw [cubePrefixProjection_single]
  split_ifs with hfixed
  · have hempty : F.face.freeCoords = ∅ :=
      (CubeFace.prefixFixed_all_iff_freeCoords_empty F.face).mp hfixed
    have hcard : F.face.freeCoords.card = j + 1 := F.degree
    rw [hempty] at hcard
    simp at hcard
  · rfl

theorem CubeCell.zero_projectPrefix_all {K : ℕ} (F : CubeCell K 0)
    (h : F.face.PrefixFixed K) : F.projectPrefix K h = cubeBaseCell K := by
  apply CubeCell.ext
  funext i
  simp [CubeCell.projectPrefix, CubeFace.projectPrefix, cubeBaseCell,
    CubeFace.base, i.isLt]

theorem cubePrefixProjection_all_zero (K : ℕ) :
    cubePrefixProjection K 0 K = fullCubeProjection K 0 := by
  ext F G
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [cubePrefixProjection_single]
  have hfixed : F.face.PrefixFixed K := F.zero_prefixFixed K
  rw [dif_pos hfixed, one_smul]
  rw [F.zero_projectPrefix_all hfixed]
  simp [fullCubeProjection]

/-- If an earlier free coordinate blocks the `i`th contraction, the two
facets obtained by fixing any one free coordinate have equal contraction
terms and hence cancel over `F₂`. -/
theorem cubeCoordinateContraction_fixed_pair_of_not_prefix
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hprefix : ¬ F.face.PrefixFixed i.val)
    (k : Fin K) (hk : k ∈ F.face.freeCoords) :
    cubeCoordinateContraction K j i
        (Finsupp.single (F.fixed k hk true) 1) +
      cubeCoordinateContraction K j i
        (Finsupp.single (F.fixed k hk false) 1) = 0 := by
  classical
  rw [cubeCoordinateContraction_single, cubeCoordinateContraction_single]
  simp only [one_smul]
  by_cases hki : k < i
  · have hequiv := F.face.canConeAt_fix_bool_iff i k (ne_of_lt hki) true false
    by_cases ht : (F.fixed k hk true).face.CanConeAt i
    · have hf : (F.fixed k hk false).face.CanConeAt i := hequiv.mp ht
      rw [dif_pos ht, dif_pos hf,
        F.coneAt_after_fixed_eq_of_lt i k hk hki ht hf]
      ext G
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
      split_ifs <;> decide
    · have hf : ¬ (F.fixed k hk false).face.CanConeAt i :=
        fun h => ht (hequiv.mpr h)
      rw [dif_neg ht, dif_neg hf, add_zero]
  · simp only [CubeFace.PrefixFixed] at hprefix
    push_neg at hprefix
    obtain ⟨x, hx, hxfree⟩ := hprefix
    have hxk : x ≠ k := by
      intro h
      subst x
      exact hki hx
    have hnone : F.face x = none := by
      exact hxfree
    have hblocked (b : Bool) : ¬ (F.fixed k hk b).face.CanConeAt i := by
      intro hcone
      have hfixed := hcone.2 x hx
      change (F.face.fix k b) x ≠ none at hfixed
      rw [F.face.fix_apply_of_ne hxk b, hnone] at hfixed
      exact hfixed rfl
    rw [dif_neg (hblocked true), dif_neg (hblocked false), add_zero]

theorem CubeFace.not_prefixFixed_succ_of_not_prefixFixed {K : ℕ}
    (F : CubeFace K) (i : Fin K) (h : ¬ F.PrefixFixed i.val) :
    ¬ F.PrefixFixed (i.val + 1) := by
  intro hs
  exact h fun k hk => hs k (by omega)

theorem cubeCoordinateContraction_boundary_of_not_prefix
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hprefix : ¬ F.face.PrefixFixed i.val) :
    cubeCoordinateContraction K j i
      (fullCubeBoundary K j (Finsupp.single F 1)) = 0 := by
  classical
  rw [fullCubeBoundary_single, one_smul, CubeCell.boundaryChain,
    map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [map_add]
  simpa only [add_comm] using
    (cubeCoordinateContraction_fixed_pair_of_not_prefix i F hprefix k.1 k.2)

theorem cubeCoordinateContraction_single_of_not_prefix
    {K j : ℕ} (i : Fin K) (F : CubeCell K j)
    (hprefix : ¬ F.face.PrefixFixed i.val) :
    cubeCoordinateContraction K j i (Finsupp.single F 1) = 0 := by
  rw [cubeCoordinateContraction_single]
  split_ifs with hcone
  · exact (hprefix hcone.prefixFixed).elim
  · rfl

theorem cubeCoordinateContraction_boundary_of_free_coordinate
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hp : F.face.PrefixFixed i.val) (hi : F.face i = none) :
    cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) =
      Finsupp.single (F.projectPrefix i.val hp) 1 := by
  classical
  have himem : i ∈ F.face.freeCoords :=
    (CubeFace.mem_freeCoords F.face i).mpr hi
  rw [fullCubeBoundary_single, one_smul, CubeCell.boundaryChain, map_sum]
  rw [Fintype.sum_eq_single ⟨i, himem⟩]
  · rw [map_add, cubeCoordinateContraction_single,
      cubeCoordinateContraction_single]
    have htrue : (F.fixed i himem true).face.CanConeAt i :=
      (F.face.canConeAt_fix_same_true_iff i).mpr hp
    have hfalse : ¬ (F.fixed i himem false).face.CanConeAt i :=
      F.face.not_canConeAt_fix_same_false i
    rw [dif_neg hfalse, dif_pos htrue, zero_add, one_smul,
      F.coneAt_after_fixed_same_true i himem hp htrue]
  · intro k hne
    rw [map_add, cubeCoordinateContraction_single,
      cubeCoordinateContraction_single]
    have hik : i < k.1 := by
      have hle := hp.le_of_mem_freeCoords k.2
      exact lt_of_le_of_ne hle (fun h => hne (Subtype.ext h.symm))
    have hblocked (b : Bool) : ¬ (F.fixed k.1 k.2 b).face.CanConeAt i := by
      intro hc
      have hh := hc.1
      change (F.face.fix k.1 b) i = some true at hh
      rw [F.face.fix_apply_of_ne (ne_of_lt hik) b, hi] at hh
      exact by contradiction
    rw [dif_neg (hblocked false), dif_neg (hblocked true), add_zero]

theorem cubeCoordinateContraction_boundary_of_false_coordinate
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hp : F.face.PrefixFixed i.val) (hi : F.face i = some false) :
    cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) = 0 := by
  classical
  rw [fullCubeBoundary_single, one_smul, CubeCell.boundaryChain, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [map_add, cubeCoordinateContraction_single,
    cubeCoordinateContraction_single]
  have hik : i < k.1 := by
    have hle := hp.le_of_mem_freeCoords k.2
    exact lt_of_le_of_ne hle fun h => by
      have hki : k.1 = i := h.symm
      have hfree : F.face i = none := by
        simpa [hki] using (CubeFace.mem_freeCoords F.face k.1).mp k.2
      simp [hi] at hfree
  have hblocked (b : Bool) : ¬ (F.fixed k.1 k.2 b).face.CanConeAt i := by
    intro hc
    have hh := hc.1
    change (F.face.fix k.1 b) i = some true at hh
    rw [F.face.fix_apply_of_ne (ne_of_lt hik) b, hi] at hh
    simp at hh
  rw [dif_neg (hblocked false), dif_neg (hblocked true), add_zero]

theorem cubeCoordinateContraction_identity_of_free_coordinate
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hp : F.face.PrefixFixed i.val) (hi : F.face i = none) :
    fullCubeBoundary K (j + 1)
        (cubeCoordinateContraction K (j + 1) i (Finsupp.single F 1)) +
      cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) =
      cubePrefixProjection K (j + 1) i.val (Finsupp.single F 1) +
        cubePrefixProjection K (j + 1) (i.val + 1) (Finsupp.single F 1) := by
  have hnotcone : ¬ F.face.CanConeAt i := fun h => by
    have hh := h.1
    rw [hi] at hh
    contradiction
  have hnotsucc : ¬ F.face.PrefixFixed (i.val + 1) := by
    intro h
    exact h i (by omega) hi
  rw [cubeCoordinateContraction_single, dif_neg hnotcone, map_zero, zero_add,
    cubeCoordinateContraction_boundary_of_free_coordinate i F hp hi,
    cubePrefixProjection_single, cubePrefixProjection_single,
    dif_pos hp, dif_neg hnotsucc, one_smul, add_zero]

theorem cubeCoordinateContraction_identity_of_false_coordinate
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hp : F.face.PrefixFixed i.val) (hi : F.face i = some false) :
    fullCubeBoundary K (j + 1)
        (cubeCoordinateContraction K (j + 1) i (Finsupp.single F 1)) +
      cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) =
      cubePrefixProjection K (j + 1) i.val (Finsupp.single F 1) +
        cubePrefixProjection K (j + 1) (i.val + 1) (Finsupp.single F 1) := by
  have hnotcone : ¬ F.face.CanConeAt i := fun h => by
    have hh := h.1
    rw [hi] at hh
    contradiction
  let hs := hp.succ_of_fixed (by simp [hi])
  rw [cubeCoordinateContraction_single, dif_neg hnotcone, map_zero, zero_add,
    cubeCoordinateContraction_boundary_of_false_coordinate i F hp hi,
    cubePrefixProjection_single, cubePrefixProjection_single,
    dif_pos hp, dif_pos hs, one_smul,
    F.projectPrefix_succ_eq_of_false i hp hi]
  simp only [one_smul]
  have hself (x : FullCubeChain K (j + 1)) : x + x = 0 := by
    have htwo : (1 : F₂) + 1 = 0 := by decide
    calc
      x + x = ((1 : F₂) + 1) • x := by rw [add_smul, one_smul]
      _ = 0 := by rw [htwo, zero_smul]
  exact (hself _).symm

theorem CubeCell.cone_facetAt_same {K j : ℕ} (F : CubeCell K (j + 1))
    (i : Fin K) (hcone : F.face.CanConeAt i) :
    (F.coneAt i hcone).facetAt i =
      Finsupp.single (F.projectPrefix (i.val + 1) hcone.prefixFixed_succ) 1 +
        Finsupp.single (F.projectPrefix i.val hcone.prefixFixed) 1 := by
  classical
  have hi : i ∈ (F.coneAt i hcone).face.freeCoords := by
    rw [CubeCell.coneAt, F.face.freeCoords_coneAt i hcone]
    simp
  rw [CubeCell.facetAt, dif_pos hi,
    F.coneAt_fixed_false i hcone, F.coneAt_fixed_true i hcone]

theorem CubeCell.cone_facetAt_cancel_of_ne {K j : ℕ}
    (F : CubeCell K (j + 1)) (i k : Fin K) (hcone : F.face.CanConeAt i)
    (hki : k ≠ i) :
    (F.coneAt i hcone).facetAt k +
      cubeCoordinateContraction K j i (F.facetAt k) = 0 := by
  classical
  by_cases hk : k ∈ F.face.freeCoords
  · have hik : i < k := by
      have hle := hcone.prefixFixed.le_of_mem_freeCoords hk
      exact lt_of_le_of_ne hle fun h => hki h.symm
    have hkcone : k ∈ (F.coneAt i hcone).face.freeCoords := by
      rw [CubeCell.coneAt, F.face.freeCoords_coneAt i hcone]
      exact Finset.mem_insert_of_mem hk
    have ht : (F.fixed k hk true).face.CanConeAt i :=
      (F.face.canConeAt_fix_of_gt_iff i k hik true).mpr hcone
    have hf : (F.fixed k hk false).face.CanConeAt i :=
      (F.face.canConeAt_fix_of_gt_iff i k hik false).mpr hcone
    rw [CubeCell.facetAt, dif_pos hkcone, CubeCell.facetAt, dif_pos hk,
      map_add, cubeCoordinateContraction_single,
      cubeCoordinateContraction_single, dif_pos hf, dif_pos ht,
      one_smul, F.coneAt_after_fixed_false_eq_of_gt i k hk hik hcone hf,
      F.coneAt_after_fixed_eq_of_gt i k hk hik hcone ht]
    simp only [one_smul]
    ext G
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
    split_ifs <;> decide
  · have hkcone : k ∉ (F.coneAt i hcone).face.freeCoords := by
      rw [CubeCell.coneAt, F.face.freeCoords_coneAt i hcone]
      simp [hki, hk]
    rw [CubeCell.facetAt, dif_neg hkcone, CubeCell.facetAt, dif_neg hk,
      map_zero, add_zero]

theorem cubeCoordinateContraction_identity_of_true_coordinate
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1))
    (hcone : F.face.CanConeAt i) :
    fullCubeBoundary K (j + 1)
        (cubeCoordinateContraction K (j + 1) i (Finsupp.single F 1)) +
      cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) =
      cubePrefixProjection K (j + 1) i.val (Finsupp.single F 1) +
        cubePrefixProjection K (j + 1) (i.val + 1) (Finsupp.single F 1) := by
  classical
  rw [cubeCoordinateContraction_single, dif_pos hcone, one_smul,
    fullCubeBoundary_single, one_smul,
    CubeCell.boundaryChain_eq_sum_facetAt,
    fullCubeBoundary_single, one_smul,
    CubeCell.boundaryChain_eq_sum_facetAt, map_sum,
    cubePrefixProjection_single, cubePrefixProjection_single,
    dif_pos hcone.prefixFixed, dif_pos hcone.prefixFixed_succ,
    one_smul, one_smul, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · have hinot : i ∉ F.face.freeCoords := by
      simp [CubeFace.mem_freeCoords, hcone.1]
    rw [F.cone_facetAt_same i hcone, CubeCell.facetAt, dif_neg hinot,
      map_zero, add_zero]
    exact add_comm _ _
  · intro k hk hki
    exact F.cone_facetAt_cancel_of_ne i k hcone hki
  · simp

/-- The local tensor identity `d h_i + h_i d = P_i + P_{i+1}` on a cube
cell of positive degree. -/
theorem cubeCoordinateContraction_identity_single
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1)) :
    fullCubeBoundary K (j + 1)
        (cubeCoordinateContraction K (j + 1) i (Finsupp.single F 1)) +
      cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F 1)) =
      cubePrefixProjection K (j + 1) i.val (Finsupp.single F 1) +
        cubePrefixProjection K (j + 1) (i.val + 1) (Finsupp.single F 1) := by
  classical
  by_cases hp : F.face.PrefixFixed i.val
  · cases hi : F.face i with
    | none => exact cubeCoordinateContraction_identity_of_free_coordinate i F hp hi
    | some b =>
        cases b
        · exact cubeCoordinateContraction_identity_of_false_coordinate i F hp hi
        · have hcone : F.face.CanConeAt i := ⟨hi, fun k hk => hp k hk⟩
          exact cubeCoordinateContraction_identity_of_true_coordinate i F hcone
  · have hps : ¬ F.face.PrefixFixed (i.val + 1) :=
      F.face.not_prefixFixed_succ_of_not_prefixFixed i hp
    rw [cubeCoordinateContraction_single_of_not_prefix i F hp, map_zero,
      zero_add, cubeCoordinateContraction_boundary_of_not_prefix i F hp,
      cubePrefixProjection_single, cubePrefixProjection_single,
      dif_neg hp, dif_neg hps, add_zero]

theorem cubeCoordinateContraction_identity_single_smul
    {K j : ℕ} (i : Fin K) (F : CubeCell K (j + 1)) (a : F₂) :
    fullCubeBoundary K (j + 1)
        (cubeCoordinateContraction K (j + 1) i (Finsupp.single F a)) +
      cubeCoordinateContraction K j i
        (fullCubeBoundary K j (Finsupp.single F a)) =
      cubePrefixProjection K (j + 1) i.val (Finsupp.single F a) +
        cubePrefixProjection K (j + 1) (i.val + 1) (Finsupp.single F a) := by
  fin_cases a
  · simp
  · simpa using cubeCoordinateContraction_identity_single i F

theorem cubeCoordinateContraction_identity
    (K j : ℕ) (i : Fin K) (z : FullCubeChain K (j + 1)) :
    fullCubeBoundary K (j + 1) (cubeCoordinateContraction K (j + 1) i z) +
      cubeCoordinateContraction K j i (fullCubeBoundary K j z) =
      cubePrefixProjection K (j + 1) i.val z +
        cubePrefixProjection K (j + 1) (i.val + 1) z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add]
      calc
        _ = (fullCubeBoundary K (j + 1)
              (cubeCoordinateContraction K (j + 1) i (Finsupp.single F a)) +
            cubeCoordinateContraction K j i
              (fullCubeBoundary K j (Finsupp.single F a))) +
            (fullCubeBoundary K (j + 1)
              (cubeCoordinateContraction K (j + 1) i z) +
            cubeCoordinateContraction K j i (fullCubeBoundary K j z)) := by abel
        _ = _ := by rw [cubeCoordinateContraction_identity_single_smul, ih]; abel

/-- Sum of all coordinate contractions, i.e. the standard tensor-product
contraction of the cube to its all-false vertex. -/
noncomputable def cubeTensorContraction (K j : ℕ) :
    FullCubeChain K j →ₗ[F₂] FullCubeChain K (j + 1) :=
  ∑ i : Fin K, cubeCoordinateContraction K j i

theorem adjacent_sum_charTwo {M : Type*} [AddCommMonoid M]
    (hself : ∀ x : M, x + x = 0) (K : ℕ) (P : ℕ → M) :
    (∑ i : Fin K, (P i.val + P (i.val + 1))) = P 0 + P K := by
  induction K generalizing P with
  | zero => simpa using (hself (P 0)).symm
  | succ K ih =>
      rw [Fin.sum_univ_succ]
      have htail := ih (fun r => P (r + 1))
      have htail' : (∑ i : Fin K, (P i.succ.val + P (i.succ.val + 1))) =
          P 1 + P (K + 1) := by
        simpa [Nat.add_assoc] using htail
      rw [htail']
      have hcancel := hself (P 1)
      calc
        (P 0 + P 1) + (P 1 + P (K + 1)) =
            P 0 + (P 1 + P 1) + P (K + 1) := by abel
        _ = P 0 + P (K + 1) := by rw [hcancel, add_zero]

set_option maxHeartbeats 800000 in
theorem cubeTensorContraction_identity (K j : ℕ)
    (z : FullCubeChain K (j + 1)) :
    fullCubeBoundary K (j + 1) (cubeTensorContraction K (j + 1) z) +
      cubeTensorContraction K j (fullCubeBoundary K j z) =
      cubePrefixProjection K (j + 1) 0 z +
        cubePrefixProjection K (j + 1) K z := by
  classical
  simp only [cubeTensorContraction, LinearMap.sum_apply, map_sum,
    ← Finset.sum_add_distrib]
  calc
    (∑ i : Fin K,
        (fullCubeBoundary K (j + 1) (cubeCoordinateContraction K (j + 1) i z) +
          cubeCoordinateContraction K j i (fullCubeBoundary K j z))) =
        ∑ i : Fin K,
          (cubePrefixProjection K (j + 1) i.val z +
            cubePrefixProjection K (j + 1) (i.val + 1) z) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact cubeCoordinateContraction_identity K j i z
    _ = _ := by
      have hself (x : FullCubeChain K (j + 1)) : x + x = 0 := by
        have htwo : (1 : F₂) + 1 = 0 := by decide
        calc
          x + x = ((1 : F₂) + 1) • x := by rw [add_smul, one_smul]
          _ = 0 := by rw [htwo, zero_smul]
      exact adjacent_sum_charTwo (M := FullCubeChain K (j + 1)) hself K
        (fun r => cubePrefixProjection K (j + 1) r z)

theorem fullCube_exact_positive (K j : ℕ) (z : FullCubeChain K (j + 1))
    (hz : fullCubeBoundary K j z = 0) :
    ∃ y : FullCubeChain K (j + 2), fullCubeBoundary K (j + 1) y = z := by
  refine ⟨cubeTensorContraction K (j + 1) z, ?_⟩
  have h := cubeTensorContraction_identity K j z
  rw [hz, map_zero, add_zero, cubePrefixProjection_zero,
    LinearMap.id_apply, cubePrefixProjection_all_positive, LinearMap.zero_apply,
    add_zero] at h
  exact h

theorem cubeCoordinateContraction_zero_identity_smul (K : ℕ) (i : Fin K)
    (F : CubeCell K 0) (a : F₂) :
    fullCubeBoundary K 0
        (cubeCoordinateContraction K 0 i (Finsupp.single F a)) =
      cubePrefixProjection K 0 i.val (Finsupp.single F a) +
        cubePrefixProjection K 0 (i.val + 1) (Finsupp.single F a) := by
  fin_cases a
  · simp
  · simpa using cubeCoordinateContraction_zero_identity K i F

theorem cubeCoordinateContraction_zero_identity_chain (K : ℕ) (i : Fin K)
    (z : FullCubeChain K 0) :
    fullCubeBoundary K 0 (cubeCoordinateContraction K 0 i z) =
      cubePrefixProjection K 0 i.val z +
        cubePrefixProjection K 0 (i.val + 1) z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add, ih]
      rw [cubeCoordinateContraction_zero_identity_smul]
      abel

set_option maxHeartbeats 800000 in
theorem cubeTensorContraction_zero_identity (K : ℕ) (z : FullCubeChain K 0) :
    fullCubeBoundary K 0 (cubeTensorContraction K 0 z) =
      cubePrefixProjection K 0 0 z + cubePrefixProjection K 0 K z := by
  classical
  simp only [cubeTensorContraction, LinearMap.sum_apply, map_sum]
  calc
    (∑ i : Fin K,
        fullCubeBoundary K 0 (cubeCoordinateContraction K 0 i z)) =
        ∑ i : Fin K,
          (cubePrefixProjection K 0 i.val z +
            cubePrefixProjection K 0 (i.val + 1) z) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact cubeCoordinateContraction_zero_identity_chain K i z
    _ = _ := by
      have hself (x : FullCubeChain K 0) : x + x = 0 := by
        have htwo : (1 : F₂) + 1 = 0 := by decide
        calc
          x + x = ((1 : F₂) + 1) • x := by rw [add_smul, one_smul]
          _ = 0 := by rw [htwo, zero_smul]
      exact adjacent_sum_charTwo (M := FullCubeChain K 0) hself K
        (fun r => cubePrefixProjection K 0 r z)

theorem fullCubeProjection_zero_eq_augmentation (K : ℕ)
    (z : FullCubeChain K 0) :
    fullCubeProjection K 0 z =
      Finsupp.single (cubeBaseCell K) (fullCubeAugmentation K z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp [fullCubeProjection]
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, ih]
      simp [fullCubeProjection, fullCubeAugmentation]

theorem fullCube_exact_zero (K : ℕ) (z : FullCubeChain K 0)
    (hz : fullCubeAugmentation K z = 0) :
    ∃ y : FullCubeChain K 1, fullCubeBoundary K 0 y = z := by
  refine ⟨cubeTensorContraction K 0 z, ?_⟩
  rw [cubeTensorContraction_zero_identity, cubePrefixProjection_zero,
    LinearMap.id_apply, cubePrefixProjection_all_zero,
    fullCubeProjection_zero_eq_augmentation, hz]
  simp

end Norine
