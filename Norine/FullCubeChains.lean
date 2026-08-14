import Norine.CubicalBoundary

/-!
# The full cubical chain complex and its contraction

The contraction sends every cube vertex to the all-false vertex.  On a face,
its `i`th prism term is present when coordinate `i` is fixed to `true` and no
earlier coordinate is free.  Earlier fixed coordinates are projected to
`false`, coordinate `i` is freed, and later coordinates are unchanged.
-/

namespace Norine

structure CubeCell (K j : ℕ) where
  face : CubeFace K
  degree : face.dim = j

@[ext] theorem CubeCell.ext {K j : ℕ} {F G : CubeCell K j}
    (h : F.face = G.face) : F = G := by
  cases F
  cases G
  simp_all

noncomputable instance (K j : ℕ) : Fintype (CubeCell K j) :=
  Fintype.ofInjective CubeCell.face (fun _ _ => CubeCell.ext)

noncomputable instance (K j : ℕ) : DecidableEq (CubeCell K j) := Classical.decEq _

abbrev FullCubeChain (K j : ℕ) := CubeCell K j →₀ F₂

def CubeCell.fixed {K j : ℕ} (F : CubeCell K (j + 1))
    (i : Fin K) (hi : i ∈ F.face.freeCoords) (b : Bool) : CubeCell K j where
  face := F.face.fix i b
  degree := by
    have h := F.face.dim_fix hi b
    rw [F.degree] at h
    omega

noncomputable def CubeCell.boundaryChain {K j : ℕ}
    (F : CubeCell K (j + 1)) : FullCubeChain K j :=
  ∑ i : F.face.freeCoords,
    (Finsupp.single (F.fixed i.1 i.2 false) 1 +
      Finsupp.single (F.fixed i.1 i.2 true) 1)

noncomputable def fullCubeBoundary (K j : ℕ) :
    FullCubeChain K (j + 1) →ₗ[F₂] FullCubeChain K j :=
  Finsupp.lift (FullCubeChain K j) F₂ (CubeCell K (j + 1))
    CubeCell.boundaryChain

@[simp] theorem fullCubeBoundary_single {K j : ℕ}
    (F : CubeCell K (j + 1)) (a : F₂) :
    fullCubeBoundary K j (Finsupp.single F a) = a • F.boundaryChain := by
  simp [fullCubeBoundary]

def CubeFace.base (K : ℕ) : CubeFace K := fun _ => some false

@[simp] theorem CubeFace.base_dim (K : ℕ) : (CubeFace.base K).dim = 0 := by
  simp [CubeFace.base, CubeFace.dim, CubeFace.freeCoords]

def cubeBaseCell (K : ℕ) : CubeCell K 0 :=
  ⟨CubeFace.base K, CubeFace.base_dim K⟩

/-- The `i`th tensor-contraction term is enabled precisely when `i` is true
and every earlier coordinate is fixed. -/
def CubeFace.CanConeAt {K : ℕ} (F : CubeFace K) (i : Fin K) : Prop :=
  F i = some true ∧ ∀ k : Fin K, k < i → F k ≠ none

noncomputable def CubeFace.coneIndices {K : ℕ} (F : CubeFace K) : Finset (Fin K) :=
  by
    classical
    exact Finset.univ.filter F.CanConeAt

theorem CubeFace.mem_coneIndices {K : ℕ} (F : CubeFace K) (i : Fin K) :
    i ∈ F.coneIndices ↔ F.CanConeAt i := by
  classical
  simp [CubeFace.coneIndices]

/-- Project all earlier coordinates to false and free coordinate `i`. -/
def CubeFace.coneAt {K : ℕ} (F : CubeFace K) (i : Fin K) : CubeFace K :=
  fun k => if k < i then some false else if k = i then none else F k

@[simp] theorem CubeFace.coneAt_apply_lt {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hki : k < i) : F.coneAt i k = some false := by
  simp [CubeFace.coneAt, hki]

@[simp] theorem CubeFace.coneAt_apply_same {K : ℕ} (F : CubeFace K)
    (i : Fin K) : F.coneAt i i = none := by
  simp [CubeFace.coneAt]

theorem CubeFace.coneAt_apply_gt {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hik : i < k) : F.coneAt i k = F k := by
  simp [CubeFace.coneAt, (not_lt_of_ge hik.le), ne_of_gt hik]

theorem CubeFace.freeCoords_coneAt {K : ℕ} (F : CubeFace K) (i : Fin K)
    (hi : F.CanConeAt i) : (F.coneAt i).freeCoords = insert i F.freeCoords := by
  ext k
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hfixed := hi.2 k hki
    simp [CubeFace.freeCoords, CubeFace.coneAt, hki, hfixed, ne_of_lt hki]
  · simp [CubeFace.freeCoords, CubeFace.coneAt, hi.1]
  · simp [CubeFace.freeCoords, CubeFace.coneAt, not_lt_of_ge hik.le,
      ne_of_gt hik]

theorem CubeFace.dim_coneAt {K : ℕ} (F : CubeFace K) (i : Fin K)
    (hi : F.CanConeAt i) : (F.coneAt i).dim = F.dim + 1 := by
  rw [CubeFace.dim, CubeFace.dim, F.freeCoords_coneAt i hi,
    Finset.card_insert_of_notMem]
  simpa [CubeFace.mem_freeCoords, hi.1]

def CubeCell.coneAt {K j : ℕ} (F : CubeCell K j) (i : Fin K)
    (hi : F.face.CanConeAt i) : CubeCell K (j + 1) where
  face := F.face.coneAt i
  degree := by rw [F.face.dim_coneAt i hi, F.degree]

noncomputable def CubeCell.contractionChain {K j : ℕ} (F : CubeCell K j) :
    FullCubeChain K (j + 1) :=
  ∑ i : F.face.coneIndices,
    Finsupp.single (F.coneAt i.1 ((F.face.mem_coneIndices i.1).mp i.2)) 1

noncomputable def fullCubeContraction (K j : ℕ) :
    FullCubeChain K j →ₗ[F₂] FullCubeChain K (j + 1) :=
  Finsupp.lift (FullCubeChain K (j + 1)) F₂ (CubeCell K j)
    CubeCell.contractionChain

@[simp] theorem fullCubeContraction_single {K j : ℕ}
    (F : CubeCell K j) (a : F₂) :
    fullCubeContraction K j (Finsupp.single F a) = a • F.contractionChain := by
  simp [fullCubeContraction]

/-- Projection to the all-false vertex in degree zero, and zero in positive
degrees. -/
noncomputable def fullCubeProjection (K j : ℕ) :
    FullCubeChain K j →ₗ[F₂] FullCubeChain K j := by
  by_cases hj : j = 0
  · subst j
    exact Finsupp.lift (FullCubeChain K 0) F₂ (CubeCell K 0)
      (fun _ => Finsupp.single (cubeBaseCell K) 1)
  · exact 0

/-! Prefix projections used to prove the contraction identity by telescoping. -/

def CubeFace.PrefixFixed {K : ℕ} (F : CubeFace K) (r : ℕ) : Prop :=
  ∀ k : Fin K, k.val < r → F k ≠ none

noncomputable instance {K : ℕ} (F : CubeFace K) (r : ℕ) :
    Decidable (F.PrefixFixed r) := Classical.propDecidable _

noncomputable instance {K : ℕ} (F : CubeFace K) (i : Fin K) :
    Decidable (F.CanConeAt i) := Classical.propDecidable _

def CubeFace.projectPrefix {K : ℕ} (F : CubeFace K) (r : ℕ) : CubeFace K :=
  fun k => if k.val < r then some false else F k

theorem CubeFace.freeCoords_projectPrefix {K : ℕ} (F : CubeFace K) (r : ℕ)
    (hr : F.PrefixFixed r) : (F.projectPrefix r).freeCoords = F.freeCoords := by
  ext k
  by_cases hk : k.val < r
  · have hfixed := hr k hk
    simp [CubeFace.freeCoords, CubeFace.projectPrefix, hk, hfixed]
  · simp [CubeFace.freeCoords, CubeFace.projectPrefix, hk]

def CubeCell.projectPrefix {K j : ℕ} (F : CubeCell K j) (r : ℕ)
    (hr : F.face.PrefixFixed r) : CubeCell K j where
  face := F.face.projectPrefix r
  degree := by
    rw [CubeFace.dim, F.face.freeCoords_projectPrefix r hr, ← CubeFace.dim, F.degree]

noncomputable def cubePrefixProjection (K j r : ℕ) :
    FullCubeChain K j →ₗ[F₂] FullCubeChain K j :=
  Finsupp.lift (FullCubeChain K j) F₂ (CubeCell K j) fun F => by
    classical
    exact if hr : F.face.PrefixFixed r then
      Finsupp.single (F.projectPrefix r hr) 1 else 0

noncomputable def cubeCoordinateContraction (K j : ℕ) (i : Fin K) :
    FullCubeChain K j →ₗ[F₂] FullCubeChain K (j + 1) :=
  Finsupp.lift (FullCubeChain K (j + 1)) F₂ (CubeCell K j) fun F => by
    classical
    exact if hi : F.face.CanConeAt i then Finsupp.single (F.coneAt i hi) 1 else 0

@[simp] theorem cubePrefixProjection_single {K j r : ℕ} (F : CubeCell K j)
    (a : F₂) : cubePrefixProjection K j r (Finsupp.single F a) =
      if hr : F.face.PrefixFixed r then
        a • Finsupp.single (F.projectPrefix r hr) (1 : F₂)
      else 0 := by
  classical
  simp [cubePrefixProjection]

@[simp] theorem cubeCoordinateContraction_single {K j : ℕ} (i : Fin K)
    (F : CubeCell K j) (a : F₂) :
    cubeCoordinateContraction K j i (Finsupp.single F a) =
      if hi : F.face.CanConeAt i then
        a • Finsupp.single (F.coneAt i hi) (1 : F₂)
      else 0 := by
  classical
  simp [cubeCoordinateContraction]

theorem CubeFace.prefixFixed_zero {K : ℕ} (F : CubeFace K) : F.PrefixFixed 0 := by
  intro k hk
  omega

theorem CubeFace.projectPrefix_zero {K : ℕ} (F : CubeFace K) :
    F.projectPrefix 0 = F := by
  funext k
  simp [CubeFace.projectPrefix]

theorem cubePrefixProjection_zero (K j : ℕ) :
    cubePrefixProjection K j 0 = LinearMap.id := by
  ext F G
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [cubePrefixProjection_single]
  simp only [CubeFace.prefixFixed_zero, dite_true, one_smul, LinearMap.id_apply]
  have hcell : F.projectPrefix 0 (F.face.prefixFixed_zero) = F := by
    apply CubeCell.ext
    exact F.face.projectPrefix_zero
  rw [hcell]

theorem CubeFace.CanConeAt.prefixFixed {K : ℕ} {F : CubeFace K} {i : Fin K}
    (hi : F.CanConeAt i) : F.PrefixFixed i.val := by
  intro k hk
  exact hi.2 k hk

theorem CubeFace.CanConeAt.prefixFixed_succ {K : ℕ} {F : CubeFace K} {i : Fin K}
    (hi : F.CanConeAt i) : F.PrefixFixed (i.val + 1) := by
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [hi.1]
  · apply hi.2 k
    have hle : k.val ≤ i.val := by omega
    exact lt_of_le_of_ne hle (fun h => hki h)

theorem CubeCell.coneAt_fixed_true {K j : ℕ} (F : CubeCell K j) (i : Fin K)
    (hi : F.face.CanConeAt i) :
    (F.coneAt i hi).fixed i (by
      simp [CubeFace.mem_freeCoords, CubeCell.coneAt]) true =
      F.projectPrefix i.val hi.prefixFixed := by
  apply CubeCell.ext
  funext k
  rcases lt_trichotomy k i with hki | rfl | hik
  · change (F.face.coneAt i).fix i true k = F.face.projectPrefix i.val k
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt, hki, ne_of_lt hki]
  · change (F.face.coneAt k).fix k true k = F.face.projectPrefix k.val k
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt, hi.1]
  · change (F.face.coneAt i).fix i true k = F.face.projectPrefix i.val k
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt,
      not_lt_of_ge hik.le, ne_of_gt hik]

theorem CubeCell.coneAt_fixed_false {K j : ℕ} (F : CubeCell K j) (i : Fin K)
    (hi : F.face.CanConeAt i) :
    (F.coneAt i hi).fixed i (by
      simp [CubeFace.mem_freeCoords, CubeCell.coneAt]) false =
      F.projectPrefix (i.val + 1) hi.prefixFixed_succ := by
  apply CubeCell.ext
  funext k
  rcases lt_trichotomy k i with hki | rfl | hik
  · change (F.face.coneAt i).fix i false k =
      F.face.projectPrefix (i.val + 1) k
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt, hki, ne_of_lt hki,
      not_lt_of_ge hki.le]
  · change (F.face.coneAt k).fix k false k =
      F.face.projectPrefix (k.val + 1) k
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt]
  · change (F.face.coneAt i).fix i false k =
      F.face.projectPrefix (i.val + 1) k
    have hnot : ¬ k.val < i.val + 1 := by omega
    simp [CubeFace.fix, CubeFace.projectPrefix, CubeFace.coneAt, hnot,
      not_lt_of_ge hik.le, ne_of_gt hik]

theorem CubeFace.fix_coneAt_of_lt {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hki : k < i) (b : Bool) :
    (F.fix k b).coneAt i = F.coneAt i := by
  funext x
  by_cases hxi : x < i
  · simp [CubeFace.coneAt, hxi]
  · have hxk : x ≠ k := by
      intro hx
      subst x
      exact hxi hki
    simp [CubeFace.coneAt, CubeFace.fix_apply_of_ne F hxk b, hxi]

theorem CubeFace.fix_coneAt_of_gt {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hik : i < k) (b : Bool) :
    (F.fix k b).coneAt i = (F.coneAt i).fix k b := by
  funext x
  by_cases hxk : x = k
  · subst x
    simp [CubeFace.coneAt, CubeFace.fix, not_lt_of_ge hik.le,
      ne_of_gt hik]
  · simp [CubeFace.coneAt, CubeFace.fix, hxk]

theorem CubeFace.canConeAt_fix_same_true_iff {K : ℕ} (F : CubeFace K)
    (i : Fin K) : (F.fix i true).CanConeAt i ↔ F.PrefixFixed i.val := by
  constructor
  · intro h k hk
    have hx := h.2 k hk
    rw [F.fix_apply_of_ne (ne_of_lt hk) true] at hx
    exact hx
  · intro h
    refine ⟨by simp, ?_⟩
    intro k hk
    simpa [CubeFace.fix, ne_of_lt hk] using h k hk

theorem CubeFace.not_canConeAt_fix_same_false {K : ℕ} (F : CubeFace K)
    (i : Fin K) : ¬ (F.fix i false).CanConeAt i := by
  intro h
  simpa [CubeFace.CanConeAt] using h.1

theorem CubeFace.canConeAt_fix_of_gt_iff {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hik : i < k) (b : Bool) :
    (F.fix k b).CanConeAt i ↔ F.CanConeAt i := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hx := h.1
      rw [F.fix_apply_of_ne (ne_of_lt hik) b] at hx
      exact hx
    · intro x hx
      have hxk : x ≠ k := by
        intro heq
        subst x
        exact (not_lt_of_ge hik.le) hx
      simpa [CubeFace.fix, hxk] using h.2 x hx
  · intro h
    refine ⟨?_, ?_⟩
    · rw [F.fix_apply_of_ne (ne_of_lt hik) b]
      exact h.1
    · intro x hx
      have hxk : x ≠ k := by
        intro heq
        subst x
        exact (not_lt_of_ge hik.le) hx
      simpa [CubeFace.fix, hxk] using h.2 x hx

theorem CubeFace.canConeAt_fix_bool_iff {K : ℕ} (F : CubeFace K)
    (i k : Fin K) (hki : k ≠ i) (b c : Bool) :
    (F.fix k b).CanConeAt i ↔ (F.fix k c).CanConeAt i := by
  constructor <;> intro h
  · refine ⟨?_, ?_⟩
    · rw [F.fix_apply_of_ne hki.symm c]
      have hh := h.1
      rw [F.fix_apply_of_ne hki.symm b] at hh
      exact hh
    · intro x hx
      by_cases hxk : x = k
      · subst x
        simp
      · simpa [CubeFace.fix, hxk] using h.2 x hx
  · refine ⟨?_, ?_⟩
    · rw [F.fix_apply_of_ne hki.symm b]
      have hh := h.1
      rw [F.fix_apply_of_ne hki.symm c] at hh
      exact hh
    · intro x hx
      by_cases hxk : x = k
      · subst x
        simp
      · simpa [CubeFace.fix, hxk] using h.2 x hx

theorem CubeCell.coneAt_after_fixed_eq_of_lt {K j : ℕ} (F : CubeCell K (j + 1))
    (i k : Fin K) (hk : k ∈ F.face.freeCoords) (hki : k < i)
    (hb : (F.fixed k hk true).face.CanConeAt i)
    (hc : (F.fixed k hk false).face.CanConeAt i) :
    (F.fixed k hk true).coneAt i hb =
      (F.fixed k hk false).coneAt i hc := by
  apply CubeCell.ext
  change (F.face.fix k true).coneAt i = (F.face.fix k false).coneAt i
  rw [F.face.fix_coneAt_of_lt i k hki true,
    F.face.fix_coneAt_of_lt i k hki false]

theorem CubeFace.PrefixFixed.le_of_mem_freeCoords {K : ℕ} {F : CubeFace K}
    {i k : Fin K} (h : F.PrefixFixed i.val) (hk : k ∈ F.freeCoords) : i ≤ k := by
  by_contra hnot
  have hki : k.val < i.val := by omega
  exact h k hki ((CubeFace.mem_freeCoords F k).mp hk)

theorem CubeCell.coneAt_after_fixed_eq_of_gt {K j : ℕ} (F : CubeCell K (j + 1))
    (i k : Fin K) (hk : k ∈ F.face.freeCoords) (hik : i < k)
    (hcone : F.face.CanConeAt i)
    (hb : (F.fixed k hk true).face.CanConeAt i) :
    (F.fixed k hk true).coneAt i hb =
      (F.coneAt i hcone).fixed k (by
        rw [CubeCell.coneAt, F.face.freeCoords_coneAt i hcone]
        exact Finset.mem_insert_of_mem hk) true := by
  apply CubeCell.ext
  change (F.face.fix k true).coneAt i = (F.face.coneAt i).fix k true
  exact F.face.fix_coneAt_of_gt i k hik true

theorem CubeCell.coneAt_after_fixed_false_eq_of_gt {K j : ℕ}
    (F : CubeCell K (j + 1)) (i k : Fin K) (hk : k ∈ F.face.freeCoords)
    (hik : i < k) (hcone : F.face.CanConeAt i)
    (hb : (F.fixed k hk false).face.CanConeAt i) :
    (F.fixed k hk false).coneAt i hb =
      (F.coneAt i hcone).fixed k (by
        rw [CubeCell.coneAt, F.face.freeCoords_coneAt i hcone]
        exact Finset.mem_insert_of_mem hk) false := by
  apply CubeCell.ext
  change (F.face.fix k false).coneAt i = (F.face.coneAt i).fix k false
  exact F.face.fix_coneAt_of_gt i k hik false

theorem CubeCell.coneAt_after_fixed_same_true {K j : ℕ}
    (F : CubeCell K (j + 1)) (i : Fin K) (hi : i ∈ F.face.freeCoords)
    (hp : F.face.PrefixFixed i.val)
    (hcone : (F.fixed i hi true).face.CanConeAt i) :
    (F.fixed i hi true).coneAt i hcone = F.projectPrefix i.val hp := by
  apply CubeCell.ext
  funext k
  rcases lt_trichotomy k i with hki | rfl | hik
  · change (F.face.fix i true).coneAt i k = F.face.projectPrefix i.val k
    simp [CubeFace.coneAt, CubeFace.projectPrefix, hki]
  · change (F.face.fix k true).coneAt k k = F.face.projectPrefix k.val k
    simp [CubeFace.coneAt, CubeFace.projectPrefix,
      (CubeFace.mem_freeCoords F.face k).mp hi]
  · change (F.face.fix i true).coneAt i k = F.face.projectPrefix i.val k
    rw [CubeFace.coneAt_apply_gt _ _ _ hik]
    simp [CubeFace.projectPrefix, CubeFace.fix, not_lt_of_ge hik.le,
      ne_of_gt hik]

theorem CubeFace.PrefixFixed.succ_of_fixed {K : ℕ} {F : CubeFace K}
    {i : Fin K} (hp : F.PrefixFixed i.val) (hi : F i ≠ none) :
    F.PrefixFixed (i.val + 1) := by
  intro k hk
  by_cases hki : k = i
  · simpa [hki] using hi
  · apply hp k
    have hle : k.val ≤ i.val := by omega
    exact lt_of_le_of_ne hle (fun h => hki (Fin.ext h))

theorem CubeCell.projectPrefix_succ_eq_of_false {K j : ℕ}
    (F : CubeCell K j) (i : Fin K) (hp : F.face.PrefixFixed i.val)
    (hi : F.face i = some false) :
    F.projectPrefix i.val hp =
      F.projectPrefix (i.val + 1) (hp.succ_of_fixed (by simp [hi])) := by
  apply CubeCell.ext
  funext k
  change F.face.projectPrefix i.val k = F.face.projectPrefix (i.val + 1) k
  by_cases hki : k = i
  · subst k
    simp [CubeFace.projectPrefix, hi]
  · by_cases hk : k.val < i.val
    · have hk' : k.val < i.val + 1 := by omega
      simp [CubeFace.projectPrefix, hk, hk']
    · have hk' : ¬ k.val < i.val + 1 := by
        intro h
        have heq : k.val = i.val := by omega
        exact hki (Fin.ext heq)
      simp [CubeFace.projectPrefix, hk, hk']

end Norine
