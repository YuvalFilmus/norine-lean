import Norine.Roots
import Norine.ChainObstruction

/-! # Cellular chains of the cubical boundary -/

namespace Norine

/-- A cubical face: `none` is a free coordinate and `some b` is fixed to `b`. -/
abbrev CubeFace (K : ℕ) := Fin K → Option Bool

def CubeFace.freeCoords {K : ℕ} (F : CubeFace K) : Finset (Fin K) :=
  Finset.univ.filter fun i => F i = none

def CubeFace.dim {K : ℕ} (F : CubeFace K) : ℕ := F.freeCoords.card

/-- Fix one coordinate of a face. -/
def CubeFace.fix {K : ℕ} (F : CubeFace K) (i : Fin K) (b : Bool) : CubeFace K :=
  Function.update F i (some b)

@[simp] theorem CubeFace.fix_apply_same {K : ℕ} (F : CubeFace K) (i : Fin K) (b : Bool) :
    F.fix i b i = some b := by simp [CubeFace.fix]

theorem CubeFace.fix_apply_of_ne {K : ℕ} (F : CubeFace K) {i j : Fin K}
    (h : j ≠ i) (b : Bool) : F.fix i b j = F j := by
  simp [CubeFace.fix, h]

theorem CubeFace.mem_freeCoords {K : ℕ} (F : CubeFace K) (i : Fin K) :
    i ∈ F.freeCoords ↔ F i = none := by simp [CubeFace.freeCoords]

theorem CubeFace.freeCoords_fix {K : ℕ} (F : CubeFace K) {i : Fin K}
    (hi : i ∈ F.freeCoords) (b : Bool) :
    (F.fix i b).freeCoords = F.freeCoords.erase i := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [CubeFace.freeCoords, CubeFace.fix]
  · simp [CubeFace.freeCoords, CubeFace.fix, hji]

theorem CubeFace.dim_fix {K : ℕ} (F : CubeFace K) {i : Fin K}
    (hi : i ∈ F.freeCoords) (b : Bool) :
    (F.fix i b).dim + 1 = F.dim := by
  rw [CubeFace.dim, CubeFace.dim, CubeFace.freeCoords_fix F hi b]
  exact Finset.card_erase_add_one hi

/-- A face lies in the topological boundary iff at least one coordinate is fixed. -/
def CubeFace.IsBoundary {K : ℕ} (F : CubeFace K) : Prop := ∃ i, F i ≠ none

theorem CubeFace.isBoundary_fix {K : ℕ} (F : CubeFace K) (i : Fin K) (b : Bool) :
    (F.fix i b).IsBoundary := ⟨i, by simp⟩

/-- A degree-`j` cell of the cubical boundary. -/
structure BoundaryCubeCell (K j : ℕ) where
  face : CubeFace K
  boundary : face.IsBoundary
  degree : face.dim = j

noncomputable instance (K j : ℕ) : Fintype (BoundaryCubeCell K j) :=
  Fintype.ofInjective BoundaryCubeCell.face (by
    intro F G h
    cases F
    cases G
    simp_all)
noncomputable instance (K j : ℕ) : DecidableEq (BoundaryCubeCell K j) := Classical.decEq _

/-- Mod-2 cellular chains of the cubical boundary. -/
abbrev BoundaryCubeChain (K j : ℕ) := BoundaryCubeCell K j →₀ F₂

def BoundaryCubeCell.fixed {K j : ℕ} (F : BoundaryCubeCell K (j + 1))
    (i : Fin K) (hi : i ∈ F.face.freeCoords) (b : Bool) : BoundaryCubeCell K j where
  face := F.face.fix i b
  boundary := F.face.isBoundary_fix i b
  degree := by
    have h := F.face.dim_fix hi b
    rw [F.degree] at h
    omega

/-- Cellular boundary of one cubical face: fix each free coordinate to both endpoints. -/
noncomputable def BoundaryCubeCell.boundaryChain {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) : BoundaryCubeChain K j :=
  ∑ i : F.face.freeCoords,
    (Finsupp.single (F.fixed i.1 i.2 false) 1 +
      Finsupp.single (F.fixed i.1 i.2 true) 1)

/-- The cellular boundary linear map. -/
noncomputable def boundaryCubeBoundary (K j : ℕ) :
    BoundaryCubeChain K (j + 1) →ₗ[F₂] BoundaryCubeChain K j :=
  Finsupp.lift (BoundaryCubeChain K j) F₂ (BoundaryCubeCell K (j + 1))
    (fun F => F.boundaryChain)

@[simp] theorem boundaryCubeBoundary_single {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    boundaryCubeBoundary K j (Finsupp.single F 1) = F.boundaryChain := by
  simp [boundaryCubeBoundary]

/-- Coordinatewise antipode on cubical faces. -/
def CubeFace.antipode {K : ℕ} (F : CubeFace K) : CubeFace K :=
  fun i => (F i).map (!·)

@[simp] theorem CubeFace.antipode_involutive {K : ℕ} (F : CubeFace K) :
    F.antipode.antipode = F := by
  funext i
  cases h : F i <;> simp [CubeFace.antipode, h]

theorem CubeFace.freeCoords_antipode {K : ℕ} (F : CubeFace K) :
    F.antipode.freeCoords = F.freeCoords := by
  ext i
  cases h : F i <;> simp [CubeFace.antipode, CubeFace.freeCoords, h]

theorem CubeFace.dim_antipode {K : ℕ} (F : CubeFace K) :
    F.antipode.dim = F.dim := by simp [CubeFace.dim, CubeFace.freeCoords_antipode]

theorem CubeFace.isBoundary_antipode {K : ℕ} (F : CubeFace K)
    (hF : F.IsBoundary) : F.antipode.IsBoundary := by
  obtain ⟨i, hi⟩ := hF
  refine ⟨i, ?_⟩
  cases h : F i <;> simp [CubeFace.antipode, h] at hi ⊢

def BoundaryCubeCell.antipode {K j : ℕ} (F : BoundaryCubeCell K j) :
    BoundaryCubeCell K j where
  face := F.face.antipode
  boundary := F.face.isBoundary_antipode F.boundary
  degree := F.face.dim_antipode.trans F.degree

@[simp] theorem BoundaryCubeCell.antipode_involutive {K j : ℕ}
    (F : BoundaryCubeCell K j) : F.antipode.antipode = F := by
  cases F
  simp [BoundaryCubeCell.antipode]

/-- Linear antipodal action on cubical chains. -/
noncomputable def boundaryCubeAntipode (K j : ℕ) :
    BoundaryCubeChain K j →ₗ[F₂] BoundaryCubeChain K j :=
  Finsupp.lmapDomain F₂ F₂ (BoundaryCubeCell.antipode)

/-- Standard augmentation: every cubical vertex is sent to one. -/
noncomputable def boundaryCubeAugmentation (K : ℕ) :
    BoundaryCubeChain K 0 →ₗ[F₂] F₂ :=
  (Finsupp.lsum F₂) (fun _ : BoundaryCubeCell K 0 => LinearMap.id)

@[simp] theorem boundaryCubeAugmentation_single (K : ℕ)
    (v : BoundaryCubeCell K 0) (a : F₂) :
    boundaryCubeAugmentation K (Finsupp.single v a) = a := by
  simp [boundaryCubeAugmentation]

theorem BoundaryCubeCell.antipode_injective {K j : ℕ} :
    Function.Injective (@BoundaryCubeCell.antipode K j) := by
  intro F G h
  rw [← F.antipode_involutive, ← G.antipode_involutive, h]

theorem boundaryCubeAntipode_apply (K j : ℕ) (x : BoundaryCubeChain K j)
    (F : BoundaryCubeCell K j) :
    boundaryCubeAntipode K j x F = x F.antipode := by
  rw [boundaryCubeAntipode, Finsupp.lmapDomain_apply]
  have h := Finsupp.mapDomain_apply
    (@BoundaryCubeCell.antipode_injective K j) x F.antipode
  simpa using h

theorem boundaryCubeAntipode_involutive (K j : ℕ) (x : BoundaryCubeChain K j) :
    boundaryCubeAntipode K j (boundaryCubeAntipode K j x) = x := by
  ext F
  simp [boundaryCubeAntipode_apply]

@[simp] theorem boundaryCubeAntipode_single (K j : ℕ) (F : BoundaryCubeCell K j)
    (a : F₂) : boundaryCubeAntipode K j (Finsupp.single F a) =
      Finsupp.single F.antipode a := by
  simp [boundaryCubeAntipode, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem boundaryCubeAugmentation_antipode (K : ℕ) (x : BoundaryCubeChain K 0) :
    boundaryCubeAugmentation K (boundaryCubeAntipode K 0 x) =
      boundaryCubeAugmentation K x := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | @single_add F a x hF ha ih =>
      simp [map_add, ih]

/-- The lower vertex of a cubical face. Free coordinates start at `false`. -/
def CubeFace.lowerVertex {K : ℕ} (F : CubeFace K) : CubeVertex K :=
  fun i => (F i).getD false

/-- Set a cube vertex coordinate to a specified Boolean value. -/
def CubeVertex.set {K : ℕ} (x : CubeVertex K) (i : Fin K) (b : Bool) :
    CubeVertex K := Function.update x i b

/-- Vertices of the monotone simplex determined by an ordering of the free
coordinates of `F`. -/
def CubeFace.monotoneVertex {K j : ℕ} (F : CubeFace K)
    (coords : Fin j → Fin K) (r : Fin (j + 1)) : CubeVertex K :=
  fun i => if ∃ t : Fin j, t.val < r.val ∧ coords t = i then true else F.lowerVertex i

/-- An ordered abstract `j`-simplex of cube vertices. -/
structure CubeSimplex (K j : ℕ) where
  vertex : Fin (j + 1) → CubeVertex K
  injective : Function.Injective vertex

noncomputable instance (K j : ℕ) : DecidableEq (CubeSimplex K j) := Classical.decEq _

abbrev CubeSimplicialChain (K j : ℕ) := CubeSimplex K j →₀ F₂

/-- Removing vertex `r` from an ordered simplex. -/
def CubeSimplex.deleteVertex {K j : ℕ} (σ : CubeSimplex K (j + 1))
    (r : Fin (j + 2)) : CubeSimplex K j where
  vertex := fun i => σ.vertex (Fin.succAbove r i)
  injective := σ.injective.comp (Fin.succAboveEmb r).injective

noncomputable def CubeSimplex.boundaryChain {K j : ℕ} (σ : CubeSimplex K (j + 1)) :
    CubeSimplicialChain K j :=
  ∑ r : Fin (j + 2), Finsupp.single (σ.deleteVertex r) 1

noncomputable def cubeSimplicialBoundary (K j : ℕ) :
    CubeSimplicialChain K (j + 1) →ₗ[F₂] CubeSimplicialChain K j :=
  Finsupp.lift (CubeSimplicialChain K j) F₂ (CubeSimplex K (j + 1))
    fun σ => σ.boundaryChain

/-- The vertices of a maximal Freudenthal simplex form a monotone cube path. -/
structure FreudenthalSimplex (K j : ℕ) where
  face : CubeFace K
  degree : face.dim = j
  order : Fin j ≃ {i // i ∈ face.freeCoords}

def FreudenthalSimplex.coords {K j : ℕ} (σ : FreudenthalSimplex K j) :
    Fin j → Fin K := fun i => (σ.order i).1

theorem FreudenthalSimplex.coords_injective {K j : ℕ} (σ : FreudenthalSimplex K j) :
    Function.Injective σ.coords := fun _ _ h => σ.order.injective (Subtype.ext h)

theorem FreudenthalSimplex.monotoneVertex_injective {K j : ℕ}
    (σ : FreudenthalSimplex K j) :
    Function.Injective (σ.face.monotoneVertex σ.coords) := by
  intro r s hrs
  apply Fin.ext
  by_contra hval
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · let t : Fin j := ⟨r.val, by omega⟩
    have hnone : σ.face (σ.coords t) = none :=
      (CubeFace.mem_freeCoords σ.face (σ.coords t)).mp (σ.order t).2
    have hr : σ.face.monotoneVertex σ.coords r (σ.coords t) = false := by
      rw [CubeFace.monotoneVertex]
      split
      · next h =>
          obtain ⟨u, hu, heq⟩ := h
          have hut := σ.coords_injective heq
          have huval : u.val = t.val := congrArg Fin.val hut
          change u.val = r.val at huval
          omega
      · simp [CubeFace.lowerVertex, hnone]
    have hs : σ.face.monotoneVertex σ.coords s (σ.coords t) = true := by
      rw [CubeFace.monotoneVertex]
      split
      · rfl
      · next h => exact (h ⟨t, by simpa [t] using hlt, rfl⟩).elim
    have heq := congrFun hrs (σ.coords t)
    rw [hr, hs] at heq
    contradiction
  · let t : Fin j := ⟨s.val, by omega⟩
    have hnone : σ.face (σ.coords t) = none :=
      (CubeFace.mem_freeCoords σ.face (σ.coords t)).mp (σ.order t).2
    have hs : σ.face.monotoneVertex σ.coords s (σ.coords t) = false := by
      rw [CubeFace.monotoneVertex]
      split
      · next h =>
          obtain ⟨u, hu, heq⟩ := h
          have hut := σ.coords_injective heq
          have huval : u.val = t.val := congrArg Fin.val hut
          change u.val = s.val at huval
          omega
      · simp [CubeFace.lowerVertex, hnone]
    have hr : σ.face.monotoneVertex σ.coords r (σ.coords t) = true := by
      rw [CubeFace.monotoneVertex]
      split
      · rfl
      · next h => exact (h ⟨t, by simpa [t] using hgt, rfl⟩).elim
    have heq := congrFun hrs (σ.coords t)
    rw [hr, hs] at heq
    contradiction

def FreudenthalSimplex.toCubeSimplex {K j : ℕ} (σ : FreudenthalSimplex K j) :
    CubeSimplex K j := ⟨σ.face.monotoneVertex σ.coords, σ.monotoneVertex_injective⟩

/-- Consecutive vertices of a Freudenthal simplex are cube-adjacent. -/
theorem FreudenthalSimplex.consecutive_adjacent {K j : ℕ}
    (σ : FreudenthalSimplex K j) (r : Fin j) :
    CubeAdjacent (σ.toCubeSimplex.vertex r.castSucc)
      (σ.toCubeSimplex.vertex r.succ) := by
  refine ⟨σ.coords r, ?_, ?_⟩
  · change σ.face.monotoneVertex σ.coords r.castSucc (σ.coords r) ≠
      σ.face.monotoneVertex σ.coords r.succ (σ.coords r)
    have hfree : σ.face (σ.coords r) = none :=
      (CubeFace.mem_freeCoords σ.face (σ.coords r)).mp (σ.order r).2
    rw [CubeFace.monotoneVertex, CubeFace.monotoneVertex]
    have hnot : ¬ ∃ t : Fin j, t.val < r.castSucc.val ∧ σ.coords t = σ.coords r := by
      rintro ⟨t, ht, heq⟩
      have heqval := congrArg Fin.val (σ.coords_injective heq)
      change t.val < r.val at ht
      omega
    have hyes : ∃ t : Fin j, t.val < r.succ.val ∧ σ.coords t = σ.coords r :=
      ⟨r, by simp, rfl⟩
    rw [if_neg hnot, if_pos hyes]
    simp [CubeFace.lowerVertex, hfree]
  · intro k hk
    change σ.face.monotoneVertex σ.coords r.castSucc k =
      σ.face.monotoneVertex σ.coords r.succ k
    rw [CubeFace.monotoneVertex, CubeFace.monotoneVertex]
    congr 1
    apply propext
    constructor
    · rintro ⟨t, ht, heq⟩
      refine ⟨t, ?_, heq⟩
      change t.val < r.val + 1
      change t.val < r.val at ht
      omega
    · rintro ⟨t, ht, heq⟩
      by_cases htr : t = r
      · subst t
        exact (hk heq.symm).elim
      · exact ⟨t, by
          have : t.val ≠ r.val := fun h => htr (Fin.ext h)
          change t.val < r.val + 1 at ht
          change t.val < r.val
          omega, heq⟩

/-- The labels along a Freudenthal simplex form a rook gallery. -/
theorem FreudenthalSimplex.labels_rookGallery {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K j) :
    IsRookGallery (fun r => q.label (σ.toCubeSimplex.vertex r)) := by
  intro r hr
  apply q.rook
  let r' : Fin j := ⟨r.val, by omega⟩
  have hfirst : r = r'.castSucc := by apply Fin.ext; rfl
  have hsecond : (⟨r.val + 1, hr⟩ : Fin (j + 1)) = r'.succ := by apply Fin.ext; rfl
  have h := σ.consecutive_adjacent r'
  convert h using 1

theorem FreudenthalSimplex.roots_dependent_of_zero_mem {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K j)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ
      (Set.range fun r => root (q.label (σ.toCubeSimplex.vertex r)))) :
    ¬ LinearIndependent ℝ (fun r => root (q.label (σ.toCubeSimplex.vertex r))) :=
  rookGallery_dependent_of_zero_mem _ (σ.labels_rookGallery q) hzero

/-- The mod-2 sum of all maximal Freudenthal simplices of a cubical cell. -/
noncomputable def BoundaryCubeCell.freudenthalChain {K j : ℕ}
    (F : BoundaryCubeCell K j) : CubeSimplicialChain K j :=
  ∑ order : Fin j ≃ {i // i ∈ F.face.freeCoords},
    Finsupp.single
      (FreudenthalSimplex.toCubeSimplex ⟨F.face, F.degree, order⟩) 1

/-- Linear Freudenthal subdivision map on cubical boundary chains. -/
noncomputable def freudenthalMap (K j : ℕ) :
    BoundaryCubeChain K j →ₗ[F₂] CubeSimplicialChain K j :=
  Finsupp.lift (CubeSimplicialChain K j) F₂ (BoundaryCubeCell K j)
    fun F => F.freudenthalChain

end Norine
