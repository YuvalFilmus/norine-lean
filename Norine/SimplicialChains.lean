import Norine.OrderedSimplicialIdentities

/-!
# Unordered mod-2 simplicial chains

Over `F₂`, a simplex is a finite vertex set.  Ordered Freudenthal paths are
used to construct these cells, but two enumerations of the same vertex set are
one chain generator.
-/

namespace Norine

/-- An abstract `j`-simplex of cube vertices, represented extensionally by its
`j+1` element vertex set. -/
structure CubeSimplexCell (K j : ℕ) where
  vertices : Finset (CubeVertex K)
  card_vertices : vertices.card = j + 1

@[ext] theorem CubeSimplexCell.ext {K j : ℕ} {σ τ : CubeSimplexCell K j}
    (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ
  cases τ
  simp_all

noncomputable instance (K j : ℕ) : DecidableEq (CubeSimplexCell K j) := Classical.decEq _
noncomputable instance (K j : ℕ) : Fintype (CubeSimplexCell K j) :=
  Fintype.ofInjective CubeSimplexCell.vertices (fun _ _ => CubeSimplexCell.ext)

abbrev UnorderedSimplicialChain (K j : ℕ) := CubeSimplexCell K j →₀ F₂

def CubeSimplexCell.delete {K j : ℕ} (σ : CubeSimplexCell K (j + 1))
    (x : {x // x ∈ σ.vertices}) : CubeSimplexCell K j where
  vertices := σ.vertices.erase x.1
  card_vertices := by
    rw [Finset.card_erase_of_mem x.2, σ.card_vertices]
    omega

noncomputable def CubeSimplexCell.boundaryChain {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) : UnorderedSimplicialChain K j :=
  ∑ x : {x // x ∈ σ.vertices}, Finsupp.single (σ.delete x) 1

noncomputable def unorderedSimplicialBoundary (K j : ℕ) :
    UnorderedSimplicialChain K (j + 1) →ₗ[F₂] UnorderedSimplicialChain K j :=
  Finsupp.lift (UnorderedSimplicialChain K j) F₂ (CubeSimplexCell K (j + 1))
    CubeSimplexCell.boundaryChain

@[simp] theorem unorderedSimplicialBoundary_single {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (a : F₂) :
    unorderedSimplicialBoundary K j (Finsupp.single σ a) = a • σ.boundaryChain := by
  simp [unorderedSimplicialBoundary]

structure SimplexDeletionPair {K j : ℕ} (σ : CubeSimplexCell K (j + 2)) where
  first : {x // x ∈ σ.vertices}
  second : {x // x ∈ σ.vertices.erase first.1}

noncomputable instance {K j : ℕ} (σ : CubeSimplexCell K (j + 2)) :
    Fintype (SimplexDeletionPair σ) :=
  Fintype.ofInjective (fun p => (p.first.1, p.second.1)) (by
    intro p q h
    rcases p with ⟨pfirst, psecond⟩
    rcases q with ⟨qfirst, qsecond⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hfirst, hsecond⟩
    have hfirst' : pfirst = qfirst := Subtype.ext hfirst
    subst qfirst
    have hsecond' : psecond = qsecond := Subtype.ext hsecond
    subst qsecond
    rfl)

namespace SimplexDeletionPair

abbrev Nested {K j : ℕ} (σ : CubeSimplexCell K (j + 2)) :=
  Σ x : {x // x ∈ σ.vertices}, {y // y ∈ σ.vertices.erase x.1}

def equivNested {K j : ℕ} (σ : CubeSimplexCell K (j + 2)) :
    SimplexDeletionPair σ ≃ Nested σ where
  toFun p := ⟨p.first, p.second⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem second_mem {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : p.second.1 ∈ σ.vertices :=
  Finset.mem_of_mem_erase p.second.2

theorem ne {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : p.second.1 ≠ p.first.1 :=
  (Finset.mem_erase.mp p.second.2).1

def swap {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : SimplexDeletionPair σ where
  first := ⟨p.second.1, p.second_mem⟩
  second := ⟨p.first.1, Finset.mem_erase.mpr ⟨p.ne.symm, p.first.2⟩⟩

@[simp] theorem swap_involutive {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : p.swap.swap = p := by
  cases p
  simp [swap]

theorem swap_ne {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : p.swap ≠ p := by
  intro h
  exact p.ne (congrArg (fun q : SimplexDeletionPair σ => q.first.1) h)

def result {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : CubeSimplexCell K j :=
  (σ.delete p.first).delete p.second

theorem result_swap {K j : ℕ} {σ : CubeSimplexCell K (j + 2)}
    (p : SimplexDeletionPair σ) : p.swap.result = p.result := by
  apply CubeSimplexCell.ext
  change (σ.vertices.erase p.second.1).erase p.first.1 =
    (σ.vertices.erase p.first.1).erase p.second.1
  ext x
  simp [and_left_comm, and_comm]

end SimplexDeletionPair

/-- The genuine unordered mod-2 simplicial boundary squares to zero. -/
theorem unorderedSimplicialBoundary_boundary (K j : ℕ)
    (z : UnorderedSimplicialChain K (j + 2)) :
    unorderedSimplicialBoundary K j (unorderedSimplicialBoundary K (j + 1) z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add σ a z hσ ha ih =>
      rw [map_add, map_add, ih, add_zero, unorderedSimplicialBoundary_single,
        map_smul, CubeSimplexCell.boundaryChain, map_sum, Finset.smul_sum]
      simp only [unorderedSimplicialBoundary_single, one_smul]
      simp_rw [CubeSimplexCell.boundaryChain, Finset.smul_sum]
      let f : SimplexDeletionPair σ → UnorderedSimplicialChain K j := fun p =>
        a • Finsupp.single p.result 1
      have hpair : (∑ p : SimplexDeletionPair σ, f p) = 0 := by
        apply Finset.sum_ninvolution SimplexDeletionPair.swap
        · intro p
          rw [show f p = a • Finsupp.single p.result 1 by rfl,
            show f p.swap = a • Finsupp.single p.swap.result 1 by rfl,
            p.result_swap]
          ext τ
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply]
          split_ifs <;> simp
          fin_cases a <;> rfl
        · intro p hp
          exact p.swap_ne
        · intro p
          simp
        · exact SimplexDeletionPair.swap_involutive
      -- The nested deletion sum is the same finite sum indexed by ordered pairs.
      change (∑ x : {x // x ∈ σ.vertices},
          ∑ y : {y // y ∈ σ.vertices.erase x.1},
            a • Finsupp.single ((σ.delete x).delete y) 1) = 0
      calc
        _ = ∑ p : SimplexDeletionPair.Nested σ,
            a • Finsupp.single ((σ.delete p.1).delete p.2) (1 : F₂) := by
          rw [Fintype.sum_sigma]
        _ = ∑ p : SimplexDeletionPair σ,
            a • Finsupp.single ((σ.delete p.first).delete p.second) (1 : F₂) := by
          rw [← (SimplexDeletionPair.equivNested σ).sum_comp]
          apply Fintype.sum_congr
          intro p
          rfl
        _ = ∑ p : SimplexDeletionPair σ, f p := by rfl
        _ = 0 := hpair

/-- Forget the ordering of an ordered cube simplex. -/
noncomputable def CubeSimplex.toCell {K j : ℕ} (σ : CubeSimplex K j) :
    CubeSimplexCell K j where
  vertices := Finset.univ.image σ.vertex
  card_vertices := by
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ,
      Fintype.card_fin]

/-- Vertexwise antipode on unordered simplices. -/
noncomputable def CubeSimplexCell.antipode {K j : ℕ} (σ : CubeSimplexCell K j) :
    CubeSimplexCell K j where
  vertices := σ.vertices.image Norine.antipode
  card_vertices := by
    rw [Finset.card_image_of_injective _ (Function.Involutive.injective antipode_involutive),
      σ.card_vertices]

@[simp] theorem CubeSimplexCell.antipode_involutive {K j : ℕ}
    (σ : CubeSimplexCell K j) : σ.antipode.antipode = σ := by
  apply CubeSimplexCell.ext
  ext x
  constructor
  · intro hx
    simp only [CubeSimplexCell.antipode, Finset.mem_image] at hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
    simpa using hz
  · intro hx
    simp only [CubeSimplexCell.antipode, Finset.mem_image]
    exact ⟨Norine.antipode x, ⟨x, hx, rfl⟩, Norine.antipode_involutive x⟩

noncomputable def unorderedSimplicialAntipode (K j : ℕ) :
    UnorderedSimplicialChain K j →ₗ[F₂] UnorderedSimplicialChain K j :=
  Finsupp.lmapDomain F₂ F₂ CubeSimplexCell.antipode

theorem unorderedSimplicialAntipode_apply (K j : ℕ)
    (z : UnorderedSimplicialChain K j) (σ : CubeSimplexCell K j) :
    unorderedSimplicialAntipode K j z σ = z σ.antipode := by
  rw [unorderedSimplicialAntipode, Finsupp.lmapDomain_apply]
  have h := Finsupp.mapDomain_apply
    (Function.Involutive.injective (@CubeSimplexCell.antipode_involutive K j)) z σ.antipode
  simpa using h

theorem unorderedSimplicialAntipode_involutive (K j : ℕ)
    (z : UnorderedSimplicialChain K j) :
    unorderedSimplicialAntipode K j (unorderedSimplicialAntipode K j z) = z := by
  ext σ
  simp [unorderedSimplicialAntipode_apply]

@[simp] theorem unorderedSimplicialAntipode_single (K j : ℕ)
    (σ : CubeSimplexCell K j) (a : F₂) :
    unorderedSimplicialAntipode K j (Finsupp.single σ a) =
      Finsupp.single σ.antipode a := by
  simp [unorderedSimplicialAntipode, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- An ordered simplex and its vertexwise antipode determine the expected
unordered cells, irrespective of the reversal of Freudenthal order. -/
theorem CubeSimplex.toCell_antipode {K j : ℕ} (σ : CubeSimplex K j) :
    σ.antipode.toCell = σ.toCell.antipode := by
  apply CubeSimplexCell.ext
  ext x
  simp [CubeSimplex.toCell, CubeSimplexCell.antipode, CubeSimplex.antipode]

/-- The unordered Freudenthal chain of a cubical face. -/
noncomputable def BoundaryCubeCell.unorderedFreudenthalChain {K j : ℕ}
    (F : BoundaryCubeCell K j) : UnorderedSimplicialChain K j :=
  ∑ order : Fin j ≃ {i // i ∈ F.face.freeCoords},
    Finsupp.single
      (FreudenthalSimplex.toCubeSimplex ⟨F.face, F.degree, order⟩).toCell 1

noncomputable def unorderedFreudenthalMap (K j : ℕ) :
    BoundaryCubeChain K j →ₗ[F₂] UnorderedSimplicialChain K j :=
  Finsupp.lift (UnorderedSimplicialChain K j) F₂ (BoundaryCubeCell K j)
    BoundaryCubeCell.unorderedFreudenthalChain

end Norine
