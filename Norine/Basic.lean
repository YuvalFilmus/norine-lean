import Mathlib

/-!
# Finite cubes and rook labelings

The combinatorial objects in Sections 1--2 of Wu--Yang,
*A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
Antipodal-Coloring Conjecture*.
-/

namespace Norine

/-- Vertices of the `n`-dimensional discrete cube. -/
abbrev CubeVertex (n : ℕ) := Fin n → Bool

/-- The coordinatewise antipodal involution. -/
def antipode {n : ℕ} (x : CubeVertex n) : CubeVertex n := fun i => !x i

@[simp] theorem antipode_apply {n : ℕ} (x : CubeVertex n) (i : Fin n) :
    antipode x i = !x i := rfl

@[simp] theorem antipode_involutive {n : ℕ} (x : CubeVertex n) :
    antipode (antipode x) = x := by
  funext i
  simp [antipode]

theorem antipode_ne {n : ℕ} (hn : 0 < n) (x : CubeVertex n) : antipode x ≠ x := by
  intro h
  let hi : Fin n := ⟨0, hn⟩
  have := congrFun h hi
  simp [antipode] at this

/-- Two cube vertices are adjacent when they differ in exactly one coordinate. -/
def CubeAdjacent {n : ℕ} (x y : CubeVertex n) : Prop :=
  ∃ i : Fin n, (x i ≠ y i) ∧ ∀ j, j ≠ i → x j = y j

theorem cubeAdjacent_symm {n : ℕ} {x y : CubeVertex n} :
    CubeAdjacent x y ↔ CubeAdjacent y x := by
  constructor <;> rintro ⟨i, hi, hrest⟩
  · exact ⟨i, Ne.symm hi, fun j hj => (hrest j hj).symm⟩
  · exact ⟨i, Ne.symm hi, fun j hj => (hrest j hj).symm⟩

theorem cubeAdjacent_antipode {n : ℕ} {x y : CubeVertex n} :
    CubeAdjacent (antipode x) (antipode y) ↔ CubeAdjacent x y := by
  constructor <;> rintro ⟨i, hi, hrest⟩
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · simpa [antipode] using hi
    · simpa [antipode] using hrest j hj
  · refine ⟨i, ?_, fun j hj => ?_⟩
    · simpa [antipode] using hi
    · simpa [antipode] using hrest j hj

/-- A red--blue coloring of the (undirected) edges of the cube.
`true` and `false` stand for the two colors. -/
structure EdgeColoring (n : ℕ) where
  color : CubeVertex n → CubeVertex n → Bool
  symm : ∀ x y, color x y = color y x

/-- The paper's antipodality hypothesis: antipodal edges have opposite colors. -/
def EdgeColoring.IsAntipodal {n : ℕ} (c : EdgeColoring n) : Prop :=
  ∀ ⦃x y⦄, CubeAdjacent x y →
    c.color (antipode x) (antipode y) = !(c.color x y)

/-- Connectivity using only edges of color `k`; this is the path notion in Theorem 1.1. -/
def MonochromaticallyConnected {n : ℕ} (c : EdgeColoring n) (k : Bool)
    (x y : CubeVertex n) : Prop :=
  Relation.ReflTransGen (fun u v => CubeAdjacent u v ∧ c.color u v = k) x y

/-- The conclusion that some monochromatic path joins a vertex to its antipode. -/
def HasMonochromaticAntipodalPath {n : ℕ} (c : EdgeColoring n) : Prop :=
  ∃ (x : CubeVertex n) (k : Bool),
    MonochromaticallyConnected c k x (antipode x)

/-- The exact formal statement of Theorem 1.1 (Norine's conjecture). -/
def NorineConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : EdgeColoring n,
    c.IsAntipodal → HasMonochromaticAntipodalPath c

theorem monochromaticallyConnected_refl {n : ℕ} (c : EdgeColoring n) (k : Bool)
    (x : CubeVertex n) : MonochromaticallyConnected c k x x := .refl

theorem monochromaticallyConnected_trans {n : ℕ} (c : EdgeColoring n) (k : Bool)
    {x y z : CubeVertex n} :
    MonochromaticallyConnected c k x y → MonochromaticallyConnected c k y z →
      MonochromaticallyConnected c k x z := Relation.ReflTransGen.trans

theorem monochromaticallyConnected_symm {n : ℕ} (c : EdgeColoring n) (k : Bool)
    {x y : CubeVertex n} :
    MonochromaticallyConnected c k x y → MonochromaticallyConnected c k y x := by
  intro h
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih =>
      apply Relation.ReflTransGen.head _ ih
      exact ⟨cubeAdjacent_symm.mpr hyz.1, by simpa [c.symm] using hyz.2⟩

/-- The red component containing `x`, represented extensionally as a set. -/
def redComponent {n : ℕ} (c : EdgeColoring n) (x : CubeVertex n) :
    Set (CubeVertex n) := {y | MonochromaticallyConnected c true x y}

theorem mem_redComponent_self {n : ℕ} (c : EdgeColoring n) (x : CubeVertex n) :
    x ∈ redComponent c x := monochromaticallyConnected_refl c true x

theorem redComponent_eq_of_connected {n : ℕ} (c : EdgeColoring n)
    {x y : CubeVertex n} (hxy : MonochromaticallyConnected c true x y) :
    redComponent c x = redComponent c y := by
  ext z
  constructor
  · intro hxz
    exact monochromaticallyConnected_trans c true
      (monochromaticallyConnected_symm c true hxy) hxz
  · intro hyz
    exact monochromaticallyConnected_trans c true hxy hyz

theorem connected_of_redComponent_eq {n : ℕ} (c : EdgeColoring n)
    {x y : CubeVertex n} (hxy : redComponent c x = redComponent c y) :
    MonochromaticallyConnected c true x y := by
  have hy : y ∈ redComponent c y := mem_redComponent_self c y
  rw [← hxy] at hy
  exact hy

/-- A red edge joins vertices in the same red component. -/
theorem redComponent_eq_of_red_edge {n : ℕ} (c : EdgeColoring n)
    {x y : CubeVertex n} (hxy : CubeAdjacent x y) (hred : c.color x y = true) :
    redComponent c x = redComponent c y := by
  apply redComponent_eq_of_connected
  exact .single ⟨hxy, hred⟩

/-- Under antipodality, the antipode of a blue edge is red. -/
theorem antipodal_edge_red_of_blue {n : ℕ} (c : EdgeColoring n) (hc : c.IsAntipodal)
    {x y : CubeVertex n} (hxy : CubeAdjacent x y) (hblue : c.color x y = false) :
    c.color (antipode x) (antipode y) = true := by
  rw [hc hxy, hblue]
  rfl

/-- An ordered rook label: a pair of distinct entries. -/
structure RookLabel (α : Type*) where
  fst : α
  snd : α
  ne : fst ≠ snd

namespace RookLabel

/-- Transpose a rook label. -/
def transpose {α : Type*} (q : RookLabel α) : RookLabel α :=
  ⟨q.snd, q.fst, q.ne.symm⟩

@[simp] theorem transpose_fst {α : Type*} (q : RookLabel α) : q.transpose.fst = q.snd := rfl
@[simp] theorem transpose_snd {α : Type*} (q : RookLabel α) : q.transpose.snd = q.fst := rfl
@[simp] theorem transpose_transpose {α : Type*} (q : RookLabel α) : q.transpose.transpose = q := by
  cases q
  rfl

/-- Apply an injective relabeling to both entries. -/
def map {α β : Type*} (f : α → β) (hf : Function.Injective f) (q : RookLabel α) :
    RookLabel β := ⟨f q.fst, f q.snd, fun h => q.ne (hf h)⟩

@[simp] theorem map_fst {α β : Type*} (f : α → β) (hf) (q : RookLabel α) :
    (q.map f hf).fst = f q.fst := rfl

@[simp] theorem map_snd {α β : Type*} (f : α → β) (hf) (q : RookLabel α) :
    (q.map f hf).snd = f q.snd := rfl

@[simp] theorem map_transpose {α β : Type*} (f : α → β) (hf) (q : RookLabel α) :
    q.transpose.map f hf = (q.map f hf).transpose := by
  rfl

end RookLabel

/-- Two labels make a legal rook move if one coordinate stays fixed. -/
def RookRelated {α : Type*} (p q : RookLabel α) : Prop :=
  p.fst = q.fst ∨ p.snd = q.snd

/-- Definition 2.1: an antipodally symmetric rook labeling of a cube. -/
structure RookLabeling (n : ℕ) (α : Type*) where
  label : CubeVertex n → RookLabel α
  antipodal : ∀ x, label (antipode x) = (label x).transpose
  rook : ∀ ⦃x y⦄, CubeAdjacent x y → RookRelated (label x) (label y)

/-- Injectively rename the label set. -/
def RookLabeling.mapLabels {n : ℕ} {α β : Type*} (q : RookLabeling n α)
    (f : α → β) (hf : Function.Injective f) : RookLabeling n β where
  label x := (q.label x).map f hf
  antipodal x := by rw [q.antipodal, RookLabel.map_transpose]
  rook _ _ hxy := by
    rcases q.rook hxy with h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (congrArg f h)

/-- Extending a labeling by coordinates on which it is constant (Lemma 2.2). -/
def RookLabeling.extend {n m : ℕ} {α : Type*} (q : RookLabeling n α) :
    RookLabeling (n + m) α where
  label x := q.label (fun i => x (Fin.castAdd m i))
  antipodal x := q.antipodal _
  rook := by
    intro x y hxy
    rcases hxy with ⟨i, hi, hrest⟩
    by_cases h : (i : ℕ) < n
    · let i' : Fin n := ⟨i, h⟩
      apply q.rook
      refine ⟨i', ?_, ?_⟩
      · simpa [i'] using hi
      · intro j hj
        apply hrest
        intro heq
        apply hj
        apply Fin.ext
        simpa [i'] using congrArg Fin.val heq
    · left
      have hproj : (fun j : Fin n => x (Fin.castAdd m j)) =
          (fun j : Fin n => y (Fin.castAdd m j)) := by
        funext j
        apply hrest
        intro heq
        have hij : (i : ℕ) = (j : ℕ) := (congrArg Fin.val heq).symm
        omega
      rw [hproj]

/--
The formal core of Lemma 2.2.  `p` names the red component of a vertex.
The hypotheses are exactly the three component facts used in the paper's proof.
-/
def rookLabelingOfComponents {n : ℕ} {α : Type*}
    (p : CubeVertex n → α)
    (noAntipodalRedComponent : ∀ x, p x ≠ p (antipode x))
    (edgeComponent : ∀ ⦃x y⦄, CubeAdjacent x y →
      p x = p y ∨ p (antipode x) = p (antipode y)) :
    RookLabeling n α where
  label x := ⟨p x, p (antipode x), noAntipodalRedComponent x⟩
  antipodal x := by
    simp only [antipode_involutive]
    rfl
  rook _ _ hxy := edgeComponent hxy

/-- Lemma 2.2 before finite relabeling: a hypothetical counterexample produces
the rook label `(redComponent x, redComponent (-x))`. -/
def rookLabelingOfCounterexample {n : ℕ} (c : EdgeColoring n)
    (hc : c.IsAntipodal) (hcounter : ¬ HasMonochromaticAntipodalPath c) :
    RookLabeling n (Set (CubeVertex n)) :=
  rookLabelingOfComponents (redComponent c) (by
    intro x heq
    apply hcounter
    exact ⟨x, true, connected_of_redComponent_eq c heq⟩) (by
      intro x y hxy
      cases hcolor : c.color x y with
      | false =>
          right
          apply redComponent_eq_of_red_edge c
          · exact cubeAdjacent_antipode.mpr hxy
          · exact antipodal_edge_red_of_blue c hc hxy hcolor
      | true =>
          left
          exact redComponent_eq_of_red_edge c hxy hcolor)

/-- The finite type of red components which actually occur. -/
abbrev RedComponentIndex {n : ℕ} (c : EdgeColoring n) :=
  Set.range (redComponent c)

noncomputable instance {n : ℕ} (c : EdgeColoring n) : Fintype (RedComponentIndex c) :=
  Fintype.ofFinite _

/-- Lemma 2.2 with the component labels numbered by a finite type. -/
noncomputable def finiteRookLabelingOfCounterexample {n : ℕ} (c : EdgeColoring n)
    (hc : c.IsAntipodal) (hcounter : ¬ HasMonochromaticAntipodalPath c) :
    RookLabeling n (Fin (Fintype.card (RedComponentIndex c))) := by
  let p : CubeVertex n → RedComponentIndex c := fun x => ⟨redComponent c x, ⟨x, rfl⟩⟩
  let q : RookLabeling n (RedComponentIndex c) :=
    rookLabelingOfComponents p (by
      intro x heq
      apply hcounter
      refine ⟨x, true, connected_of_redComponent_eq c ?_⟩
      exact congrArg Subtype.val heq) (by
        intro x y hxy
        cases hcolor : c.color x y with
        | false =>
            right
            apply Subtype.ext
            apply redComponent_eq_of_red_edge c
            · exact cubeAdjacent_antipode.mpr hxy
            · exact antipodal_edge_red_of_blue c hc hxy hcolor
        | true =>
            left
            apply Subtype.ext
            exact redComponent_eq_of_red_edge c hxy hcolor)
  exact q.mapLabels (Fintype.equivFin _)
    (Fintype.equivFin (RedComponentIndex c)).injective

/-- The enlarged diagonal rook labeling asserted in Lemma 2.2. We use
`K = n + r` rather than the paper's slightly sharper `K ≥ max n r`. -/
noncomputable def diagonalRookLabelingOfCounterexample {n : ℕ} (c : EdgeColoring n)
    (hc : c.IsAntipodal) (hcounter : ¬ HasMonochromaticAntipodalPath c) :
    let r := Fintype.card (RedComponentIndex c)
    RookLabeling (n + r) (Fin (n + r)) := by
  let r := Fintype.card (RedComponentIndex c)
  let q := finiteRookLabelingOfCounterexample c hc hcounter
  exact (q.mapLabels (Fin.natAdd n) (Fin.natAdd_injective r n)).extend

/-- Theorem 2.3, isolated as the combinatorial/topological obstruction. -/
def DiagonalRookTheorem : Prop :=
  ∀ K : ℕ, 2 ≤ K → IsEmpty (RookLabeling K (Fin K))

/-- The deduction of Theorem 1.1 from Theorem 2.3 at the end of Section 2. -/
theorem norineConjecture_of_diagonalRookTheorem
    (hrook : DiagonalRookTheorem) : NorineConjecture := by
  intro n hn c hc
  by_contra hcounter
  let r := Fintype.card (RedComponentIndex c)
  let q : RookLabeling (n + r) (Fin (n + r)) :=
    diagonalRookLabelingOfCounterexample c hc hcounter
  exact (hrook (n + r) (by omega)).false q

end Norine
