module

public import TopComb.RayCaratheodory.Exchange

@[expose] public section

/-!
# Colourful transversals and supporting half-spaces

Colours are labels. In particular, coincident points chosen from two
different colours have different labels. A transversal whose affine
hull misses zero and whose vertices are affinely independent is a
linear basis. The sum of the corresponding coordinate functionals
is one on all vertices of the transversal.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

/-- A full labelled selection whose simplex covers the origin. -/
def Covers (A : ι → Finset E) (f : ι → E) : Prop :=
  (∀ i, f i ∈ A i) ∧ (0 : E) ∈ convexHull ℝ (Set.range f)

/-- A transversal spanning the ambient space linearly. -/
@[ext] structure Face (A : ι → Finset E) (κ : Type) where
  /-- Colour of each vertex. -/
  c : κ → ι
  inj : Function.Injective c
  /-- Vertices of the transversal. -/
  B : Basis κ ℝ E
  mem : ∀ i, B i ∈ A (c i)

/-- The open side containing the origin of the affine hyperplane through the basis. -/
def height [Fintype κ] (B : Basis κ ℝ E) : E →ₗ[ℝ] ℝ := ∑ i, B.coord i

lemma height_apply [Fintype κ] (B : Basis κ ℝ E) (x : E) :
    height B x = ∑ i, B.repr x i := by simp [height, LinearMap.sum_apply, Basis.coord_apply]

lemma height_vertex [Fintype κ] (B : Basis κ ℝ E) (i : κ) : height B (B i) = 1 := by
  simp [height_apply]

/-- The half-space hypothesis of Theorem 1.4 on all nondegenerate transversals. -/
def HalfSpace (A : ι → Finset E) (κ : Type) [Fintype κ] : Prop :=
  ∀ (T : Face A κ) (j : ι), (∀ i, T.c i ≠ j) →
    ∀ k, ∃ y ∈ A (T.c k) ∪ A j, height T.B y < 1

/-- The ray condition, with positive parameter measuring travel from the initial point. -/
def Rays (A : ι → Finset E) : Prop :=
  ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ x ∈ A k, ∃ t : ℝ, 0 < t ∧
    (1 - t) • x ≠ x ∧ (1 - t) • x ∈ convexHull ℝ ((A i : Set E) ∪ (A j : Set E))

/-- A point of a convex hull in an open half-space forces one of its generators there. -/
lemma generator {S : Set E} {v : E} {φ : E →ₗ[ℝ] ℝ} {r : ℝ}
    (m : v ∈ convexHull ℝ S) (lt : φ v < r) : ∃ y ∈ S, φ y < r := by
  by_contra! h
  exact lt.not_ge ((convexHull_min (show S ⊆ {x | r ≤ φ x} from fun _ u => h _ u)
    (convex_halfSpace_ge φ.isLinear r)) m)

variable [Fintype ι] [Fintype κ]

/-- The finite set of positions, also including the origin. -/
def points (A : ι → Finset E) := insert 0 (univ.biUnion A)

omit [InnerProductSpace ℝ E] in
lemma in_points {i : ι} {x : E} (m : x ∈ A i) : x ∈ points A :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, m⟩)

instance : Finite (Face A κ) := by
  let key (T : Face A κ) (i : κ) : ι × ↥(points A) := (T.c i, ⟨_, in_points (T.mem i)⟩)
  apply Finite.of_injective key
  intro S T h
  refine Face.ext ?_ ?_
  · exact funext fun i => congrArg Prod.fst (congrFun h i)
  · exact DFunLike.ext _ _ fun i =>
      congrArg (fun z : ι × ↥(points A) => z.2.val) (congrFun h i)

lemma Face.missing (T : Face A κ) (count : Fintype.card ι = Fintype.card κ + 1) :
    ∃ j, ∀ i, T.c i ≠ j := by
  by_contra! sur
  have := Fintype.card_le_of_surjective T.c sur
  omega

lemma almost_surj {c : κ → ι} (inj : Function.Injective c)
    (count : Fintype.card ι = Fintype.card κ + 1) {j : ι} (miss : ∀ i, c i ≠ j)
    {a : ι} (ne : a ≠ j) : ∃ i, c i = a := by
  let f (i) : {x // x ≠ j} := ⟨c i, miss i⟩
  have card : Fintype.card κ = Fintype.card {x // x ≠ j} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, count, Nat.add_sub_cancel]
  obtain ⟨i, e⟩ := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => inj (congrArg Subtype.val h), card⟩ |>.2 ⟨a, ne⟩
  exact ⟨i, congrArg Subtype.val e⟩

/-- On spanning transversals a witness ray enters the required half-space. -/
lemma Rays.halfSpace (h : Rays A) (count : Fintype.card ι = Fintype.card κ + 1) :
    HalfSpace A κ := by
  intro T j miss i
  obtain ⟨k, _, ne, hk⟩ := h _ _ (miss i)
  obtain ⟨u, rfl⟩ := almost_surj T.inj count miss ne
  obtain ⟨t, pos, _, m⟩ := hk _ (T.mem u)
  have lt : height T.B ((1 - t) • T.B u) < 1 := by
    rw [map_smul, height_vertex, smul_eq_mul, mul_one]
    exact sub_lt_self _ pos
  simpa using generator m lt

end TopComb.RayCaratheodory
