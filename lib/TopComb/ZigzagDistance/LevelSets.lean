module

public import TopComb.ZigzagDistance.Sweep
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Singular homology diagrams and level-set zigzags

Theorem 2 and Corollary 4 of arXiv:1903.08298. For the level-set case the
poset alternates regular level sets and slabs between successive regular
values. The comparison applies to every choice of sweep with pointwise
finite homology, including the sweeps of Morse type functions.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TopComb.PersistenceModules

universe u

namespace TopComb.ZigzagDistance

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {τ : P → ℝ} {σ : Q → ℝ}
  (k : Type u) [Field k] (p : ℕ)

/-- Apply degree-`p` singular homology to a zigzag of spaces and continuous maps. -/
abbrev homology (X : P ⥤ TopCat.{u}) :=
  X ⋙ (singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)

/-- Theorem 2 of arXiv:1903.08298, for the given zigzag persistence diagrams
of spaces in degree `p`. Both restricted diagrams are realized on homology. -/
theorem topological_restriction {A B : Type*} (X : P ⥤ TopCat.{u}) (Y : Q ⥤ TopCat.{u})
    {U : A → Point} {V : B → Point}
    (D : IntervalDecomposition (homology k p X) (fun i => trace τ (U i)))
    (E : IntervalDecomposition (homology k p Y) (fun i => trace σ (V i))) (w : Point) :
    Nonempty (IntervalDecomposition (homology k p (includeWindow τ w ⋙ X))
      (fun i => trace (localTime τ w) ((U i).project w))) ∧
    Nonempty (IntervalDecomposition (homology k p (includeWindow σ w ⋙ Y))
      (fun i => trace (localTime σ w) ((V i).project w))) ∧
    distance (fun i => (U i).project w) (fun i => (V i).project w) ≤ distance U V :=
  restrict_diagrams D E w

/-- Theorem 2 of arXiv:1903.08298 using the decompositions obtained by splitting
lines for the zigzags of singular homology groups. -/
theorem topological_distance [Finite P] [Finite Q] (h : Axis τ) (g : Axis σ)
    (X : P ⥤ TopCat.{u}) (Y : Q ⥤ TopCat.{u})
    [IsPointwiseFinite (homology k p X)] [IsPointwiseFinite (homology k p Y)] (w : Point) :
    let D := h.diagram (homology k p X)
    let E := g.diagram (homology k p Y)
    distance (D.localPoints w) (E.localPoints w) ≤ distance D.point E.point :=
  zigzag_distance h g _ _ w

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The level sets and interlevel sets of a real-valued function. -/
def sweep (f : X → ℝ) (n : ℕ) {s : ℕ → ℝ} (hs : Monotone s) : Band n ⥤ TopCat.{u} where
  obj i := TopCat.of {x | f x ∈ Band.slab s i}
  map h := TopCat.ofHom ⟨fun x => ⟨x.val, Band.slab_mono hs (leOfHom h) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A level-set zigzag barcode. The diagram uses the supplied timestamps
and the (2n+1) regular and interlevel positions. -/
def levelBarcode (f : X → ℝ) (n : ℕ) {s t : ℕ → ℝ} (hs : Monotone s) (ht : StrictMono t)
    [IsPointwiseFinite (homology k p (sweep f n hs))] :
    Barcode (fun i => t i.index) (homology k p (sweep f n hs)) :=
  (Band.axis n t ht).diagram _

/-- Corollary 4 of arXiv:1903.08298. The two sweeps may have different
lengths, regular values and timestamps. -/
theorem level_distance (f : X → ℝ) (g : Y → ℝ) (n m : ℕ)
    {s t s' t' : ℕ → ℝ} (hs : Monotone s) (ht : StrictMono t)
    (hs' : Monotone s') (ht' : StrictMono t')
    [IsPointwiseFinite (homology k p (sweep f n hs))]
    [IsPointwiseFinite (homology k p (sweep g m hs'))] (w : Point) :
    let D := levelBarcode k p f n hs ht
    let E := levelBarcode k p g m hs' ht'
    distance (D.localPoints w) (E.localPoints w) ≤ distance D.point E.point :=
  topological_distance k p (Band.axis n t ht) (Band.axis m t' ht') _ _ w

end TopComb.ZigzagDistance
