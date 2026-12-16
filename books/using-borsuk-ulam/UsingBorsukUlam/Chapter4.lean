module

public import TopComb.BorsukUlam
public import TopComb.Connectivity.Bridge
public import TopComb.Connectivity.Join
public import TopComb.Connectivity.SpaceJoin
public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.Topology.Triangulable.Basic
public import TopComb.Connectivity.Skeleton
public import TopComb.Nerve.NerveLemma
public import TopComb.Spaces.GeometricJoin
public import TauCeti.Topology.Homotopy.Extension.Collapse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead

/-!
# Chapter 4: A topological interlude

Statements of Chapter 4 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003;
corrected 2nd printing 2008). A space `X` is `k`-connected (`k ≥ -1`) when
`TopologicalSpace.IsConnBelow (k + 1) X` holds: `X` is nonempty and `π_i(X, x)` is trivial for
`i ≤ k` and every `x`. Polyhedra of simplicial complexes are TauCeti's realizations
`K.Realization`; the polyhedron of a subcomplex `L` is the set of points whose support is a face of
`L`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopologicalSpace TopComb TopComb.Examples TauCeti
open AbstractSimplicialComplex
open scoped ContinuousMap

namespace UsingBorsukUlam

/-- **Proposition 4.1.5** (contracting a contractible subcomplex), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 70. Let `X = ‖K‖` and let `A ⊆ X` be the polyhedron of a subcomplex `L` of
`K`. If `A` is contractible, then `X / A` is homotopy equivalent to `X`. Here `X / A` is the target
of a quotient map `q` whose fibres are `A` and the single points outside `A`. -/
theorem proposition_4_1_5 {ι : Type*} (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι)
    [ContractibleSpace {x : K.Realization | x.1.support ∈ L}] {Y : Type*} [TopologicalSpace Y]
    (q : C(K.Realization, Y)) (hq : Topology.IsQuotientMap q)
    (hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ {x : K.Realization | x.1.support ∈ L} ∧
      y ∈ {x : K.Realization | x.1.support ∈ L}) :
    Nonempty (K.Realization ≃ₕ Y) :=
  ⟨(K.hasHomotopyExtensionProperty_setOf_support_mem L).collapseHomotopyEquiv hq hqA⟩

/-- **Lemma 4.1.7**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 71. If `X = ‖K‖` and `A` is
the polyhedron of a subcomplex `L` of `K`, the pair `(X, A)` has the homotopy extension property. -/
theorem lemma_4_1_7 {ι : Type*} (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) :
    HasHomotopyExtensionProperty {x : K.Realization | x.1.support ∈ L} :=
  K.hasHomotopyExtensionProperty_setOf_support_mem L

/-- **Proposition 4.2.4** (geometric join), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 75, for
compact `X`, `Y`. Let `X ⊆ U` and `Y ⊆ V` be compact subsets of `ℝⁿ`, where `U` and `V` are skew
affine subspaces (`U ∩ V = ∅` and the affine hull of `U ∪ V` has dimension `dim U + dim V + 1`).
Then the union `Z` of the segments `t x + (1 - t) y` (`x ∈ X`, `y ∈ Y`, `t ∈ [0, 1]`) is
homeomorphic to the join `X ∗ Y` (Definition 4.2.3, `TopComb.QuotientJoin`), through
`[(x, y, t)] ↦ t x + (1 - t) y`. -/
theorem proposition_4_2_4 {n : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin n))}
    {U V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hXU : X ⊆ U) (hYV : Y ⊆ V)
    (hUV : IsSkewPair U V) (hX : IsCompact X) (hY : IsCompact Y) :
    ∃ e : QuotientJoin X Y ≃ₜ segmentJoin X Y, ∀ (x : X) (y : Y) (t : unitInterval),
      (e (QuotientJoin.mk (x, y, t)) : EuclideanSpace ℝ (Fin n)) =
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin n)) + (1 - (t : ℝ)) • (y : EuclideanSpace ℝ (Fin n)) :=
  exists_homeomorph_segmentJoin hX hY hXU hYV hUV

/-- **Theorem 4.3.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 79. The sphere `Sⁿ` is
`(n - 1)`-connected and not `n`-connected. -/
theorem theorem_4_3_2 (n : ℕ) : IsConnBelow n (Sphere n) ∧ ¬ IsConnBelow (n + 1) (Sphere n) := by
  cases n with
  | zero =>
    refine ⟨(isConnBelow_zero _).mpr (sphere_nonempty 0), fun h => ?_⟩
    exact not_isNConnected_zero_sphere_zero (isConnBelow_succ_iff_isNConnected'.mp h)
  | succ m =>
    exact ⟨isConnBelow_succ_iff_isNConnected'.mpr (isNConnected_sphere m),
      fun h => not_isNConnected_succ_sphere m (isConnBelow_succ_iff_isNConnected'.mp h)⟩

/-- **Theorem 4.4.1** (Hurewicz), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 80. For `k ≥ 1`,
a space `X` is `k`-connected if and only if it is simply connected and its reduced integral homology
`H̃ᵢ(X)` vanishes for `i = 0, 1, …, k`. (The book assumes `X` nonempty; here both sides imply it.)
The statement is written for `k = n + 1`. -/
theorem theorem_4_4_1 (X : Type) [TopologicalSpace X] (n : ℕ) :
    IsConnBelow (n + 2) X ↔ SimplyConnectedSpace X ∧ ∀ i ≤ n + 1, Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj (TopCat.of X)) := by
  constructor
  · intro h
    exact ⟨(h.mono (by omega)).simplyConnectedSpace,
      fun i hi => IsConnBelow.isZero_reducedHomology h hi⟩
  · rintro ⟨_, h⟩
    exact isConnBelow_add_two_of_reducedHomology h

/-- **Proposition 4.4.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 80. A simplicial complex
`K` is `k`-connected if and only if its `(k + 1)`-skeleton is; written with `m = k + 1 ≥ 0`. -/
theorem proposition_4_4_2 {ι : Type*} (K : AbstractSimplicialComplex ι) (m : ℕ) :
    IsConnBelow m K.Realization ↔ IsConnBelow m (K.skeleton m).Realization :=
  isConnBelow_realization_iff_skeleton K m

/-- **Proposition 4.4.3** (connectivity of joins), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 81, for finite simplicial complexes. If `‖K‖` is `k`-connected and `‖L‖` is `l`-connected
(`k, l ≥ -1`), then `‖K * L‖` is `(k + l + 2)`-connected. Written with `a = k + 1` and `b = l + 1`,
so that `a + b + 1 = (k + l + 2) + 1`. -/
theorem proposition_4_4_3 {α β : Type} [Finite α] [Finite β] (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) {a b : ℕ} (hK : IsConnBelow a K.Realization)
    (hL : IsConnBelow b L.Realization) : IsConnBelow (a + b + 1) (K.join L).Realization :=
  isConnBelow_join hK hL

/-- **Proposition 4.4.3** (connectivity of join; CW complexes), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 81. If `X` is `k`-connected and `Y` is `l`-connected (`k, l ≥ -1`), where
`X` and `Y` are CW complexes, then the join `X * Y` (`QuotientJoin X Y`, Definition 4.2.3) is
`(k + l + 2)`-connected. Written with `a = k + 1` and `b = l + 1`. The CW structures record the
book's hypothesis; `TopComb.isConnBelow_quotientJoin` holds for all spaces. -/
theorem proposition_4_4_3_cw {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] [Topology.CWComplex (univ : Set X)] [Topology.CWComplex (univ : Set Y)] {a b : ℕ}
    (hX : IsConnBelow a X) (hY : IsConnBelow b Y) : IsConnBelow (a + b + 1) (QuotientJoin X Y) :=
  isConnBelow_quotientJoin hX hY

/-- **Proposition 4.4.3** (connectivity of join; triangulable spaces), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 81. If `X` is `k`-connected and `Y` is `l`-connected (`k, l ≥ -1`), where
`X` and `Y` are triangulable, then the join `X * Y` (`QuotientJoin X Y`) is `(k + l + 2)`-connected.
Written with `a = k + 1` and `b = l + 1`. -/
theorem proposition_4_4_3_triangulable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (_ : IsTriangulable.{0} X) (_ : IsTriangulable.{0} Y) {a b : ℕ} (hX : IsConnBelow a X)
    (hY : IsConnBelow b Y) : IsConnBelow (a + b + 1) (QuotientJoin X Y) :=
  isConnBelow_quotientJoin hX hY

open Nerve in
/-- **Theorem 4.4.4** (nerve theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 81. Let
`K₁, …, Kₙ` be subcomplexes of a finite simplicial complex `K` that cover `K`, and suppose that
every intersection of some of the `Kᵢ` is empty or has contractible polyhedron. Then the nerve of
the cover is homotopy equivalent to `K`. The nerve has as vertices the members `Kᵢ` that are not
empty (an empty member is not a vertex of the nerve). -/
theorem theorem_4_4_4 {α ι : Type*} [DecidableEq α] [Finite ι] {K : AbstractSimplicialComplex α}
    (hK : K.faces.Finite) (U : ι → PreAbstractSimplicialComplex α)
    (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex) (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (U i).faces).Nonempty →
      ContractibleSpace (Poly (⨅ i ∈ J, U i))) :
    Nonempty (K.Realization ≃ₕ
      (nerve (fun i : {i // (U i).faces.Nonempty} => (U i).faces) fun i => i.2).Realization) := by
  classical
  refine nonempty_homotopyEquiv_realization_nerve
    (U := fun i : {i // (U i).faces.Nonempty} => U i) hK (fun i => hUK i) (fun σ hσ => ?_)
    (fun i => i.2) fun τ hτ => ?_
  · obtain ⟨i, hi⟩ := hcover σ hσ
    exact ⟨⟨i, ⟨σ, hi⟩⟩, hi⟩
  · obtain ⟨hne, hint⟩ := hτ
    have h := hcontr (τ.image Subtype.val) (hne.image _)
      (by rwa [Finset.set_biInter_finset_image])
    rwa [Finset.iInf_finset_image] at h

end UsingBorsukUlam
