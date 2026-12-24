module

public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TopComb.CW.SubcomplexVanKampen
public import TopComb.Connectivity.Bridge
public import TopComb.Index.Conn

/-!
# Chapter 6, Section 7: the theorems of van Kampen, Hurewicz and Whitehead

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.7, pp. 97–100.

`TopComb.ConnGE X k` says that `X` is `k`-connected, for an integer `k`. A CW complex is a Hausdorff
space `X` with a structure `CWComplex (Set.univ : Set X)` of Mathlib. The theorems that compare
homotopy with homology are stated for spaces in the lowest universe.
-/

@[expose] public section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TopComb TopologicalSpace
open scoped ContinuousMap Topology.Homotopy

universe u v

namespace CombinatorialAlgebraicTopology

section VanKampen

variable {X : Type v} [TopologicalSpace X]

/-- **Theorem 6.22(1)** (p. 97), van Kampen's theorem, with the diagram **(6.3)**. Let `X` be the
union of the open subspaces `A` and `B`, let `A`, `B` and `A ∩ B` be path-connected, and let the
base point `x` lie in `A ∩ B`. Then `π₁(X, x)` is the colimit of the diagram
`π₁(A, x) ← π₁(A ∩ B, x) → π₁(B, x)` of the maps induced by the inclusions. -/
theorem theorem_6_22_1 {A B : Set X} (hAo : IsOpen A) (hBo : IsOpen B) (h : A ∪ B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) {x : X}
    (hxA : x ∈ A) (hxB : x ∈ B) :
    IsPushout (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_left ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_right ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupVal x hxA)) (GrpCat.ofHom (fundamentalGroupVal x hxB)) :=
  TauCeti.isPushout_fundamentalGroup (by rw [hAo.interior_eq, hBo.interior_eq, h]) hA hB hAB hxA hxB

/-- **Theorem 6.22(2)** (p. 98), van Kampen's theorem for several subspaces. Let `X` be covered by
open subspaces `A i` that contain the base point `x`, and let the intersections of at most three of
them be path-connected. Then `π₁(X, x)` is the colimit of the diagram of the fundamental groups of
all finite intersections, with the maps induced by the inclusions. The cover need not be finite. -/
theorem theorem_6_22_2 {ι : Type v} (A : ι → Set X) (x : X) (hx : ∀ i, x ∈ A i)
    (hA : ∀ i, IsOpen (A i)) (hcov : ⋃ i, A i = univ)
    (hpc : ∀ i j k, IsPathConnected (A i ∩ A j ∩ A k)) :
    Nonempty (IsColimit (fundamentalGroupCocone A x hx)) :=
  nonempty_isColimit_fundamentalGroupCocone A x hx hA hcov hpc

/-- **Definition 6.24** (p. 98): a space is simply connected if and only if it is path-connected and
its fundamental group, at any base point, is trivial. -/
theorem definition_6_24 :
    SimplyConnectedSpace X ↔
      PathConnectedSpace X ∧ ∀ x : X, Subsingleton (FundamentalGroup X x) :=
  TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup

end VanKampen

/-- **Example 6.26** (pp. 98–99): the fundamental group of the projective plane is `ℤ₂`. -/
theorem example_6_26 (x : TauCeti.RealProjectiveSpace 2) :
    Nonempty (FundamentalGroup (TauCeti.RealProjectiveSpace 2) x ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq (p := 2)
    (TauCeti.RealProjectiveSpace.card_fundamentalGroup_of_two_le 2 le_rfl x) (by simp)⟩

/-- **Definition 6.27** (p. 99): for `k ≥ 1`, a path-connected space is `k`-connected if and only if
its homotopy groups `π₁, …, π_k`, at any base point, are trivial. -/
theorem definition_6_27 {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (k : ℕ) :
    ConnGE X k ↔ ∀ n, 1 ≤ n → n ≤ k → ∀ x : X, Subsingleton (π_ n X x) := by
  rw [connGE_natCast_iff, isNConnected_def]
  refine ⟨fun h n _ hn x => h.2 n hn x, fun h => ⟨inferInstance, fun n hn x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
  · exact h n h0 hn x

/-- **Definition 6.27** (p. 99), the conventions for small numbers: `1`-connected means simply
connected, `0`-connected means path-connected, `(-1)`-connected means nonempty, and every space is
`(-2)`-connected. -/
theorem definition_6_27_small {X : Type u} [TopologicalSpace X] :
    (ConnGE X 1 ↔ SimplyConnectedSpace X) ∧ (ConnGE X 0 ↔ PathConnectedSpace X) ∧
      (ConnGE X (-1) ↔ Nonempty X) ∧ ConnGE X (-2) := by
  refine ⟨?_, connGE_zero_iff, connGE_neg_one_iff, connGE_of_le_neg_two le_rfl⟩
  rw [← isConnBelow_two_iff_simplyConnectedSpace, ← connGE_sub_one_iff]
  norm_num

section Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- **Theorem 6.28** (p. 99), the Hurewicz theorem, first part. If `X` is simply connected and its
reduced integral homology groups vanish in the degrees `0, …, k`, then `X` is `k`-connected. This
holds for all spaces. -/
theorem theorem_6_28_connected [SimplyConnectedSpace X] (k : ℕ)
    (h : ∀ i ≤ k, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
      (TopCat.of X))) : ConnGE X k := by
  cases k with
  | zero => exact connGE_zero_iff.2 inferInstance
  | succ n =>
    rw [connGE_natCast_iff, ← isConnBelow_succ_iff_isNConnected']
    exact isConnBelow_add_two_of_reducedHomology h

/-- **Theorem 6.28** (p. 99), the Hurewicz theorem, second part. If `X` is `(k - 1)`-connected for
some `k ≥ 2`, then its reduced integral homology vanishes in the degrees `0, …, k - 1`, and
`H_k(X; ℤ)` is isomorphic to `π_k(X)`. The number `k` is written as `n + 2`. This holds for all
spaces. -/
theorem theorem_6_28 (n : ℕ) (hX : ConnGE X (n + 1 : ℕ)) :
    (∀ i ≤ n + 1, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
      (TopCat.of X))) ∧
    ∀ x : X, Nonempty (Additive (π_ (n + 2) X x) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) : ModuleCat ℤ)) := by
  have hN := connGE_natCast_iff.1 hX
  refine ⟨fun i hi => TopComb.IsConnBelow.isZero_reducedHomology
    (isConnBelow_succ_iff_isNConnected'.2 hN) hi,
    fun x => ⟨HomotopyGroup.hurewiczAddEquiv fun k hk => ?_⟩⟩
  exact hN.subsingleton_homotopyGroup (Nat.lt_succ_iff.1 hk) x

end Hurewicz

/-- **Theorem 6.31** (p. 100), Whitehead's theorem. Let `X` and `Y` be path-connected CW complexes
and `φ : X → Y` a continuous map that induces isomorphisms on all homotopy groups, at one base
point. Then `φ` is a homotopy equivalence. The map need not be cellular. -/
theorem theorem_6_31 {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [PathConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [PathConnectedSpace Y] (φ : C(X, Y)) (x : X)
    (h : ∀ n, Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) φ (rfl : φ x = φ x))) :
    ∃ e : X ≃ₕ Y, e.toFun = φ :=
  (ContinuousMap.isWeakHomotopyEquivalence_iff_exists_homotopyEquiv φ).1
    (ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ rfl h)

/-- **Corollary 6.32** (p. 100): a path-connected CW complex whose homotopy groups are all trivial
is contractible. -/
theorem corollary_6_32 {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [PathConnectedSpace X] (x : X) (h : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) :
    ContractibleSpace X :=
  TauCeti.contractibleSpace_of_subsingleton_homotopyGroup x h

section Homology

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [SimplyConnectedSpace X] [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  [SimplyConnectedSpace Y]

/-- **Corollary 6.33** (p. 100): a simply connected CW complex whose reduced integral homology
groups are all trivial is contractible. -/
theorem corollary_6_33
    (h : ∀ i, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
      (TopCat.of X))) : ContractibleSpace X := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine corollary_6_32 x fun n => ?_
  exact (connGE_natCast_iff.1 (theorem_6_28_connected (X := X) (n + 1) fun i _ =>
    h i)).subsingleton_homotopyGroup le_rfl x

/-- **Proposition 6.34** (p. 100): a map between simply connected CW complexes that induces
isomorphisms on all integral homology groups is a homotopy equivalence. -/
theorem proposition_6_34 (φ : C(X, Y))
    (h : ∀ n : ℕ, Function.Bijective (φ.singularHomologyMap ℤ n)) :
    ∃ e : X ≃ₕ Y, e.toFun = φ :=
  (ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int φ).2 fun n _ => h n

end Homology

end CombinatorialAlgebraicTopology
