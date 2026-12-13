module

public import TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Torsion
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.Algebra.Module.Torsion.Localization
public import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import TauCeti.AlgebraicTopology.PathComponent
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

/-!
# The rational Hurewicz theorem in a range

**Theorem** (Serre). Let `Y` be a simply connected space with `Hᵢ(Y; ℚ) = 0` for `1 ≤ i ≤ N`.
Then every homotopy group `πᵢ(Y)`, `1 ≤ i ≤ N`, is a torsion group, that is `πᵢ(Y) ⊗ ℚ = 0`
(`TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology`). No finite generation and no
CW structure is assumed.

This is the rational analogue of Tau Ceti's mod-two vanishing theorem
(`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`), and the proof
follows it, one homotopy group at a time, along the Whitehead tower.

* **Rational coefficients.** `Hₙ(X; ℚ) = 0` makes `Hₙ(X; ℤ)` a torsion group: `ℚ` is flat over
  `ℤ`, so `ℚ ⊗ Hₙ(X; ℤ) ≅ Hₙ(X; ℚ)`
  (`TopComb.isAddTorsion_singularHomology_int_of_subsingleton_rat`).
* **First homotopy group.** For an `(n + 1)`-connected space, the Hurewicz isomorphism
  `πₙ₊₂ ≅ Hₙ₊₂(·; ℤ)` makes `πₙ₊₂` torsion as soon as `Hₙ₊₂(·; ℚ) = 0`
  (`TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat`).
* **Eilenberg–Mac Lane spaces of torsion groups are rationally acyclic.** For `K(A, 1)` this is
  the vanishing of the rational group homology of a torsion abelian group (Tau Ceti's
  `TauCeti.subsingleton_groupHomology_of_forall_isUnit_addOrderOf`); for `K(A, n + 1)` it follows
  through the based path fibration, whose fibres are `K(A, n)` spaces
  (`TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf`).
  The statement is proved for any commutative coefficient ring `k` in which the orders of the
  elements of `A` are units.
* **One step up the tower.** The projection `Z⟨n⟩ → Z` of the `n`-connected cover is a Serre
  fibration with `K(πₙ(Z), n - 1)` fibres; if `πₙ(Z)` is torsion, it is a rational homology
  isomorphism in *every* degree (`TopComb.isIso_singularHomologyMap_nConnectedCoverProj_rat`). So
  the vanishing of `Hᵢ(·; ℚ)` for `i ≤ N` passes to the cover. This is why the truncation to the
  range `i ≤ N` costs nothing: at each stage only the torsion of the one group being killed is
  used, and it is available as long as its degree is at most `N`.
* **The induction** along the tower, replacing each stage by its CW approximation (Hausdorff), as
  in Tau Ceti's mod-two theorem.

## Main results

* `TopComb.isAddTorsion_singularHomology_int_of_subsingleton_rat`: `Hₙ(X; ℚ) = 0` implies that
  `Hₙ(X; ℤ)` is torsion.
* `TopComb.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf`:
  a `K(A, n)` space is `k`-acyclic when the orders of the elements of `A` are units of `k`.
* `TopComb.isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion`: a Serre
  fibration with `K(A, n)` fibres, `A` torsion, is a rational homology isomorphism.
* `TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology`: **the rational Hurewicz
  theorem in a range**.
* `TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology_pathComponent`: the same for
  the path component of a point with trivial fundamental group.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.1–4.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology MonoidalCategory TauCeti

open scoped Topology Topology.Homotopy

namespace TopComb

/-! ### Rational and integral homology -/

/-- **Rational acyclicity in one degree makes integral homology torsion.** If `Hₙ(X; ℚ) = 0`,
then `Hₙ(X; ℤ)` is a torsion group: since `ℚ` is flat over `ℤ`, `ℚ ⊗ Hₙ(X; ℤ) ≅ Hₙ(X; ℚ)`. -/
theorem isAddTorsion_singularHomology_int_of_subsingleton_rat (X : TopCat.{0}) (n : ℕ)
    (h : Subsingleton (((singularChains ℚ).obj X).homology n)) :
    IsAddTorsion (((singularChains ℤ).obj X).homology n) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  -- `ℚ ⊗ Hₙ(X; ℤ) ≅ Hₙ(X; ℚ ⊗ ℤ) ≅ Hₙ(X; ℚ)`, the last as `ℤ`-modules.
  let e₁ := (Functor.singularHomologyFunctorObjCompIso (tensorLeft (ModuleCat.of ℤ ℚ))
    (ModuleCat.of ℤ ℤ) n).app X
  let e₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (TensorProduct.rid ℤ ℚ).toModuleIso).app X
  let e₃ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ℚ) ℚ).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)) (ModuleCat.of ℚ ℚ) n).app X).symm
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ) ⋙
      ModuleCat.restrictScalars (algebraMap ℤ ℚ)).obj X) := h
  have := (e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv.toEquiv.subsingleton
  rw [Functor.comp_obj, singularHomologyFunctor_obj_obj] at this
  have ht : Module.IsTorsion ℤ (((singularChains ℤ).obj X).homology n) :=
    (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ).2 this
  intro x
  obtain ⟨⟨a, ha⟩, hax⟩ := @ht x
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
  rwa [← int_smul_eq_zsmul]

/-- **The first possible homotopy group.** If all homotopy groups `πₖ`, `k < n + 2`, of `X`
vanish and `Hₙ₊₂(X; ℚ) = 0`, then `πₙ₊₂(X)` is a torsion group. -/
theorem isAddTorsion_homotopyGroup_of_subsingleton_rat {X : Type} [TopologicalSpace X] {x : X}
    {n : ℕ} (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hn : Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology (n + 2))) :
    IsAddTorsion (Additive (HomotopyGroup (Fin (n + 2)) X x)) := by
  have h := isAddTorsion_singularHomology_int_of_subsingleton_rat (TopCat.of X) (n + 2) hn
  let e := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hX
  exact IsAddTorsion.of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective h

/-! ### Eilenberg–Mac Lane spaces of torsion groups -/

namespace IsEilenbergMacLaneSpace

variable (k : Type) [CommRing k]

/-- A Serre fibration whose fibres are `K(G, n)` spaces induces isomorphisms on `k`-homology, as
soon as `K(G, n)` spaces have no positive-degree `k`-homology. -/
theorem isIso_singularHomologyMap_of_fiber {G : Type} [Group G] {n : ℕ} [NeZero n]
    {E B : _root_.TopCat.{0}} {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hfib : ∀ b, ∃ y, TauCeti.IsEilenbergMacLaneSpace G n (p.fiber b) y)
    (hK : ∀ {X : Type} [TopologicalSpace X] {x : X}, TauCeti.IsEilenbergMacLaneSpace G n X x →
      ∀ i, Subsingleton (((singularChains k).obj (_root_.TopCat.of X)).homology (i + 1)))
    (i : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)).map p) :=
  TauCeti.TopCat.isIso_singularHomologyMap_of_isZero_fiber hp k i
    (fun b ↦ (hfib b).choose_spec.pathConnectedSpace) fun b q hq0 _ ↦ by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      rw [singularHomologyFunctor_obj_obj]
      exact ModuleCat.isZero_iff_subsingleton.2 (hK (hfib b).choose_spec q)

/-- The induction on the degree, through the based path fibration. -/
private theorem subsingleton_singularHomology_of_forall_isUnit_addOrderOf_succ {A : Type}
    [AddCommGroup A] (hA : ∀ a : A, IsUnit (addOrderOf a : k)) (j : ℕ) :
    ∀ {X : Type} [TopologicalSpace X] {x : X},
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) X x →
        ∀ i, Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1)) := by
  induction j with
  | zero =>
    intro X _ x hX i
    have := subsingleton_groupHomology_of_forall_isUnit_addOrderOf k hA i
    exact ((isEilenbergMacLaneSpace_one_iff.1 hX).nonempty_singularHomologyIsoGroupHomology k
      (i + 1)).some.toLinearEquiv.toEquiv.subsingleton
  | succ j ih =>
    intro X _ x hX i
    have := hX.pathConnectedSpace
    -- The based path fibration `P → X`, sending a path ending at `x` to its starting point.
    let p : TopCat.of (MappingPathFiber (ContinuousMap.id X) x) ⟶ TopCat.of X :=
      TopCat.ofHom (MappingPathFiber.proj _ x)
    have hp : TauCeti.TopCat.serreFibrations p :=
      (MappingPathFiber.isHurewiczFibration_proj.{0} _ _).mem_serreFibrations
    -- Every fibre is homotopy equivalent to the loop space, a `K(A, j + 1)` space.
    have hfib (b : X) :
        ∃ y, TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (j + 1) (p.fiber b) y :=
      hX.exists_fiber_mappingPathFiberProj (ContinuousMap.id X) x b
    have := isIso_singularHomologyMap_of_fiber k hp hfib ih (i + 1)
    -- The total space is contractible, so its positive-degree homology vanishes.
    rw [← subsingleton_singularChains_homology_iff_of_isIso k p (i + 1),
      ← singularHomologyFunctor_obj_obj]
    infer_instance

/-- **`K(A, n)` spaces are `k`-acyclic when the element orders of `A` are units of `k`.** If the
order of every element of the abelian group `A` is a unit of the commutative ring `k` (for
instance `A` torsion and `k = ℚ`), then every `K(A, n)` space, `n ≥ 1`, has no homology in
positive degrees with coefficients in `k`. -/
theorem subsingleton_singularHomology_of_forall_isUnit_addOrderOf {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, IsUnit (addOrderOf a : k)) {n : ℕ} [NeZero n] {X : Type}
    [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) (i : ℕ) :
    Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact subsingleton_singularHomology_of_forall_isUnit_addOrderOf_succ k hA j hX i

end IsEilenbergMacLaneSpace

/-- In `ℚ`, the order of every element of a torsion abelian group is a unit. -/
theorem isUnit_addOrderOf_rat_of_isAddTorsion {A : Type} [AddCommGroup A] (hA : IsAddTorsion A)
    (a : A) : IsUnit (addOrderOf a : ℚ) :=
  isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (addOrderOf_pos_iff.2 (hA a)).ne')

/-- **A Serre fibration with `K(A, n)` fibres, `A` torsion, is a rational homology isomorphism**,
in every degree. -/
theorem isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion {A : Type}
    [AddCommGroup A] (hA : IsAddTorsion A) {n : ℕ} [NeZero n] {E B : _root_.TopCat.{0}}
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hfib : ∀ b, ∃ y, TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n (p.fiber b) y)
    (i : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).map p) :=
  IsEilenbergMacLaneSpace.isIso_singularHomologyMap_of_fiber ℚ hp hfib
    (IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_forall_isUnit_addOrderOf ℚ
      (isUnit_addOrderOf_rat_of_isAddTorsion hA)) i

/-! ### The Whitehead tower -/

/-- **The `n`-connected cover kills a torsion group without changing rational homology.** Let `X`
be a Hausdorff, path-connected space whose homotopy groups `πₖ` vanish for `1 ≤ k < m + 2`. If
`πₘ₊₂(X)` is a torsion group, the projection `X⟨m + 2⟩ → X` of the `(m + 2)`-connected cover
induces isomorphisms on rational homology in every degree. -/
theorem isIso_singularHomologyMap_nConnectedCoverProj_rat (X : TopCat.{0}) [T2Space X]
    [PathConnectedSpace X] (x : X) (m : ℕ)
    (hX : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k X x))
    (hπ : IsAddTorsion (Additive (π_ (m + 2) X x))) (i : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).map
      (nConnectedCoverProj (m + 2) X x)) :=
  isIso_singularHomologyMap_of_isEilenbergMacLaneSpace_fiber_of_isAddTorsion (n := m + 1) hπ
    (serreFibrations_nConnectedCoverProj (m + 2) X x)
    (fun b ↦ (isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX b).imp fun _ h ↦
      h.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) i

/-- The first possible homotopy group, in the form used by the induction: the homotopy group
`πₙ₊₂` of an `(n + 1)`-connected space with `Hₙ₊₂(·; ℚ) = 0` is torsion. -/
private theorem isAddTorsion_homotopyGroup_of_connected
    {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z) (n : ℕ)
    (hZ : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z))
    (hZℚ : Subsingleton (((singularChains ℚ).obj (TopCat.of Z)).homology (n + 2))) :
    IsAddTorsion (Additive (π_ (n + 2) Z z)) := by
  refine isAddTorsion_homotopyGroup_of_subsingleton_rat (fun k hk ↦ ?_) hZℚ
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
  · exact hZ k hk0 hk

/-- The induction along the Whitehead tower: for an `(n + 1)`-connected space `Z` with
`Hᵢ₊₁(Z; ℚ) = 0` for `i + 1 ≤ N`, every homotopy group `π_{M + 2}` with `n ≤ M` and `M + 2 ≤ N`
is torsion. The degree is `M = n + d`, by induction on `d`. -/
private theorem isAddTorsion_homotopyGroup_of_add (N d : ℕ) :
    ∀ (n : ℕ) {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z),
      (∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k Z z)) →
      (∀ i, i + 1 ≤ N →
        Subsingleton (((singularChains ℚ).obj (TopCat.of Z)).homology (i + 1))) →
        ∀ M, M = n + d → M + 2 ≤ N → IsAddTorsion (Additive (π_ (M + 2) Z z)) := by
  induction d with
  | zero =>
    intro n Z _ _ z hZ hZℚ M hM hMN
    rw [hM]
    exact isAddTorsion_homotopyGroup_of_connected z n hZ (hZℚ (n + 1) (by omega))
  | succ d ih =>
    intro n Z _ _ z hZ hZℚ M hM hMN
    rw [hM]
    -- Replace `Z` by its CW approximation `X`, which is Hausdorff.
    let X := cwApproximation (TopCat.of Z) z
    let f := (cwApproximationMap (TopCat.of Z) z).hom
    let x₀ := cwApproximationBasepoint (TopCat.of Z) z
    have hf : f.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    -- `f` identifies the homotopy groups of `X` at `x₀` with those of `Z` at `z`.
    let e (k : ℕ) [NeZero k] : π_ k X x₀ ≃* π_ k Z z :=
      MulEquiv.ofBijective
        (HomotopyGroup.mapHom f (cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z))
        ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (hf.bijective k x₀))
    have hX : ∀ k, k ≠ 0 → k < n + 2 → Subsingleton (π_ k X x₀) := fun k hk0 hk ↦ by
      have : NeZero k := ⟨hk0⟩
      have := hZ k hk0 hk
      exact (e k).toEquiv.subsingleton
    -- `f` is a homology isomorphism, so `X` has the rational homology of `Z`.
    have hXℚ (i : ℕ) (hi : i + 1 ≤ N) :
        Subsingleton (((singularChains ℚ).obj X).homology (i + 1)) := by
      have := hf.isIso_singularHomologyMap (ModuleCat.of ℚ ℚ) (i + 1)
      exact (subsingleton_singularChains_homology_iff_of_isIso _
        (cwApproximationMap (TopCat.of Z) z) _).2 (hZℚ i hi)
    -- `πₙ₊₂(X)` is torsion, so the `(n + 2)`-connected cover `C` of `X` has the rational
    -- homology of `X`; it is `(n + 2)`-connected.
    have hπ : IsAddTorsion (Additive (π_ (n + 2) X x₀)) :=
      isAddTorsion_homotopyGroup_of_connected x₀ n hX (hXℚ (n + 1) (by omega))
    let C := nConnectedCover (n + 2) X x₀
    let c₀ := nConnectedCoverBasepoint (n + 2) X x₀
    have hC : ∀ k, k ≠ 0 → k < n + 1 + 2 → Subsingleton (π_ k C c₀) := fun k _ hk ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) X x₀ c₀
        (by omega)
    have hCℚ (i : ℕ) (hi : i + 1 ≤ N) :
        Subsingleton (((singularChains ℚ).obj (TopCat.of C)).homology (i + 1)) := by
      have := isIso_singularHomologyMap_nConnectedCoverProj_rat X x₀ n hX hπ (i + 1)
      exact (subsingleton_singularChains_homology_iff_of_isIso _
        (nConnectedCoverProj (n + 2) X x₀) _).2 (hXℚ i hi)
    -- The cover has the homotopy groups of `X`, hence of `Z`, above dimension `n + 2`.
    have hCπ := ih (n + 1) c₀ hC hCℚ (n + (d + 1)) (by omega) (by omega)
    let e' := ((nConnectedCoverHomotopyGroupMulEquiv (n + 2) X x₀ (n + (d + 1) + 2)
      (by omega)).trans (e _)).toAdditive
    exact IsAddTorsion.of_surjective (f := e'.toAddMonoidHom) e'.surjective hCπ

/-- **The rational Hurewicz theorem in a range** (Serre). Let `Y` be a simply connected space
with `Hᵢ(Y; ℚ) = 0` for `1 ≤ i ≤ N`. Then the homotopy groups `πᵢ(Y)`, `1 ≤ i ≤ N`, are torsion
groups: `πᵢ(Y) ⊗ ℚ = 0`. No finite generation or CW structure is assumed. -/
theorem isAddTorsion_homotopyGroup_of_subsingleton_rat_homology {Y : Type}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {N : ℕ}
    (hY : ∀ i, i + 1 ≤ N →
      Subsingleton (((singularChains ℚ).obj (TopCat.of Y)).homology (i + 1)))
    (y : Y) (n : ℕ) (hn : n + 1 ≤ N) : IsAddTorsion (Additive (π_ (n + 1) Y y)) := by
  rcases n with _ | n
  · -- `π₁(Y)` is trivial.
    have : Subsingleton (π_ 1 Y y) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    intro a
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨1, one_pos, Subsingleton.elim _ _⟩
  · -- `Y` is `1`-connected: its fundamental group is trivial.
    have h₁ (k : ℕ) (hk0 : k ≠ 0) (hk : k < 2) : Subsingleton (π_ k Y y) := by
      obtain rfl : k = 1 := by omega
      exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    exact isAddTorsion_homotopyGroup_of_add N n 0 y h₁ hY n (Nat.zero_add n).symm (by omega)

/-- **The rational Hurewicz theorem in a range, for a path component.** If the fundamental group
of `Y` at `y` is trivial and the path component of `y` has `Hᵢ(·; ℚ) = 0` for `1 ≤ i ≤ N`, then
the homotopy groups `πᵢ(Y, y)`, `1 ≤ i ≤ N`, are torsion groups. -/
theorem isAddTorsion_homotopyGroup_of_subsingleton_rat_homology_pathComponent {Y : Type}
    [TopologicalSpace Y] (y : Y) [Subsingleton (FundamentalGroup Y y)] {N : ℕ}
    (hY : ∀ i, i + 1 ≤ N → Subsingleton
      (((singularChains ℚ).obj (TopCat.of (pathComponent y))).homology (i + 1)))
    (n : ℕ) (hn : n + 1 ≤ N) : IsAddTorsion (Additive (π_ (n + 1) Y y)) :=
  have := (simplyConnectedSpace_pathComponent_iff y).2 ‹_›
  let e := (HomotopyGroup.subtypeValMulEquivOfPathComponentSubset (N := Fin (n + 1))
    (x := pathComponentSelf y) (x' := y) subset_rfl rfl).toAdditive
  IsAddTorsion.of_surjective (f := e.toAddMonoidHom) e.surjective
    (isAddTorsion_homotopyGroup_of_subsingleton_rat_homology hY (pathComponentSelf y) n hn)

end TopComb
