module

public import TopComb.EquivariantDiagonal.ManifoldComponents
public import TopComb.EquivariantDiagonal.ManifoldConnected
public import TopComb.EquivariantDiagonal.ManifoldFixedPoint

/-!
# The equivariant class of the diagonal of a manifold modulo two

Let `M` be a topological manifold of dimension `m ≥ 1` without boundary, that is, a Hausdorff space
with charts in a real normed space of dimension `m`. It is not assumed that `M` is compact,
connected, or second countable. Let the group with two elements act on `M × M` by the exchange of
the factors, and let `Δ` be the diagonal.

* `TopComb.EquivariantDiagonal.subsingleton_relHom_offDiag`: the homology of the pair
  `(M × M, (M × M) ∖ Δ)` with coefficients in `ℤ/2` is zero in degrees below `m`.
* `TopComb.EquivariantDiagonal.exists_isDiagonalCocycle`: there is a cocycle of degree `m` of this
  pair whose restriction to the pair `(M, M ∖ x)` under `y ↦ (x, y)` has a nonzero class, for every
  point `x`. The class of such a cocycle is unique (`IsDiagonalCocycle.cob_add`).
* `TopComb.EquivariantDiagonal.IsDiagonalCocycle.exists_isEquivCocycle`: every such cocycle is the
  component of degree `m` of an equivariant cocycle `f₀, …, f_m` of the pair, and `f₀` has the value
  one at every point `(x, x)`. The last statement says that the restriction of the equivariant
  class to the fixed point `(x, x)` is the class `t^m`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti TopComb TopComb.InvolutionDegree
open Module AlgebraicTopology Topology TopologicalSpace

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}

/-- The class of the restriction of a cocycle to an open subset is not zero in the cohomology of
the complement of a point if it is not zero before the restriction. -/
theorem not_cob_restrict [T1Space M] (hE : finrank ℝ E = m) (U : Opens M) (x : U)
    {φ : Cochain M m} (hφ : Van ({x.1}ᶜ : Set M) φ ∧ cobd m φ = 0) (h : ¬ Cob {x.1}ᶜ φ) :
    ¬ Cob {x}ᶜ (pull (openIncl U) φ) := by
  have hj : IsOpenEmbedding (openIncl U) := U.isOpen.isOpenEmbedding_subtypeVal
  have hpre : openIncl U ⁻¹' {x.1} = {x} := by
    ext v
    exact Subtype.ext_iff.symm
  have hm : MapsTo (openIncl U) ({x}ᶜ : Set U) ({x.1}ᶜ : Set M) := fun v hv h =>
    hv (Subtype.ext h)
  have h5 := isIso_localHomologyMap kk (openIncl U) hj hpre isClosed_singleton
    (singleton_subset_iff.2 ⟨x, rfl⟩) m
  rw [localHomologyMap_def] at h5
  have h6 := ((ConcreteCategory.isIso_iff_bijective _).1 h5).2
  intro h1
  let e := localHomologySingletonLinearEquiv kk hE (LinearEquiv.refl _ _) x.1
  have hne : e.symm 1 ≠ 0 := e.symm.map_ne_zero_iff.2 one_ne_zero
  have h2 := kronecker_eq_one hE x.1 (fun h4 => h ((cls_eq_zero_iff hφ).1 h4)) hne
  obtain ⟨ζ, hζ⟩ := h6 (e.symm 1)
  have h3 := congrArg (fun u => u.hom ζ) (TopPair.singularKronecker_naturality (R := kk) (M := kk)
    (prMap (openIncl U) hm) (ZMod 2) m (cls ({x.1}ᶜ : Set M) φ hφ))
  rw [map_cls _ hm φ hφ (pull_cocycle hm hφ), (cls_eq_zero_iff _).2 h1, map_zero] at h3
  have h4 : (0 : ZMod 2) = 1 := h3.trans ((congrArg _ hζ).trans h2)
  exact zero_ne_one h4

variable [T2Space M]

include E in
/-- **Vanishing below the dimension.** The cohomology modulo two of the pair
`(M × M, (M × M) ∖ Δ)` is zero in degrees below the dimension of `M`. -/
theorem acyclic_offDiag (hE : finrank ℝ E = m) (hm : 0 < m) {j : ℕ} (hj : j < m) :
    Acyclic (offDiag M) j := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  intro φ h1 h2
  refine cob_of_components h1 fun c => ?_
  have h3 := pull_cocycle (mapsTo_sqIncl (comp c)) ⟨h1, h2⟩
  exact acyclic_offDiag_of_connected (E := E) hE hm hj _ h3.1 h3.2

include E in
/-- **Vanishing below the dimension.** The homology modulo two of the pair
`(M × M, (M × M) ∖ Δ)` is zero in degrees below the dimension of `M`. -/
theorem subsingleton_relHom_offDiag (hE : finrank ℝ E = m) (hm : 0 < m) {j : ℕ} (hj : j < m) :
    Subsingleton (RelHom (offDiag M) j) := by
  have h1 := acyclic_iff.1 (acyclic_offDiag (M := M) hE hm hj)
  have h2 := ((pr (offDiag M)).singularCohomologyDualEquiv
    (k := ZMod 2) j).toEquiv.symm.subsingleton
  refine subsingleton_of_forall_eq 0 fun v => ?_
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) v).1 fun g => ?_
  rw [Subsingleton.elim g 0, LinearMap.zero_apply]

include E in
/-- **The class of the diagonal.** There is a relative cocycle of degree `m` modulo two of the pair
`(M × M, (M × M) ∖ Δ)` whose restrictions to the pairs `(M, M ∖ x)` have nonzero classes. -/
theorem exists_isDiagonalCocycle (hE : finrank ℝ E = m) (hm : 0 < m) :
    ∃ φ : Cochain (M × M) m, IsDiagonalCocycle φ := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  choose φ hφ using fun c : ConnectedComponents M =>
    exists_isDiagonalCocycle_of_connected (M := comp c) hE hm
  obtain ⟨ψ, h1, h2⟩ := exists_of_components φ fun c => (hφ c).van
  refine ⟨ψ, h1, eq_zero_of_components (VanishesOn.cobd h1) fun c => ?_, fun x hx => ?_⟩
  · rw [← cobd_pull, h2, (hφ c).cobd_eq]
  · let c := ConnectedComponents.mk x
    let x' : comp c := ⟨x, rfl⟩
    refine (hφ c).slice x' ?_
    have h3 := Cob.pull (f := openIncl (comp c)) (A := {x'}ᶜ) (B := {x}ᶜ)
      (fun v hv h => hv (Subtype.ext h)) hx
    rw [← h2 c, pull_pull]
    rwa [pull_pull] at h3

/-- The restriction of a diagonal cocycle to the square of a component. -/
theorem IsDiagonalCocycle.restrict (hE : finrank ℝ E = m)
    {φ : Cochain (M × M) m} (hφ : IsDiagonalCocycle φ) (U : Opens M) :
    IsDiagonalCocycle (EquivariantDiagonal.pull (sqIncl U) φ) := by
  have h1 := pull_cocycle (mapsTo_sqIncl U) ⟨hφ.van, hφ.cobd_eq⟩
  refine ⟨h1.1, h1.2, fun x => ?_⟩
  have h2 := not_cob_restrict hE U x (pull_cocycle (mapsTo_slice x.1) ⟨hφ.van, hφ.cobd_eq⟩)
    (hφ.slice x.1)
  rw [pull_pull]
  rwa [pull_pull] at h2

omit [T2Space M] in
theorem IsDiagonalCocycle.not_cob [Nonempty M] {φ : Cochain (M × M) m}
    (hφ : IsDiagonalCocycle φ) : ¬ Cob (offDiag M) φ := fun h =>
  hφ.slice (Classical.arbitrary M) (Cob.pull (mapsTo_slice _) h)

include E in
/-- **Uniqueness of the class of the diagonal.** Two diagonal cocycles are cohomologous. -/
theorem IsDiagonalCocycle.cob_add (hE : finrank ℝ E = m) (hm : 0 < m)
    {φ ψ : Cochain (M × M) m} (hφ : IsDiagonalCocycle φ) (hψ : IsDiagonalCocycle ψ) :
    Cob (offDiag M) (φ + ψ) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  refine cob_of_components (VanishesOn.add hφ.van hψ.van) fun c => ?_
  have h1 := hφ.restrict hE (comp c)
  have h2 := hψ.restrict hE (comp c)
  have h3 : Van (offDiag (comp c)) (EquivariantDiagonal.pull (sqIncl (comp c)) φ) ∧ cobd m
    (EquivariantDiagonal.pull (sqIncl (comp c)) φ) = 0 := ⟨h1.van, h1.cobd_eq⟩
  have h4 : Van (offDiag (comp c)) (EquivariantDiagonal.pull (sqIncl (comp c)) ψ) ∧ cobd m
    (EquivariantDiagonal.pull (sqIncl (comp c)) ψ) = 0 := ⟨h2.van, h2.cobd_eq⟩
  rw [pull_add]
  refine (cls_eq_zero_iff ⟨VanishesOn.add h3.1 h4.1, by rw [map_add, h3.2, h4.2, add_zero]⟩).1 ?_
  rw [cls_add h3 h4, eq_of_ne_zero_of_connected (E := E) hE hm
    (fun h => h1.not_cob ((cls_eq_zero_iff h3).1 h))
    (fun h => h2.not_cob ((cls_eq_zero_iff h4).1 h))]
  exact SmithComplex.add_self _

include E in
/-- **The class of the diagonal is invariant** under the exchange of the factors. -/
theorem IsDiagonalCocycle.cob_add_swap (hE : finrank ℝ E = m) (hm : 0 < m)
    {φ : Cochain (M × M) m} (hφ : IsDiagonalCocycle φ) :
    Cob (offDiag M) (φ + EquivariantDiagonal.pull (swapMap M) φ) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have h0 := pull_cocycle (mapsTo_swapMap M) ⟨hφ.van, hφ.cobd_eq⟩
  refine cob_of_components (VanishesOn.add hφ.van h0.1) fun c => ?_
  have h1 := hφ.restrict hE (comp c)
  have h3 : Van (offDiag (comp c)) (EquivariantDiagonal.pull (sqIncl (comp c)) φ) ∧ cobd m
    (EquivariantDiagonal.pull (sqIncl (comp c)) φ) = 0 := ⟨h1.van, h1.cobd_eq⟩
  have h4 := pull_cocycle (mapsTo_swapMap (comp c)) h3
  have h5 : EquivariantDiagonal.pull (sqIncl (comp c)) (φ + EquivariantDiagonal.pull (swapMap M) φ)
      = EquivariantDiagonal.pull (sqIncl (comp c)) φ + EquivariantDiagonal.pull (swapMap (comp c))
        (EquivariantDiagonal.pull (sqIncl (comp c)) φ) := by
    rw [pull_add, pull_pull, pull_pull]
    rfl
  rw [h5]
  refine (cls_eq_zero_iff ⟨VanishesOn.add h3.1 h4.1, by rw [map_add, h3.2, h4.2, add_zero]⟩).1 ?_
  rw [cls_add h3 h4, eq_of_ne_zero_of_connected (E := E) hE hm
    (fun h => h1.not_cob ((cls_eq_zero_iff h3).1 h)) (fun h => h1.not_cob ?_)]
  · exact SmithComplex.add_self _
  · have h6 := Cob.pull (mapsTo_swapMap (comp c)) ((cls_eq_zero_iff h4).1 h)
    rwa [pull_involutive fun z => Prod.swap_swap z] at h6

include E in
/-- **The equivariant class of the diagonal.** Every cocycle `φ` of degree `m` modulo two of the
pair `(M × M, (M × M) ∖ Δ)` that represents the class of the diagonal is the component of degree `m`
of an equivariant cocycle `f₀, …, f_m` of this pair for the exchange of the factors, and the value
of `f₀` at every fixed point `(x, x)` is one. -/
theorem IsDiagonalCocycle.exists_isEquivCocycle (hE : finrank ℝ E = m) (hm : 0 < m)
    {φ : Cochain (M × M) m} (hφ : IsDiagonalCocycle φ) :
    ∃ f, IsEquivCocycle (swapMap M) (offDiag M) m f ∧ f m = φ ∧ ∀ x : M, f 0 (pt (x, x)) = 1 := by
  obtain ⟨f, hf, rfl⟩ := EquivariantDiagonal.exists_isEquivCocycle (fun z => Prod.swap_swap z)
    (mapsTo_swapMap M) (fun j hj => acyclic_offDiag hE hm hj) hφ.van hφ.cobd_eq
    (hφ.cob_add_swap hE hm)
  refine ⟨f, hf, rfl, fun x => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact hf.apply_diagonal_eq_one hE x (hφ.slice x)

end TopComb.EquivariantDiagonal
