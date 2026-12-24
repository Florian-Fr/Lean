module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The homology of the fibres of a locally trivial map

Let `q : E → X` be locally trivial with fibre `F` over a connected, locally path connected space.
The inclusions of the fibres over two points of a path connected part of a chart differ by a
homeomorphism of the fibres and a homotopy. So if the inclusion of one fibre is an isomorphism in
singular homology, the inclusion of every fibre is. This is used for the orbit map of the nonfixed
points in G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.2.1(c) (p. 230).

## Main results

* `TopComb.bijective_singularHomologyMap_of_restrictScalars`: a homology isomorphism with
  coefficients in the abelian group `k` is one over the ring `k`.
* `TopComb.chartFiberHomeomorph`: a chart identifies the model fibre with the fibre over a point.
* `TopComb.bijective_singularHomologyMap_fiber`: the inclusion of every fibre is a homology
  isomorphism if that of one fibre is.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Set Topology

namespace TopComb

/-- **A homology isomorphism with coefficients in the abelian group `k` is one over the ring `k`.**
-/
theorem bijective_singularHomologyMap_of_restrictScalars (k : Type) [CommRing k] (n : ℕ)
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    (h : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      ((ModuleCat.restrictScalars.{0} (algebraMap ℤ k)).obj (ModuleCat.of k k))).map
        (TopCat.ofHom f))) :
    Function.Bijective (ContinuousMap.singularHomologyMap k n f) := by
  have h' : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k) ⋙
      ModuleCat.restrictScalars.{0} (algebraMap ℤ k)).map (TopCat.ofHom f)) :=
    (NatIso.isIso_map_iff (Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ k)) (ModuleCat.of k k) n) _).2 h
  rw [Functor.comp_map] at h'
  have h₂ := isIso_of_reflects_iso
    (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map (TopCat.ofHom f))
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ k))
  exact (ConcreteCategory.isIso_iff_bijective _).1 h₂

variable {E X F : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace F]

/-- **The inclusion of a fibre** `q⁻¹(x) → E` of a map `q : E → X`. -/
def fiberInclusion (q : E → X) (x : X) : C(q ⁻¹' {x}, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {q : E → X} {V : Set X}

/-- **The fibre map of a chart** `φ : F × V ≅ q⁻¹(V)` at `x ∈ V`: `y ↦ φ(y, x)`. -/
def chartFiberMap (φ : F × V ≃ₜ q ⁻¹' V) (x : V) : C(F, E) :=
  ⟨fun y => (φ (y, x) : E), by fun_prop⟩

@[simp]
theorem chartFiberMap_apply (φ : F × V ≃ₜ q ⁻¹' V) (x : V) (y : F) :
    chartFiberMap φ x y = φ (y, x) := rfl

/-- **The fibre of a chart**: for a chart `φ : F × V ≅ q⁻¹(V)` over `V` and `x ∈ V`, the map
`y ↦ φ(y, x)` is a homeomorphism of `F` with the fibre `q⁻¹(x)`. -/
def chartFiberHomeomorph (φ : F × V ≃ₜ q ⁻¹' V) (hφ : ∀ p, q (φ p) = p.2) (x : V) :
    F ≃ₜ q ⁻¹' {(x : X)} where
  toFun y := ⟨φ (y, x), hφ _⟩
  invFun e := (φ.symm ⟨e, by rw [mem_preimage, show q e = x from e.2]; exact x.2⟩).1
  left_inv y := by simp
  right_inv := by
    rintro ⟨e, he⟩
    have hmem : e ∈ q ⁻¹' V := by rw [mem_preimage, show q e = x from he]; exact x.2
    have h₁ : φ.symm ⟨e, hmem⟩ = ((φ.symm ⟨e, hmem⟩).1, x) :=
      Prod.ext rfl (Subtype.ext (by rw [← hφ, φ.apply_symm_apply]; exact he))
    exact Subtype.ext (by simp only [← h₁, φ.apply_symm_apply])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem fiberInclusion_comp_chartFiberHomeomorph (φ : F × V ≃ₜ q ⁻¹' V)
    (hφ : ∀ p, q (φ p) = p.2) (x : V) :
    (fiberInclusion q x).comp (chartFiberHomeomorph φ hφ x).toHomotopyEquiv.toFun =
      chartFiberMap φ x := rfl

variable (k : Type) [CommRing k] (n : ℕ)

/-- **Fibres over the points of a chart**: the inclusion of the fibre over `x` is bijective in
homology if and only if `y ↦ φ(y, x)` is. -/
theorem bijective_fiber_iff_chart (φ : F × V ≃ₜ q ⁻¹' V) (hφ : ∀ p, q (φ p) = p.2) (x : V) :
    Function.Bijective (ContinuousMap.singularHomologyMap k n (fiberInclusion q (x : X))) ↔
      Function.Bijective (ContinuousMap.singularHomologyMap k n (chartFiberMap φ x)) := by
  rw [← fiberInclusion_comp_chartFiberHomeomorph φ hφ x, ContinuousMap.singularHomologyMap_comp',
    LinearMap.coe_comp]
  exact (Function.Bijective.of_comp_iff _
    ((chartFiberHomeomorph φ hφ x).toHomotopyEquiv.bijective_singularHomologyMap k n)).symm

/-- **The fibre maps of a chart at two points joined in its domain are homotopic.** -/
theorem chartFiberMap_homotopic (φ : F × V ≃ₜ q ⁻¹' V) {x y : V} (h : Joined x y) :
    (chartFiberMap φ x).Homotopic (chartFiberMap φ y) := by
  obtain ⟨γ⟩ := h
  exact ⟨{ toFun := fun p => (φ (p.2, γ p.1) : E)
           continuous_toFun := by fun_prop
           map_zero_left := fun y => by simp
           map_one_left := fun y => by simp }⟩

/-- **One fibre carrying the homology suffices**: over a connected, locally path connected base, if
the inclusion of one fibre of a locally trivial map is bijective in homology, so is the inclusion of
every fibre. -/
theorem bijective_singularHomologyMap_fiber [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ (V : Set X) (φ : F × V ≃ₜ q ⁻¹' V), IsOpen V ∧ x ∈ V ∧
      ∀ p, q (φ p) = p.2) {x₀ : X}
    (h₀ : Function.Bijective (ContinuousMap.singularHomologyMap k n (fiberInclusion q x₀)))
    (x : X) : Function.Bijective (ContinuousMap.singularHomologyMap k n (fiberInclusion q x)) := by
  have hP : IsLocallyConstant fun x : X =>
      Function.Bijective (ContinuousMap.singularHomologyMap k n (fiberInclusion q x)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨V, φ, hV, hx, hφ⟩ := hloc x
    obtain ⟨W, ⟨hW, hWp⟩, hWV⟩ := (path_connected_basis x).mem_iff.1 (hV.mem_nhds hx)
    refine Filter.mem_of_superset hW fun y hy => propext ?_
    have hj : Joined (⟨y, hWV hy⟩ : V) ⟨x, hx⟩ :=
      ((hWp.joinedIn y hy x (mem_of_mem_nhds hW)).mono hWV).joined_subtype
    refine (bijective_fiber_iff_chart k n φ hφ ⟨y, hWV hy⟩).trans
      (Iff.trans ?_ (bijective_fiber_iff_chart k n φ hφ ⟨x, hx⟩).symm)
    rw [ContinuousMap.singularHomologyMap_eq_of_homotopic k n (chartFiberMap_homotopic φ hj)]
  exact (hP.apply_eq_of_preconnectedSpace x₀ x).mp h₀

end TopComb
