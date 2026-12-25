module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Cech.OrientationCovering
public import TopComb.ChernClasses.CoefficientRings
public import TopComb.CircleBoundaryIndex.CollarCohomology
public import TopComb.CircleSigns.FramingMoves
public import TopComb.Homotopy.MooreSpaces.ConeHomology
public import TopComb.Volovikov.FieldAcyclic
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# The collapse of a closed manifold to a sphere

Let `Y` be a closed connected manifold of dimension `d ≥ 2`, `j : E → Y` a ball and
`f : Y → E ∪ {∞}` the map which is `j⁻¹` on the ball and `∞` outside. Then `f^*` is surjective on
`Hᵈ( ; k)`, `k` a field, since `Hᵈ(Y ∖ j(0)) = 0`. If `Hᵈ(Y; k) ≠ 0`, then `f^*` is injective
(`TopComb.injective_absPull_collapse`).

* `TopComb.subsingleton_of_complexification`: if `Hⁿ(X; ℂ) = 0`, then `Hⁿ(X; ℝ) = 0`.
-/

noncomputable section

open Set Function Topology TauCeti Module OnePoint
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.Cech TopComb.CircleSigns

namespace TopComb

/-- The map `Hⁿ(X; ℝ) → Hⁿ(X; ℂ)` is injective. -/
theorem injective_changeRing_ofReal (X : TopCat.{0}) (n : ℕ) :
    Injective (changeRing (X := X) Complex.ofRealHom n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_represents x
  have h1 := ((represents_changeRing Complex.ofRealHom hφ).eq_zero_iff.1 hx).map
    (A := ℂ) (B := ℝ) Complex.reLm.toAddMonoidHom
  exact hφ.eq_zero_iff.2 h1

theorem subsingleton_of_complexification {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : Subsingleton (AbsH ℂ X n)) : Subsingleton (AbsH ℝ X n) :=
  (injective_changeRing_ofReal (TopCat.of X) n).subsingleton

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : Type} [Field k]

/-- The top cohomology of the one-point compactification of `E` has dimension one. -/
theorem finrank_absH_onePoint {d : ℕ} (hE : finrank ℝ E = d + 1) :
    finrank k (AbsH k (OnePoint E) (d + 1)) = 1 := by
  let e : OnePoint E ≃ₜ TopCat.sphere.{0} (d + 1) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (d + 2)) (by simp [hE])).trans
      (MooreSpace.sphereHomeomorph (d + 1)).symm
  have h1 : Bijective (absPull (k := k) (e : C(OnePoint E, TopCat.sphere.{0} (d + 1))) (d + 1)) :=
    MooreSpace.bijective_cohomologyMap e.toHomotopyEquiv k (d + 1)
  let e₁ := (LinearEquiv.ofBijective _ h1).symm
  let e₂ : AbsH k (TopCat.sphere.{0} (d + 1)) (d + 1) ≃ₗ[k] k :=
    singularCohomologyTopCatSphereEquiv k (ModuleCat.of k k) d
  exact (e₁.trans e₂).finrank_eq.trans (finrank_self k)

variable {H Y : Type} [TopologicalSpace H] [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace H Y] (J : ModelWithCorners ℝ E H) [J.Boundaryless]

include J in
/-- The top cohomology of a punctured manifold vanishes. -/
theorem subsingleton_absH_compl_point [ConnectedSpace Y] (hE : 2 ≤ finrank ℝ E) (y₀ : Y) :
    Subsingleton (AbsH k ({y₀}ᶜ : Set Y) (finrank ℝ E)) := by
  let _ : ChartedSpace E H := J.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace E Y := ChartedSpace.comp E H Y
  have h1 := isPathConnected_compl_point J hE y₀
  have : PreconnectedSpace ({y₀}ᶜ : Set Y) := by
    exact isPreconnected_iff_preconnectedSpace.1 h1.isConnected.isPreconnected
  have : NoncompactSpace ({y₀}ᶜ : Set Y) := by
    refine not_compactSpace_iff.1 fun h ↦ ?_
    have h2 : IsClopen ({y₀} : Set Y) :=
      ⟨isClosed_singleton, isClosed_compl_iff.1 (isCompact_iff_compactSpace.2 h).isClosed⟩
    obtain ⟨z, hz⟩ := h1.nonempty
    exact hz ((h2.eq_univ ⟨y₀, rfl⟩).symm ▸ mem_univ z)
  let U : TopologicalSpace.Opens Y := ⟨{y₀}ᶜ, isOpen_compl_singleton⟩
  exact (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology _ _ _).1
    (isZero_singularHomology_of_noncompactSpace (E := E) (M := U) (ModuleCat.of k k) rfl le_rfl)

include J in
/-- **The collapse is injective in the top degree** if `Hᵈ(Y; k) ≠ 0`. -/
theorem injective_absPull_collapse [ConnectedSpace Y] {d : ℕ} (hE : finrank ℝ E = d)
    (hd : 2 ≤ d) {j : E → Y} (hj : IsOpenEmbedding j) (hY : ¬Subsingleton (AbsH k Y d)) :
    Injective (absPull (k := k) ⟨openCollapse j, continuous_openCollapse hj⟩ d) := by
  let f : C(Y, OnePoint E) := ⟨openCollapse j, continuous_openCollapse hj⟩
  let A : Set Y := {j 0}ᶜ
  let B : Set (OnePoint E) := {((0 : E) : OnePoint E)}ᶜ
  let u : C(E, Y) := ⟨j, hj.continuous⟩
  have hfu : ∀ v, f (u v) = v := openCollapse_apply hj.injective
  have hA : ∀ v, u v ∈ A ↔ v ∈ ({0}ᶜ : Set E) := fun v ↦
    not_congr (hj.injective.eq_iff (a := v) (b := 0))
  have hf : MapsTo f A B := fun y hy h ↦ hy <| by
    by_cases hy' : y ∈ range j
    · obtain ⟨v, rfl⟩ := hy'
      have h2 : ((v : E) : OnePoint E) = ((0 : E) : OnePoint E) := (hfu v).symm.trans h
      exact congrArg j (OnePoint.coe_injective h2)
    · exact absurd ((openCollapse_of_notMem hy').symm.trans h) (OnePoint.infty_ne_coe _)
  have h1 : Bijective (pairPull (k := k) u (A := {0}ᶜ) (B := A) (fun v hv ↦ (hA v).2 hv) d) :=
    bijective_pairPull_of_union hj isOpen_compl_singleton (fun z ↦ by
      by_cases hz : z = j 0
      · exact .inl ⟨0, hz.symm⟩
      · exact .inr hz) hA d
  have h2 : Bijective (pairPull (k := k) (f.comp u) (A := {0}ᶜ) (B := B)
      (hf.comp fun v hv ↦ (hA v).2 hv) d) := by
    have h4 : IsOpenEmbedding (f.comp u) :=
      (funext hfu : ⇑(f.comp u) = ((↑) : E → OnePoint E)) ▸ OnePoint.isOpenEmbedding_coe
    refine bijective_pairPull_of_union h4 (isOpen_compl_singleton) (fun z ↦ ?_) (fun v ↦ ?_) d
    · by_cases hz : z = ((0 : E) : OnePoint E)
      · exact .inl ⟨0, (hfu 0).trans hz.symm⟩
      · exact .inr hz
    · change ¬(f (u v) = _) ↔ ¬(v = 0)
      rw [hfu, OnePoint.coe_eq_coe]
  have h3 : Bijective (pairPull (k := k) f hf d) := by
    have h4 : ⇑(pairPull (k := k) (f.comp u) (hf.comp fun v hv ↦ (hA v).2 hv) d) =
        pairPull (k := k) u (A := {0}ᶜ) (B := A) (fun v hv ↦ (hA v).2 hv) d ∘
          pairPull (k := k) f hf d :=
      funext fun a ↦ (pairPull_pairPull u (fun v hv ↦ (hA v).2 hv) f hf d a).symm
    rw [h4] at h2
    exact (Bijective.of_comp_iff' h1 _).1 h2
  have hs : Surjective (absPull (k := k) f d) := by
    have := subsingleton_absH_compl_point (k := k) J (hE ▸ hd) (j 0)
    intro y
    obtain ⟨a, ha⟩ := (absPull_val_eq_zero_iff A d y).1 (@Subsingleton.elim _ (hE ▸ this) _ _)
    obtain ⟨b, rfl⟩ := h3.2 a
    exact ⟨toAbs B d b, (toAbs_pairPull f hf d b).symm.trans ha⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h4 := finrank_absH_onePoint (k := k) hE
  have : FiniteDimensional k (AbsH k (OnePoint E) (n + 1)) := .of_finrank_pos (by omega)
  have : FiniteDimensional k (AbsH k Y (n + 1)) := .of_surjective _ hs
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hs)
  rw [h4]
  have : Nontrivial (AbsH k Y (n + 1)) := not_subsingleton_iff_nontrivial.1 hY
  exact finrank_pos

end TopComb
