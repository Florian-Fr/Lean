module

public import TopComb.GCW.HopfTheorem.Transfer
public import TopComb.GCW.FundamentalDegree

/-!
# Degrees of maps between oriented spaces, and orientation behaviour

Let `U` be a space with `Hⁿ(U; ℤ) ≅ ℤ`. An orientation of `U` in degree `n` is a generator `z(U)`,
given here as the isomorphism `Hⁿ(U; ℤ) ≃ ℤ` which sends `z(U)` to `1`. A map `f : U → V` of
oriented spaces has a degree `d(f)`, determined by `f^* z(V) = d(f) z(U)` (T. tom Dieck,
*Transformation Groups*, p. 126).

If a group `G` acts on `U`, translation by `g` has degree `±1`. This gives the homomorphism
`e_P : G → {1, -1}` which describes the `ℤG`-module `P = Hⁿ(U; ℤ)`, its orientation behaviour
(p. 123).

* `TopComb.CohomologyOrientation`, `TopComb.mapDegree`, `TopComb.mapDegree_spec`.
* `TopComb.mapDegree_comp`, `TopComb.mapDegree_eq_of_homotopic`.
* `TopComb.orientationSign`: the orientation behaviour.
* `TopComb.orientationSign_eq_of_equivariant`: isomorphic modules have the same behaviour.
* `TopComb.orientationEvaluation`: evaluation on the generator, an isomorphism `Hₙ(V) ≅ ℤ` for an
  `(n - 1)`-connected space `V` with `πₙ V ≅ ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

/-- The integral singular cohomology group `Hⁿ(U; ℤ)`. -/
abbrev integralCohomology (U : Type) [TopologicalSpace U] (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopCat.of U).singularCohomology Z ℤ Z n

/-- The map `f^* : Hⁿ(V; ℤ) → Hⁿ(U; ℤ)`. -/
def integralPullback {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) (n : ℕ) :
    integralCohomology V n →ₗ[ℤ] integralCohomology U n :=
  (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (TopCat.ofHom f) n).hom

/-- An **orientation** of `U` in degree `n`: an identification of `Hⁿ(U; ℤ)` with `ℤ`. The
generator `z(U)` is the class sent to `1`. -/
abbrev CohomologyOrientation (U : Type) [TopologicalSpace U] (n : ℕ) : Type :=
  integralCohomology U n ≃ₗ[ℤ] ℤ

variable {U V T : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace T] {n : ℕ}

/-- The generator `z(U)` of an oriented space. -/
def CohomologyOrientation.generator (o : CohomologyOrientation U n) : integralCohomology U n :=
  o.symm 1

theorem CohomologyOrientation.eq_smul_generator (o : CohomologyOrientation U n)
    (u : integralCohomology U n) : u = o u • o.generator := by
  apply o.injective
  rw [map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply, smul_eq_mul,
    mul_one]

theorem integralPullback_id (n : ℕ) (u : integralCohomology U n) :
    integralPullback (ContinuousMap.id U) n u = u := by
  have h := TopCat.singularCohomologyMap_id (R := Z) (k := ℤ) (M := Z) (TopCat.of U) n
  exact ConcreteCategory.congr_hom h u

theorem integralPullback_comp (g : C(V, T)) (f : C(U, V)) (n : ℕ) (u : integralCohomology T n) :
    integralPullback (g.comp f) n u = integralPullback f n (integralPullback g n u) := by
  have h := TopCat.singularCohomologyMap_comp (R := Z) (k := ℤ) (M := Z)
    (TopCat.ofHom f) (TopCat.ofHom g) n
  exact ConcreteCategory.congr_hom h u

theorem integralPullback_eq_of_homotopic {f g : C(U, V)} (h : f.Homotopic g) (n : ℕ) :
    integralPullback f n = integralPullback g n := by
  obtain ⟨H⟩ := h
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  exact congrArg ModuleCat.Hom.hom (H'.congr_singularCohomologyMap Z ℤ Z (n := n))

/-- The **degree** of a map between oriented spaces: `f^* z(V) = d(f) z(U)`. -/
def mapDegree (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n) (f : C(U, V)) : ℤ :=
  oU (integralPullback f n oV.generator)

theorem mapDegree_spec (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n)
    (f : C(U, V)) : integralPullback f n oV.generator = mapDegree oU oV f • oU.generator :=
  oU.eq_smul_generator _

theorem mapDegree_eq_iff (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n)
    (f g : C(U, V)) : mapDegree oU oV f = mapDegree oU oV g ↔
      integralPullback f n oV.generator = integralPullback g n oV.generator :=
  oU.injective.eq_iff

theorem mapDegree_eq_of_homotopic (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n)
    {f g : C(U, V)} (h : f.Homotopic g) : mapDegree oU oV f = mapDegree oU oV g := by
  unfold mapDegree
  rw [integralPullback_eq_of_homotopic h]

theorem mapDegree_id (oU : CohomologyOrientation U n) :
    mapDegree oU oU (ContinuousMap.id U) = 1 := by
  unfold mapDegree
  rw [integralPullback_id, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply]

theorem mapDegree_comp (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n)
    (oT : CohomologyOrientation T n) (g : C(V, T)) (f : C(U, V)) :
    mapDegree oU oT (g.comp f) = mapDegree oV oT g * mapDegree oU oV f := by
  have h : oU (integralPullback f n (integralPullback g n oT.generator)) =
      oU (integralPullback f n (mapDegree oV oT g • oV.generator)) :=
    congrArg (fun v ↦ oU (integralPullback f n v)) (mapDegree_spec oV oT g)
  rw [map_zsmul, map_zsmul, smul_eq_mul] at h
  exact (congrArg oU (integralPullback_comp g f n oT.generator)).trans h

/-- Changing the orientations by homeomorphisms does not change degrees: this is the transport of
an orientation. -/
def CohomologyOrientation.congr (o : CohomologyOrientation U n) (h : U ≃ₜ V) :
    CohomologyOrientation V n :=
  (LinearEquiv.ofBijective (integralPullback (h : C(U, V)) n) (by
    have hr (v : integralCohomology U n) :
        integralPullback (h : C(U, V)) n (integralPullback (h.symm : C(V, U)) n v) = v := by
      rw [← integralPullback_comp]
      convert integralPullback_id n v
      ext x
      exact h.symm_apply_apply x
    have hl (v : integralCohomology V n) :
        integralPullback (h.symm : C(V, U)) n (integralPullback (h : C(U, V)) n v) = v := by
      rw [← integralPullback_comp]
      convert integralPullback_id n v
      ext x
      exact h.apply_symm_apply x
    exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩)).trans o

theorem CohomologyOrientation.congr_apply (o : CohomologyOrientation U n) (h : U ≃ₜ V)
    (v : integralCohomology V n) : o.congr h v = o (integralPullback (h : C(U, V)) n v) :=
  rfl

section Action

variable {G : Type} [Group G] [MulAction G U] [ContinuousConstSMul G U]
  [MulAction G V] [ContinuousConstSMul G V]

variable (U) in
/-- Translation by a group element. -/
def translation (g : G) : C(U, U) := ⟨fun x ↦ g • x, continuous_const_smul g⟩

/-- The **orientation behaviour** `e_P : G → {1, -1}` of the action on `P = Hⁿ(U; ℤ) ≅ ℤ`: the
degree of the translations (tom Dieck, p. 123). -/
def orientationSign (oU : CohomologyOrientation U n) : G →* ℤˣ :=
  MonoidHom.toHomUnits
    { toFun g := mapDegree oU oU (translation U g)
      map_one' := by
        have h : translation U (1 : G) = ContinuousMap.id U := ContinuousMap.ext (one_smul G)
        rw [h, mapDegree_id]
      map_mul' g g' := by
        have h : translation U (g * g') = (translation U g).comp (translation U g') :=
          ContinuousMap.ext (mul_smul g g')
        rw [h, mapDegree_comp oU oU oU] }

theorem orientationSign_apply (oU : CohomologyOrientation U n) (g : G) :
    ((orientationSign oU g : ℤˣ) : ℤ) = mapDegree oU oU (translation U g) :=
  rfl

/-- `G` acts on `Hⁿ(U; ℤ)` through the orientation behaviour. -/
theorem integralPullback_translation (oU : CohomologyOrientation U n) (g : G)
    (u : integralCohomology U n) :
    integralPullback (translation U g) n u = ((orientationSign oU g : ℤˣ) : ℤ) • u := by
  rw [oU.eq_smul_generator u, map_zsmul, mapDegree_spec oU oU, orientationSign_apply, smul_comm]

/-- If `Hⁿ(V; ℤ)` and `Hⁿ(U; ℤ)` are isomorphic as `G`-modules, their orientation behaviours
agree. -/
theorem orientationSign_eq_of_equivariant (oU : CohomologyOrientation U n)
    (oV : CohomologyOrientation V n) (φ : integralCohomology V n ≃ₗ[ℤ] integralCohomology U n)
    (hφ : ∀ (g : G) v, φ (integralPullback (translation V g) n v) =
      integralPullback (translation U g) n (φ v)) :
    orientationSign (G := G) oU = orientationSign oV := by
  ext g
  have h := hφ g oV.generator
  rw [integralPullback_translation oU, integralPullback_translation oV, map_zsmul] at h
  have h0 : φ oV.generator ≠ 0 := by
    intro h0
    have h1 : oV.generator = 0 := φ.injective (h0.trans (map_zero φ).symm)
    have h2 := congrArg oV h1
    rw [CohomologyOrientation.generator, LinearEquiv.apply_symm_apply, map_zero] at h2
    exact one_ne_zero h2
  have h3 := congrArg oU h
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h3
  exact (mul_right_cancel₀ (fun h4 ↦ h0 (oU.injective (h4.trans (map_zero oU).symm))) h3).symm

end Action

section Evaluation

variable {m : ℕ}

/-- Evaluation on the generator `z(V)`, as a map `Hₙ(V; ℤ) → ℤ`. -/
def orientationEvaluation (oV : CohomologyOrientation V n) : homology Z (TopCat.of V) n ⟶ Z :=
  (TopCat.of V).singularKronecker ℤ n oV.generator

/-- For an `(n - 1)`-connected space, the class with the evaluation of `z(V)` is `z(V)`. -/
theorem classOf_orientationEvaluation (oV : CohomologyOrientation V (m + 2)) {y : V}
    (hV : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) V y)) :
    classOf (R := Z) (T := TopCat.of V) (n := m + 2) (orientationEvaluation oV) = oV.generator :=
  (classOf_unique hV _ oV.generator rfl).symm

/-- The pullback of the class with the evaluation of `z(V)` is `f^* z(V)`. -/
theorem pull_orientationEvaluation (oV : CohomologyOrientation V (m + 2)) {y : V}
    (hV : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) V y)) (f : C(U, V)) :
    pull (R := Z) (n := m + 2) (orientationEvaluation oV) (TopCat.ofHom f) =
      integralPullback f (m + 2) oV.generator := by
  unfold pull
  rw [classOf_orientationEvaluation oV hV]
  rfl

/-- For an `(n - 1)`-connected space `V` with `πₙ V ≅ ℤ`, evaluation on a generator of `Hⁿ(V; ℤ)`
is an isomorphism `Hₙ(V; ℤ) ≅ ℤ`. -/
theorem isIso_orientationEvaluation (oV : CohomologyOrientation V (m + 2)) {y : V}
    (hV : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) V y)) (i : piModule m y ≅ Z) :
    IsIso (orientationEvaluation oV) := by
  let e₀ : homology Z (TopCat.of V) (m + 2) ≅ Z := degreeIso hV i
  let e := orientationEvaluation oV
  let c : ℤ := (e₀.inv ≫ e).hom (1 : ℤ)
  have hc : e = c • e₀.hom := by
    have h1 : e₀.inv ≫ e = c • 𝟙 Z := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change c = c • (1 : ℤ)
      rw [smul_eq_mul, mul_one]
    rw [← Category.comp_id e₀.hom, ← Preadditive.comp_zsmul, ← h1, Iso.hom_inv_id_assoc]
  let d : ℤ := oV (classOf (R := Z) (T := TopCat.of V) (n := m + 2) e₀.hom)
  have hd : e₀.hom = d • e := by
    have h1 := oV.eq_smul_generator (classOf (R := Z) (T := TopCat.of V) (n := m + 2) e₀.hom)
    have h2 := congrArg ((TopCat.of V).singularKronecker ℤ (m + 2)) h1
    rw [eval_classOf, map_zsmul] at h2
    exact h2
  have hcd : c * d = 1 := by
    have h1 : e₀.inv ≫ e₀.hom = (d * c) • 𝟙 Z := by
      conv_lhs => rw [hd, hc]
      rw [smul_smul, Preadditive.comp_zsmul, Iso.inv_hom_id]
    rw [Iso.inv_hom_id] at h1
    have h2 := ConcreteCategory.congr_hom h1 (1 : ℤ)
    change (1 : ℤ) = (d * c) • (1 : ℤ) at h2
    rw [smul_eq_mul, mul_one] at h2
    rw [mul_comm, ← h2]
  change IsIso e
  refine ⟨d • e₀.inv, ?_, ?_⟩
  · rw [hc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hcd, one_smul,
      Iso.hom_inv_id]
  · rw [hc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm, hcd, one_smul,
      Iso.inv_hom_id]

/-- The homomorphisms from an infinite cyclic group to `ℤ` form an infinite cyclic group. -/
theorem nonempty_homEquiv {P : ModuleCat.{0} ℤ} (e : P ≅ Z) : Nonempty ((P ⟶ Z) ≃+ ℤ) := by
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (fun u ↦ (e.inv ≫ u).hom (1 : ℤ)) fun u v ↦ ?_)
    ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun c ↦ ⟨c • e.hom, ?_⟩⟩⟩
  · rw [Preadditive.comp_add]
    rfl
  · have h1 : e.inv ≫ u = 0 := ModuleCat.hom_ext (LinearMap.ext_ring hu)
    rw [← Iso.hom_inv_id_assoc e u, h1, comp_zero]
  · change (e.inv ≫ (c • e.hom)).hom (1 : ℤ) = c
    rw [Preadditive.comp_zsmul, Iso.inv_hom_id]
    change c • (1 : ℤ) = c
    rw [smul_eq_mul, mul_one]

/-- For an `(n - 1)`-connected space, evaluation `Hⁿ(V; ℤ) → Hom(Hₙ(V; ℤ), ℤ)` is bijective. -/
theorem bijective_singularKronecker {y : V}
    (hV : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) V y)) :
    Function.Bijective ((TopCat.of V).singularKronecker (R := Z) (M := Z) ℤ (m + 2)) :=
  ⟨fun u v h ↦ (classOf_unique hV _ u h).trans (classOf_unique hV _ v rfl).symm,
    fun e ↦ ⟨classOf e, eval_classOf e⟩⟩

/-- If `V` is `(n - 1)`-connected and `πₙ V ≅ ℤ`, `n ≥ 2`, then `Hⁿ(V; ℤ) ≅ ℤ` (tom Dieck,
(4.10)(iii), by the Hurewicz and universal coefficient theorems). -/
theorem nonempty_cohomologyOrientation {y : V}
    (hV : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) V y))
    (i : HomotopyGroup (Fin (m + 2)) V y ≃* Multiplicative ℤ) :
    Nonempty (CohomologyOrientation V (m + 2)) := by
  obtain ⟨e⟩ := nonempty_homEquiv (degreeIso hV
    (LinearEquiv.toModuleIso (AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive i))))
  let φ := (AddEquiv.ofBijective _ (bijective_singularKronecker hV)).trans e
  exact ⟨LinearEquiv.ofBijective (intLinear φ.toAddMonoidHom) φ.bijective⟩

end Evaluation

end TopComb
