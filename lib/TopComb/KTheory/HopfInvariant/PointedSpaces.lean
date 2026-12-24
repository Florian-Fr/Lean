module

public import TopComb.KTheory.EquivariantPairs.LongExactSequence
public import TopComb.KTheory.EquivariantProducts.ReducedProduct
public import TopComb.KTheory.UnitaryHomotopySpheres

/-!
# Reduced K-groups of pointed compact spaces

For the group with one element, equivariant K-theory is the K-theory of complex vector bundles.
This file states the results on reduced equivariant K-groups in this case, for the rings `K(Y)` of
compact Hausdorff spaces and the ideals `K̃(Y) ⊆ K(Y)` of the elements of rank zero at the base
point.

* `TopComb.KTheory.reducedUnitEquiv`: the isomorphism of the reduced equivariant group with `K̃(Y)`.
* `TopComb.KTheory.exists_pull_eq_of_isCollapse`: exactness of `K̃(Y/A) → K̃(Y) → K̃(A)`.
* `TopComb.KTheory.exists_smash_eq_mul`: the external product with values in `K̃(A ∧ B)`.
* `TopComb.KTheory.pull_injective_of_evenSphere`, `TopComb.KTheory.pull_surjective_of_evenSphere`:
  the first map of the sequence `K(S^W) → K(Y) → K(S^V)` is injective and the second one is
  surjective, for even-dimensional spheres `S^V ⊆ Y` and `S^W = Y/S^V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

namespace TopComb.KTheory

open BurnsideRing PointedGSpace

/-! ### Pointed spaces -/

section Pointed

variable {Y Z T : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]

/-- A pointed space, with the action of the group with one element. -/
def unitPointed (Y : Type) [TopologicalSpace Y] (y₀ : Y) : PointedGSpace.{0} OneElementGroup :=
  letI : MulAction OneElementGroup Y :=
    { smul := fun _ y ↦ y, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  ⟨Y, y₀, fun _ ↦ rfl⟩

instance (y₀ : Y) [CompactSpace Y] : CompactSpace (unitPointed Y y₀) := ‹CompactSpace Y›

theorem isCompactT2_unitPointed [CompactSpace Y] [T2Space Y] (y₀ : Y) :
    IsCompactT2 (unitPointed Y y₀) :=
  ⟨‹_›, ‹T2Space Y›, ⟨fun _ ↦ continuous_id⟩⟩

/-- A pointed map, as an equivariant map for the group with one element. -/
def unitPointedMap {y₀ : Y} {z₀ : Z} (f : C(Y, Z)) (h : f y₀ = z₀) :
    unitPointed Y y₀ ⟶ unitPointed Z z₀ :=
  ⟨⟨f, fun _ _ ↦ rfl⟩, h⟩

/-- The map of the spaces of a morphism of pointed spaces. -/
def underlyingMap {Y Z : PointedGSpace.{0} OneElementGroup} (f : Y ⟶ Z) : C(Y, Z) :=
  ⟨underlyingHom f, continuous_underlyingHom f⟩

theorem rankAt_eq_zero_iff (y₀ : Y) (a : K Y) : K.rankAt y₀ a = 0 ↔
    pull (ContinuousMap.const PUnit.{1} y₀) a = 0 := by
  have h := K.eq_rankAt_of_contractible (PUnit.unit : PUnit.{1}) (pull (.const PUnit.{1} y₀) a)
  rw [K.rankAt_pull] at h
  constructor
  · intro h1
    rw [h]
    exact (congrArg _ h1).trans Int.cast_zero
  · intro h1
    exact (K.rankAt_pull (ContinuousMap.const PUnit.{1} y₀) PUnit.unit a).symm.trans
      ((congrArg (K.rankAt (PUnit.unit : PUnit.{1})) h1).trans (map_zero _))

variable (A B Q : PointedGSpace.{0} OneElementGroup)

theorem mem_reduced_iff [CompactSpace A] (x : ContinuousK OneElementGroup A) :
    x ∈ reducedContinuousK A ↔ K.rankAt A.pt (unitKEquiv OneElementGroup A x) = 0 := by
  rw [mem_reducedContinuousK, rankAt_eq_zero_iff,
    ← map_eq_zero_iff _ (RingEquiv.injective (unitKEquiv OneElementGroup PUnit.{1}))]
  exact Eq.congr_left (unitKEquiv_pull (baseMap A) continuous_const x)

/-- **The reduced equivariant K-group for the group with one element** is the ideal `K̃(Y)` of the
elements of rank zero at the base point. -/
def reducedUnitEquiv [CompactSpace A] : reducedContinuousK A ≃+ Ktilde A.pt where
  toFun x := ⟨unitKEquiv OneElementGroup A x.1, (mem_reduced_iff A x.1).1 x.2⟩
  invFun y := ⟨(unitKEquiv OneElementGroup A).symm y.1, (mem_reduced_iff A _).2 (by
    rw [RingEquiv.apply_symm_apply]
    exact y.2)⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply _ _)
  right_inv x := Subtype.ext (RingEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

variable {A B Q}

theorem coe_reducedUnitEquiv [CompactSpace A] (x : reducedContinuousK A) :
    (reducedUnitEquiv A x : K A) = unitKEquiv OneElementGroup A x.1 := rfl

theorem coe_reducedUnitEquiv_zero [CompactSpace A] : (reducedUnitEquiv A 0 : K A) = 0 :=
  map_zero (unitKEquiv OneElementGroup A)

theorem reducedUnitEquiv_map [CompactSpace A] [CompactSpace B] (f : A ⟶ B)
    (x : reducedContinuousK B) : (reducedUnitEquiv A (reducedKMap f x) : K A) =
      pull (underlyingMap f) (reducedUnitEquiv B x : K B) :=
  unitKEquiv_pull (underlyingHom f) (continuous_underlyingHom f) x.1

theorem reducedKMap_eq_iff [CompactSpace A] [CompactSpace B] (f : A ⟶ B)
    (x : reducedContinuousK B) (y : reducedContinuousK A) : reducedKMap f x = y ↔
      pull (underlyingMap f) (reducedUnitEquiv B x : K B) = (reducedUnitEquiv A y : K A) := by
  rw [← reducedUnitEquiv_map, ← Subtype.ext_iff, (reducedUnitEquiv A).injective.eq_iff]

/-- The pullback along a composite. -/
theorem pull_pull_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (a : K Z) :
    pull f (pull g a) = pull (g.comp f) a := by
  rw [pull_comp, RingHom.comp_apply]

/-- A pullback is injective if it is injective on the elements of rank zero at a point of the
image. -/
theorem pull_injective_of_reduced (c : C(Y, Z)) (y₀ : Y)
    (h : ∀ z : K Z, K.rankAt (c y₀) z = 0 → pull c z = 0 → z = 0) :
    Function.Injective (pull c) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ h z ?_ hz
  rw [← K.rankAt_pull, hz, map_zero]

end Pointed

/-! ### Exactness -/

section Exactness

variable {A Y Q : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Q]
  [CompactSpace A] [CompactSpace Y] [CompactSpace Q] [T2Space A] [T2Space Y] [T2Space Q]
  {j : C(A, Y)} {c : C(Y, Q)} {q₀ : Q}

omit [T2Space A] [T2Space Q] in
/-- **Exactness of `K̃(Y/A) → K̃(Y) → K̃(A)`** for a closed subspace `A ≠ ∅` of `Y`. -/
theorem exists_pull_eq_of_isCollapse (a₀ : A) (hj : Function.Injective j)
    (hc : IsCollapse c (range j) q₀) {y : K Y} (hy : pull j y = 0) :
    ∃ z, K.rankAt q₀ z = 0 ∧ pull c z = y := by
  have h1 : c (j a₀) = q₀ := hc.map_eq _ ⟨a₀, rfl⟩
  let j' := unitPointedMap (y₀ := a₀) j rfl
  let c' := unitPointedMap (y₀ := j a₀) c h1
  have h2 : K.rankAt (j a₀) y = 0 := by rw [← K.rankAt_pull, hy, map_zero]
  let y' := (reducedUnitEquiv (unitPointed Y (j a₀))).symm ⟨y, h2⟩
  have h3 : reducedKMap j' y' = 0 := (reducedKMap_eq_iff j' y' 0).2 (by
    rw [AddEquiv.apply_symm_apply, coe_reducedUnitEquiv_zero]
    exact hy)
  obtain ⟨z, hz⟩ := (exact_reducedKMap_collapse (isCompactT2_unitPointed (j a₀))
    (j := j') (c := c') (j.continuous.isClosedEmbedding hj) hc y').1 h3
  refine ⟨(reducedUnitEquiv (unitPointed Q q₀) z).1, (reducedUnitEquiv _ z).2, ?_⟩
  have h4 := (reducedKMap_eq_iff c' z y').1 hz
  rwa [AddEquiv.apply_symm_apply] at h4

/-- **The external product with values in a quotient.** Let `A` and `B` be pointed compact
Hausdorff spaces. There is a compact Hausdorff space `S`, the space `A ∧ B`, with a map
`m : A × B → S` which is constant on `A × {b₀} ∪ {a₀} × B`, such that for `a ∈ K̃(A)` and
`b ∈ K̃(B)` the product `pr₁^* a · pr₂^* b` is the pullback of an element of `K(S)`. -/
theorem exists_smash_eq_mul (a₀ : A) (y₀ : Y) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S) (s₀ : S)
      (m : C(A × Y, S)), (∀ a, m (a, y₀) = s₀) ∧ (∀ y, m (a₀, y) = s₀) ∧
        ∀ (a : K A) (b : K Y), K.rankAt a₀ a = 0 → K.rankAt y₀ b = 0 →
          ∃ z : K S, pull m z = pull ContinuousMap.fst a * pull ContinuousMap.snd b := by
  let A' := unitPointed A a₀
  let Y' := unitPointed Y y₀
  have hA : IsCompactT2 A' := isCompactT2_unitPointed a₀
  have hY : IsCompactT2 Y' := isCompactT2_unitPointed y₀
  have hS := hA.smash hY
  have := hS.compactSpace
  refine ⟨A'.smash Y', inferInstance, hS.compactSpace, hS.t2Space, (A'.smash Y').pt,
    ⟨smashQuot A' Y', continuous_smashQuot A' Y'⟩, fun a ↦ Smash.mk_right (show A' from a),
      fun y ↦ Smash.mk_left (show Y' from y), fun a b ha hb ↦ ?_⟩
  let a' : reducedContinuousK A' := (reducedUnitEquiv A').symm ⟨a, ha⟩
  let b' : reducedContinuousK Y' := (reducedUnitEquiv Y').symm ⟨b, hb⟩
  have : CompactSpace (A' × Y') := inferInstanceAs (CompactSpace (A × Y))
  refine ⟨unitKEquiv OneElementGroup (A'.smash Y') (smashK hA hY a' b').1, ?_⟩
  have h := congrArg (unitKEquiv OneElementGroup (A' × Y')) (pull_smashK hA hY a' b')
  rw [prodK_apply, map_mul] at h
  refine ((unitKEquiv_pull (smashQuot A' Y') (continuous_smashQuot A' Y') _).symm.trans h).trans
    (congrArg₂ (· * ·) ?_ ?_)
  · refine (unitKEquiv_pull (fstHom OneElementGroup A' Y')
      (continuous_fstHom OneElementGroup A' Y') _).trans (congrArg (pull _) ?_)
    exact congrArg Subtype.val ((reducedUnitEquiv A').apply_symm_apply ⟨a, ha⟩)
  · refine (unitKEquiv_pull (sndHom OneElementGroup A' Y')
      (continuous_sndHom OneElementGroup A' Y') _).trans (congrArg (pull _) ?_)
    exact congrArg Subtype.val ((reducedUnitEquiv Y').apply_symm_apply ⟨b, hb⟩)

end Exactness

/-! ### Pairs of even spheres -/

section Spheres

open scoped OnePoint

/-- The space `S^{2k+1} ∧ S⁰` has no reduced K-theory. -/
theorem eq_zero_of_oddSphere (k : ℕ) (y : reducedContinuousK
    ((suspension (TrivialRep OneElementGroup (2 * k + 1))).obj unitZeroSphere)) : y = 0 := by
  have := (isCompactT2_unitSphere (2 * k + 1)).compactSpace
  exact (forall_reducedContinuousK_eq_zero_iff _).2 (exists_eq_intCast_of_homeomorph
    (smashZeroSphere OneElementGroup (TrivialRep OneElementGroup (2 * k + 1)))
      (exists_eq_intCast_onePoint k)) y

/-- The suspension of an even sphere has no reduced K-theory. -/
theorem eq_zero_of_suspension {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (hV : Module.finrank ℝ V = 2 * k)
    (y : reducedContinuousK ((suspension (TrivialRep OneElementGroup 1)).obj
      (unitPointed (OnePoint V) ∞))) : y = 0 := by
  let W := TrivialRep OneElementGroup (2 * k)
  have h1 : Module.finrank ℝ W = 2 * k := Module.finrank_fin_fun ℝ (n := 2 * k)
  let l : V ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (hV.trans h1.symm)
  let e : OnePoint V ≃ₜ (suspension W).obj unitZeroSphere :=
    l.toHomeomorph.onePointCongr.trans (smashZeroSphere OneElementGroup W)
  let f : unitPointed (OnePoint V) ∞ ⟶ (suspension W).obj unitZeroSphere :=
    ⟨⟨⟨e, e.continuous⟩, fun g x ↦ (subsingleton_smul OneElementGroup _ g (e x)).symm⟩,
      Smash.mk_left _⟩
  let f' : (suspension W).obj unitZeroSphere ⟶ unitPointed (OnePoint V) ∞ :=
    ⟨⟨⟨e.symm, e.symm.continuous⟩, fun g x ↦
      congrArg e.symm (subsingleton_smul OneElementGroup _ g x)⟩, e.symm_apply_apply ∞⟩
  have h2 : f ≫ f' = 𝟙 _ := hom_ext_apply fun x ↦ e.symm_apply_apply x
  let S : PointedGSpace.{0} OneElementGroup ⥤ PointedGSpace.{0} OneElementGroup :=
    suspension (TrivialRep OneElementGroup 1)
  have h3 : reducedKMap (S.map f') y = 0 :=
    (LinearEquiv.map_eq_zero_iff (lineSuspensionK (2 * k) unitZeroSphere).symm).1
      (eq_zero_of_oddSphere k _)
  have h4 := congrArg (fun f ↦ reducedKMap (S.map f) y) h2
  simp only [Functor.map_comp, reducedKMap_comp, LinearMap.comp_apply, h3, map_zero,
    CategoryTheory.Functor.map_id, reducedKMap_id, LinearMap.id_apply] at h4
  exact h4.symm

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] {j : C(OnePoint V, Y)} {c : C(Y, OnePoint W)} {k l : ℕ}

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- **Injectivity of `K(Y/A) → K(Y)`** for a sphere `A` of even dimension. -/
theorem pull_injective_of_evenSphere [ProperSpace W] (hV : Module.finrank ℝ V = 2 * k)
    (hj : Function.Injective j)
    (hc : IsCollapse c (range j) ∞) : Function.Injective (pull c) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have h1 : c (j ∞) = ∞ := hc.map_eq _ ⟨∞, rfl⟩
  refine pull_injective_of_reduced c (j ∞) fun z hz hz' ↦ ?_
  rw [h1] at hz
  let j' := unitPointedMap (y₀ := ∞) j rfl
  let c' := unitPointedMap (y₀ := j ∞) c h1
  let z' := (reducedUnitEquiv (unitPointed (OnePoint W) ∞)).symm ⟨z, hz⟩
  have h3 : reducedKMap c' z' = 0 := (reducedKMap_eq_iff c' z' 0).2 (by
    rw [AddEquiv.apply_symm_apply, coe_reducedUnitEquiv_zero]
    exact hz')
  obtain ⟨w, hw⟩ := (exact_cofibreBoundary_collapse (isCompactT2_unitPointed ∞)
    (isCompactT2_unitPointed (j ∞)) (isCompactT2_unitPointed ∞) (j := j') (c := c')
    (j.continuous.isClosedEmbedding hj) hc z').1 h3
  rw [eq_zero_of_suspension hV w, map_zero] at hw
  exact congrArg Subtype.val ((AddEquiv.symm_apply_eq _).1 hw.symm) |>.trans
    (coe_reducedUnitEquiv_zero (A := unitPointed (OnePoint W) ∞))

/-- **Surjectivity of `K(Y) → K(A)`** for spheres `A` and `Y/A` of even dimension. -/
theorem pull_surjective_of_evenSphere (hW : Module.finrank ℝ W = 2 * l)
    (hj : Function.Injective j)
    (hc : IsCollapse c (range j) ∞) : Function.Surjective (pull j) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  have h1 : c (j ∞) = ∞ := hc.map_eq _ ⟨∞, rfl⟩
  intro b
  let j' := unitPointedMap (y₀ := ∞) j rfl
  let c' := unitPointedMap (y₀ := j ∞) c h1
  have hA : IsCompactT2 (unitPointed (OnePoint V) ∞) := isCompactT2_unitPointed ∞
  have hY := isCompactT2_unitPointed (j ∞)
  have hQ : IsCompactT2 (unitPointed (OnePoint W) ∞) := isCompactT2_unitPointed ∞
  have hb : K.rankAt (∞ : OnePoint V) (b - K.rankAt (∞ : OnePoint V) b) = 0 := by
    rw [map_sub, map_intCast, Int.cast_id, sub_self]
  let b' := (reducedUnitEquiv (unitPointed (OnePoint V) ∞)).symm ⟨_, hb⟩
  have hj' : IsClosedEmbedding (map j').1 := j.continuous.isClosedEmbedding hj
  have hc' : IsCollapse (map c').1 (range (map j').1) (unitPointed (OnePoint W) ∞).pt := hc
  have hs := exact_line_cofibreBoundary (hA.suspension 1) (hY.suspension 1) (hQ.suspension 1)
    (isClosedEmbedding_suspension 1 hA hY hj') (isCollapse_suspension 1 hY hQ hc')
  obtain ⟨z, hz⟩ := (hs (lineSuspensionK 1 _ (bottEquiv hA b'))).1 (eq_zero_of_suspension hW _)
  obtain ⟨z, rfl⟩ := (lineSuspensionK 1 _).surjective z
  obtain ⟨y, rfl⟩ := (bottEquiv hY).surjective z
  rw [← lineSuspensionK_natural, (lineSuspensionK 1 _).injective.eq_iff, ← bottEquiv_natural hA hY,
    (bottEquiv hA).injective.eq_iff, reducedKMap_eq_iff, AddEquiv.apply_symm_apply] at hz
  let y' : K Y := (reducedUnitEquiv (unitPointed Y (j ∞)) y).1
  refine ⟨y' + (K.rankAt (∞ : OnePoint V) b : K Y), ?_⟩
  rw [map_add, map_intCast]
  have hz' : pull j y' =
    b - (K.rankAt (∞ : OnePoint V) b : K (OnePoint V)) := hz
  rw [hz', sub_add_cancel]

end Spheres

end TopComb.KTheory
