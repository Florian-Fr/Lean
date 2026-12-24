module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.LocalAtTarget
public import TauCeti.AlgebraicTopology.Sphere.Puncture
public import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
public import TauCeti.Topology.Homotopy.Attach
public import TauCeti.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.Homotopy.Extension.DeformationRetract

@[expose] public section

/-!
# Free pairs of balls

This module has the topology behind a collapse in discrete Morse theory: a ball `b` is glued to a
space along the complement of an open face `a` in its boundary sphere, and is pushed into that
complement from the free face `a`.

* `TopComb.DeformsOnto Z Y`: the subset `Y ⊆ Z` of a space is a strong deformation retract of `Z`.
  This relation is transitive (`DeformsOnto.trans`), and gives a homotopy equivalence
  (`DeformsOnto.homotopyEquiv`).
* `TopComb.contractibleSpace_sphere_diff_openBall`: let `g` be an embedding of a closed ball into
  a sphere. If the complement of the image of the open ball is closed, then it is contractible.
* `TopComb.deformsOnto_closedBall_of_openBall`: in this case the complement is a strong deformation
  retract of the ball that is bounded by the sphere.
* `TopComb.deformsOnto_of_freePair`, `TopComb.deformsOnto_union_openCell`: the same for a ball, or
  a cell of a CW complex, that is attached to a space `Y` along the complement of an open face.

No regularity is assumed of the embedding `g`; for instance its boundary sphere may be a wild sphere
of codimension one. The proof uses only that a sphere without one point is contractible. So the
complement of the open face need not be a ball.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 11.2.2, pp. 189–191.
-/

open Set Metric Topology TauCeti
open scoped unitInterval ContinuousMap

namespace TopComb

universe u v

/-! ### Strong deformation retracts -/

section DeformsOnto

variable {X : Type u} [TopologicalSpace X] {Z Y W : Set X}

/-- `DeformsOnto Z Y`: the subset `Y` of `Z` is a strong deformation retract of `Z`. The homotopy
moves points inside `Z` and keeps the points of `Y` fixed. -/
def DeformsOnto (Z Y : Set X) : Prop :=
  Y ⊆ Z ∧ ∃ H : C(I × Z, Z), (∀ z, H (0, z) = z) ∧ (∀ z, (H (1, z) : X) ∈ Y) ∧
    ∀ t (z : Z), (z : X) ∈ Y → H (t, z) = z

namespace DeformsOnto

/-- The smaller set of a deformation is a subset. -/
theorem subset (h : DeformsOnto Z Y) : Y ⊆ Z := h.1

/-- Every set is a strong deformation retract of itself. -/
protected theorem refl (Z : Set X) : DeformsOnto Z Z :=
  ⟨Subset.rfl, ContinuousMap.snd, fun _ => rfl, fun z => z.2, fun _ _ _ => rfl⟩

/-- A strong deformation retract of a strong deformation retract is a strong deformation retract. -/
protected theorem trans (h : DeformsOnto Z Y) (h' : DeformsOnto Y W) : DeformsOnto Z W := by
  obtain ⟨hYZ, H, H0, H1, Hf⟩ := h
  obtain ⟨hWY, K, K0, K1, Kf⟩ := h'
  let r : C(Z, Y) := ⟨fun z => ⟨H (1, z), H1 z⟩, by fun_prop⟩
  let inc : C(Y, Z) := ⟨fun y => ⟨y, hYZ y.2⟩, by fun_prop⟩
  let F : (ContinuousMap.id Z).Homotopy (inc.comp r) :=
    { toContinuousMap := H, map_zero_left := H0, map_one_left := fun _ => rfl }
  let G : (inc.comp r).Homotopy ⟨fun z => inc (K (1, r z)), by fun_prop⟩ :=
    { toFun := fun p => inc (K (p.1, r p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg inc (K0 _)
      map_one_left := fun _ => rfl }
  refine ⟨hWY.trans hYZ, (F.trans G).toContinuousMap, fun z => (F.trans G).map_zero_left z,
    fun z => ?_, fun t z hz => ?_⟩
  · have h1 : (F.trans G).toContinuousMap (1, z) = inc (K (1, r z)) := (F.trans G).map_one_left z
    rw [h1]
    exact K1 _
  · have hr : r z = ⟨z, hWY hz⟩ := 
      Subtype.ext (congrArg (fun w : Z => (w : X)) (Hf 1 z (hWY hz)))
    change (F.trans G) (t, z) = z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · exact Hf _ z (hWY hz)
    · change inc (K (_, r z)) = z
      rw [hr, Kf _ _ hz]
      rfl

/-- A strong deformation retract, in terms of a retraction and a relative homotopy. -/
theorem exists_retraction (h : DeformsOnto Z Y) :
    ∃ r : C(Z, Y), (∀ z : Z, (z : X) ∈ Y → (r z : X) = z) ∧
      Nonempty ((ContinuousMap.id Z).HomotopyRel
        ((ContinuousMap.inclusion h.subset).comp r) (Subtype.val ⁻¹' Y)) := by
  obtain ⟨hYZ, H, H0, H1, Hf⟩ := h
  exact ⟨⟨fun z => ⟨H (1, z), H1 z⟩, by fun_prop⟩, fun z hz => congrArg Subtype.val (Hf 1 z hz),
    ⟨{ toContinuousMap := H
       map_zero_left := H0
       map_one_left := fun _ => rfl
       prop' := fun t z hz => Hf t z hz }⟩⟩

/-- The inclusion of a strong deformation retract is a homotopy equivalence. -/
theorem exists_homotopyEquiv (h : DeformsOnto Z Y) :
    ∃ e : Y ≃ₕ Z, e.toFun = ContinuousMap.inclusion h.subset := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_retraction
  refine ⟨⟨ContinuousMap.inclusion h.subset, r, ?_, ⟨H.toHomotopy.symm⟩⟩, rfl⟩
  have e : r.comp (ContinuousMap.inclusion h.subset) = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => Subtype.ext (hr _ y.2)
  rw [e]

/-- A strong deformation retract is homotopy equivalent to the space. -/
theorem nonempty_homotopyEquiv (h : DeformsOnto Z Y) : Nonempty (Z ≃ₕ Y) :=
  ⟨h.exists_homotopyEquiv.choose.symm⟩

end DeformsOnto

/-- A strong deformation retraction of a space onto a subset. -/
theorem deformsOnto_univ_iff {Y : Set X} : DeformsOnto univ Y ↔
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ Y) ∧ ∀ t, ∀ x ∈ Y, H (t, x) = x := by
  constructor
  · rintro ⟨-, H, H0, H1, Hf⟩
    exact ⟨⟨fun p => H (p.1, ⟨p.2, mem_univ _⟩), by fun_prop⟩,
      fun x => congrArg Subtype.val (H0 _), fun x => H1 _,
      fun t x hx => congrArg Subtype.val (Hf t ⟨x, mem_univ _⟩ hx)⟩
  · rintro ⟨H, H0, H1, Hf⟩
    exact ⟨subset_univ _, ⟨fun p => ⟨H (p.1, p.2), mem_univ _⟩, by fun_prop⟩,
      fun x => Subtype.ext (H0 _), fun x => H1 _, fun t x hx => Subtype.ext (Hf t _ hx)⟩

/-- An embedding `f` of a space `Z'` with image `Z` carries strong deformation retracts of `Z'` to
strong deformation retracts of `Z`. -/
theorem DeformsOnto.image {X' : Type v} [TopologicalSpace X'] {f : X' → X} (hf : IsEmbedding f)
    {Z' Y' : Set X'} (h : DeformsOnto Z' Y') : DeformsOnto (f '' Z') (f '' Y') := by
  obtain ⟨hYZ, H, H0, H1, Hf⟩ := h
  let e : Z' ≃ₜ (f '' Z' : Set X) := hf.homeomorphImage Z'
  have he : ∀ z : Z', (e z : X) = f z := fun z => rfl
  have hes : ∀ x : f '' Z', f (e.symm x) = x := fun x => by rw [← he, e.apply_symm_apply]
  refine ⟨image_mono hYZ, ⟨fun p => e (H (p.1, e.symm p.2)), by fun_prop⟩, fun x => ?_,
    fun x => ?_, fun t x hx => ?_⟩
  · exact (congrArg e (H0 _)).trans (e.apply_symm_apply x)
  · exact mem_image_of_mem f (H1 _)
  · obtain ⟨y, hy, hyx⟩ := hx
    have : (e.symm x : X') ∈ Y' := by
      rwa [← hf.injective (hyx.trans (hes x).symm)]
    exact (congrArg e (Hf t _ this)).trans (e.apply_symm_apply x)

end DeformsOnto

/-! ### The complement of an open ball in a sphere -/

section Sphere

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A retract of a contractible space is contractible. -/
theorem contractibleSpace_of_leftInverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace B] (i : C(A, B)) (r : C(B, A)) (h : ∀ a, r (i a) = a) :
    ContractibleSpace A := by
  refine (contractible_iff_id_nullhomotopic A).mpr ?_
  obtain ⟨b, hb⟩ := id_nullhomotopic B
  refine ⟨r b, ?_⟩
  have h₁ : (r.comp (ContinuousMap.id B)).comp i = ContinuousMap.id A := ContinuousMap.ext h
  have h₂ := ((ContinuousMap.Homotopic.refl r).comp hb).comp (ContinuousMap.Homotopic.refl i)
  rwa [h₁] at h₂

/-- **Transitivity of the homotopy extension property.** If `S` has the homotopy extension property
in `B` and `A ⊆ S` has it in `S`, then `A` has it in `B`. -/
theorem hasHomotopyExtensionProperty_trans {B : Type u} [TopologicalSpace B] {S A : Set B}
    (hAS : A ⊆ S) (hS : HasHomotopyExtensionProperty S)
    (hA : HasHomotopyExtensionProperty (Subtype.val ⁻¹' A : Set S)) :
    HasHomotopyExtensionProperty A := by
  rw [hasHomotopyExtensionProperty_iff]
  intro Y _ f H hH
  obtain ⟨G, hG₀, hG⟩ := hA.exists_extension (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (H.comp ⟨fun p => (p.1, ⟨p.2, p.2.2⟩), by fun_prop⟩) fun a => hH ⟨a, a.2⟩
  obtain ⟨K, hK₀, hK⟩ := hS.exists_extension f G hG₀
  exact ⟨K, hK₀, fun t a => (hK t ⟨a, hAS a.2⟩).trans (hG t ⟨⟨a, hAS a.2⟩, a.2⟩)⟩

variable {A : Set (sphere (0 : E) 1)} (hA : IsClosed A)
  (g : C(closedBall (0 : F) 1, sphere (0 : E) 1))
  (hg : Function.Injective g) (hcov : A ∪ range g = univ) (hgA : ∀ x, g x ∈ A ↔ ‖(x : F)‖ = 1)

include hA hg hcov hgA in
/-- **The complement of an open ball in a sphere is contractible.** Let `g` be an injective map of a
closed ball into a sphere, and suppose that the complement `A` of the image of the open ball is
closed. Then `A` is contractible. It is a retract of the sphere without the centre `g 0`, by the
radial projection of the ball. -/
theorem contractibleSpace_sphere_diff_openBall : ContractibleSpace A := by
  have hge : IsClosedEmbedding g := g.continuous.isClosedEmbedding hg
  let o : closedBall (0 : F) 1 := ⟨0, by simp⟩
  have ho : g o ∉ A := fun h => by simpa [o] using (hgA o).mp h
  have := contractibleSpace_sphere_compl_singleton (g o)
  let P : Set (sphere (0 : E) 1) := {g o}ᶜ
  -- The radial projection of the punctured ball to the boundary sphere.
  have hne : ∀ x : g ⁻¹' P, (0 : ℝ) < ‖(x.1 : F)‖ := fun x => norm_pos_iff.mpr fun h =>
    x.2 (congrArg g (Subtype.ext h : x.1 = o))
  let ρ : C(g ⁻¹' P, A) := ⟨fun x => ⟨g ⟨‖(x.1 : F)‖⁻¹ • (x.1 : F), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x).ne']⟩,
      (hgA _).mpr (by
        dsimp only
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x).ne'])⟩, by
    refine Continuous.subtype_mk (g.continuous.comp (Continuous.subtype_mk ?_ _)) _
    have h : Continuous fun x : g ⁻¹' P => (x.1 : F) := by fun_prop
    exact (h.norm.inv₀ fun x => (hne x).ne').smul h⟩
  let r : C(P, A) := ContinuousMap.glueClosedEmbeddings
    (i := P.restrictPreimage (Subtype.val : A → sphere (0 : E) 1)) (j := P.restrictPreimage g)
    ⟨fun a => a.1, by fun_prop⟩ ρ
    (hA.isClosedEmbedding_subtypeVal.restrictPreimage P) (hge.restrictPreimage P)
    (eq_univ_of_forall fun p => by
      obtain hp | ⟨x, hx⟩ := (hcov.symm ▸ mem_univ p.1 : p.1 ∈ A ∪ range g)
      · exact Or.inl ⟨⟨⟨p.1, hp⟩, p.2⟩, rfl⟩
      · exact Or.inr ⟨⟨x, by rw [mem_preimage, hx]; exact p.2⟩, Subtype.ext hx⟩)
    fun a x h => by
      have h' : (a.1 : sphere (0 : E) 1) = g x := congrArg Subtype.val h
      have hx : ‖(x.1 : F)‖ = 1 := (hgA _).mp (h' ▸ a.1.2)
      refine Subtype.ext (h'.trans (congrArg g (Subtype.ext ?_)))
      change (x.1 : F) = ‖(x.1 : F)‖⁻¹ • (x.1 : F)
      rw [hx, inv_one, one_smul]
  refine contractibleSpace_of_leftInverse (B := P)
    ⟨fun a => ⟨a, fun h => ho (mem_singleton_iff.mp h ▸ a.2)⟩, by fun_prop⟩ r fun a => ?_
  exact ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _
    (⟨a, fun h => ho (mem_singleton_iff.mp h ▸ a.2)⟩ : (Subtype.val : A → _) ⁻¹' P)

omit [NormedSpace ℝ E] in
include hA hg hcov hgA in
/-- The complement of an open ball in a sphere has the homotopy extension property, if it is closed.
-/
theorem hasHomotopyExtensionProperty_sphere_diff_openBall : HasHomotopyExtensionProperty A := by
  have hge : IsClosedEmbedding g := g.continuous.isClosedEmbedding hg
  rw [hasHomotopyExtensionProperty_iff]
  intro Y _ f H hH
  obtain ⟨G, hG₀, hG⟩ :=
    (hasHomotopyExtensionProperty_sphere_closedBall (E := F)).exists_extension_of_isClosed
      (isClosed_sphere.preimage continuous_subtype_val) (f.comp g)
      (H.comp ⟨fun p => (p.1, ⟨g p.2, (hgA _).mpr (mem_sphere_zero_iff_norm.mp p.2.2)⟩),
        by fun_prop⟩) fun a => hH _
  let K : C(I × sphere (0 : E) 1, Y) := ContinuousMap.glueClosedEmbeddings
    (i := Prod.map id (Subtype.val : A → sphere (0 : E) 1)) (j := Prod.map id g) H G
    (IsClosedEmbedding.id.prodMap hA.isClosedEmbedding_subtypeVal)
    (IsClosedEmbedding.id.prodMap hge)
    (eq_univ_of_forall fun p => by
      obtain hp | ⟨x, hx⟩ := (hcov.symm ▸ mem_univ p.2 : p.2 ∈ A ∪ range g)
      · exact Or.inl ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
      · exact Or.inr ⟨(p.1, x), Prod.ext rfl hx⟩)
    fun p q h => by
      obtain ⟨t, a⟩ := p
      obtain ⟨s, x⟩ := q
      obtain ⟨rfl, hx⟩ : t = s ∧ (a : sphere (0 : E) 1) = g x := Prod.ext_iff.mp h
      have hxs : x ∈ (Subtype.val ⁻¹' sphere (0 : F) 1 : Set (closedBall (0 : F) 1)) :=
        mem_sphere_zero_iff_norm.mpr ((hgA x).mp (hx ▸ a.2))
      refine Eq.trans ?_ (hG t ⟨x, hxs⟩).symm
      exact congrArg (fun a => H (t, a)) (Subtype.ext hx)
  have hKA : ∀ t (a : A), K (t, a) = H (t, a) := fun t a =>
    ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ (t, a)
  have hKg : ∀ t x, K (t, g x) = G (t, x) := fun t x =>
    ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ (t, x)
  refine ⟨K, fun p => ?_, hKA⟩
  obtain hp | ⟨x, rfl⟩ := (hcov.symm ▸ mem_univ p : p ∈ A ∪ range g)
  · exact (hKA 0 ⟨p, hp⟩).trans (hH _)
  · exact (hKg 0 x).trans (hG₀ x)

include hA hg hcov hgA in
/-- **A ball is pushed in from a free face.** If the complement `A` of an open ball in the boundary
sphere of a closed ball is closed, then `A` is a strong deformation retract of the closed ball. -/
theorem deformsOnto_closedBall_of_openBall :
    DeformsOnto (univ : Set (closedBall (0 : E) 1))
      {x | ∃ h : (x : E) ∈ sphere (0 : E) 1, (⟨x, h⟩ : sphere (0 : E) 1) ∈ A} := by
  set A' : Set (closedBall (0 : E) 1) :=
    {x | ∃ h : (x : E) ∈ sphere (0 : E) 1, (⟨x, h⟩ : sphere (0 : E) 1) ∈ A} with hA'
  let S : Set (closedBall (0 : E) 1) := Subtype.val ⁻¹' sphere (0 : E) 1
  let eS : sphere (0 : E) 1 ≃ₜ S :=
    { toFun := fun x => ⟨⟨x, sphere_subset_closedBall x.2⟩, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eA : A ≃ₜ A' :=
    { toFun := fun x => ⟨⟨x, sphere_subset_closedBall x.1.2⟩, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSA : HasHomotopyExtensionProperty (Subtype.val ⁻¹' A' : Set S) := by
    have h := (hasHomotopyExtensionProperty_sphere_diff_openBall hA g hg hcov hgA).image eS
    convert h using 1
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨x, h₁⟩, h₂, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
  have hHEP : HasHomotopyExtensionProperty A' :=
    hasHomotopyExtensionProperty_trans (fun x hx => hx.1)
      hasHomotopyExtensionProperty_sphere_closedBall hSA
  have : ContractibleSpace A := contractibleSpace_sphere_diff_openBall hA g hg hcov hgA
  have : ContractibleSpace A' := eA.symm.contractibleSpace
  have : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨a₀⟩ : Nonempty A' := inferInstance
  obtain ⟨r, -, ⟨H⟩⟩ := hHEP.exists_strong_deformation_retraction (.const _ a₀)
    (ContinuousMap.homotopic_of_contractibleSpace _ _)
    (ContinuousMap.homotopic_of_contractibleSpace _ _)
  exact deformsOnto_univ_iff.mpr ⟨H.toContinuousMap, H.apply_zero,
    fun x => by
      have h : H (1, x) = (r x : closedBall (0 : E) 1) := H.apply_one x
      change H (1, x) ∈ A'
      rw [h]
      exact (r x).2, fun t x hx => H.eq_fst t hx⟩

end Sphere

/-! ### Attached balls -/

section Attach

variable {X : Type u} {E F : Type v} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A strong deformation retraction of a compact space `B` onto a subset `A` extends over a space
that is the union of a closed subset `Y` and an embedded copy of `B` which meets `Y` in `A`. -/
theorem DeformsOnto.union_range {B : Type v} [TopologicalSpace B] [CompactSpace B] {Y : Set X}
    (hY : IsClosed Y) (φ : C(B, X)) (hφ : Function.Injective φ)
    (h : DeformsOnto univ (φ ⁻¹' Y)) : DeformsOnto (Y ∪ range φ) Y := by
  obtain ⟨H, H0, H1, Hf⟩ := deformsOnto_univ_iff.mp h
  let Z : Set X := Y ∪ range φ
  let Y' : Set Z := Subtype.val ⁻¹' Y
  have hY' : IsClosed Y' := hY.preimage continuous_subtype_val
  let φ' : C(B, Z) := ⟨fun x => ⟨φ x, Or.inr (mem_range_self x)⟩, by fun_prop⟩
  have hφ' : IsClosedEmbedding φ' := φ'.continuous.isClosedEmbedding fun x y h =>
    hφ (congrArg Subtype.val h)
  have hcover : Y' ∪ range φ' = univ := eq_univ_of_forall fun z => by
    obtain hz | ⟨x, hx⟩ := z.2
    · exact Or.inl hz
    · exact Or.inr ⟨x, Subtype.ext hx⟩
  have hS : ∀ x, φ' x ∈ Y' → x ∈ φ ⁻¹' Y := fun _ h => h
  refine ⟨subset_union_left, hφ'.attachDeformation hY' hS hcover H Hf,
    IsClosedEmbedding.attachDeformation_zero hφ' hY' hS hcover H Hf H0, fun z => ?_,
    fun t z hz => IsClosedEmbedding.attachDeformation_apply_of_mem hφ' hY' hS hcover H Hf t hz⟩
  exact IsClosedEmbedding.attachDeformation_one_mem (O := univ) hφ' hY' hS hcover H Hf
    (fun _ h => h) (fun x _ => H1 x) (z := z) (by rw [image_univ, hcover]; trivial)

/-- **Removal of a free pair of balls.** Let `φ` and `g` be embeddings of closed balls into a
Hausdorff space such that `g` has image in the image of the boundary sphere of `φ`. Let `Y` be a
closed set that meets the image of `g` in the image of its boundary sphere, and the image of `φ` in
the complement of the image of the open ball of `g` in the image of the boundary sphere of `φ`. Then
`Y` is a strong deformation retract of the union of `Y` with the image of `φ`. -/
theorem deformsOnto_of_freePair {Y : Set X} (hY : IsClosed Y) (φ : C(closedBall (0 : E) 1, X))
    (hφ : Function.Injective φ) (g : C(closedBall (0 : F) 1, X)) (hg : Function.Injective g)
    (hgφ : ∀ y, ∃ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 ∧ φ x = g y)
    (hgY : ∀ y, g y ∈ Y ↔ ‖(y : F)‖ = 1)
    (hφY : ∀ x, φ x ∈ Y ↔ ‖(x : E)‖ = 1 ∧ ∀ y, g y = φ x → ‖(y : F)‖ = 1) :
    DeformsOnto (Y ∪ range φ) Y := by
  refine DeformsOnto.union_range hY φ hφ ?_
  choose k hk1 hkg using hgφ
  have hφe : IsClosedEmbedding φ := φ.continuous.isClosedEmbedding hφ
  have hkc : Continuous k := hφe.isInducing.continuous_iff.mpr (by
    convert g.continuous using 1
    exact funext hkg)
  let g' : C(closedBall (0 : F) 1, sphere (0 : E) 1) :=
    ⟨fun y => ⟨k y, mem_sphere_zero_iff_norm.mpr (hk1 y)⟩, by fun_prop⟩
  have hg' : ∀ y (h : ((g' y : sphere (0 : E) 1) : E) ∈ closedBall (0 : E) 1),
      φ ⟨g' y, h⟩ = g y := fun y _ => hkg y
  let A : Set (sphere (0 : E) 1) := {x | φ ⟨x, sphere_subset_closedBall x.2⟩ ∈ Y}
  have hA : IsClosed A := hY.preimage (by fun_prop)
  have key := deformsOnto_closedBall_of_openBall hA g'
    (fun x y h => hg (by rw [← hkg, ← hkg]; exact congrArg φ (Subtype.ext (congrArg
      (fun z : sphere (0 : E) 1 => (z : E)) h))))
    (eq_univ_of_forall fun x => by
      by_cases hx : ∃ y, g y = φ ⟨x, sphere_subset_closedBall x.2⟩
      · obtain ⟨y, hy⟩ := hx
        exact Or.inr ⟨y, Subtype.ext (congrArg (fun z : closedBall (0 : E) 1 => (z : E))
          (hφ ((hkg y).trans hy)))⟩
      · exact Or.inl ((hφY _).mpr ⟨mem_sphere_zero_iff_norm.mp x.2, fun y hy =>
          (hx ⟨y, hy⟩).elim⟩))
    fun y => by
      rw [← hgY y, ← hkg y]
      rfl
  convert key using 1
  ext x
  exact ⟨fun h => ⟨mem_sphere_zero_iff_norm.mpr ((hφY x).mp h).1, h⟩, fun ⟨_, h⟩ => h⟩

open RelCWComplex in
/-- **Removal of a free pair of cells.** Let `a` and `b` be cells of a CW complex whose
characteristic maps are injective on the closed ball, such that the open cell of `a` lies in the
boundary of `b`. Let `Y` be a closed set that is disjoint from both open cells and contains the
boundary of `b` except the open cell of `a`. Then `Y` is a strong deformation retract of its union
with the two open cells. -/
theorem deformsOnto_union_openCell {C D : Set X} [RelCWComplex C D] {m n : ℕ} (a : cell C m)
    (b : cell C n) (ha : InjOn (map (D := D) m a) (closedBall 0 1))
    (hb : InjOn (map (D := D) n b) (closedBall 0 1)) (hab : openCell m a ⊆ cellFrontier n b)
    {Y : Set X} (hY : IsClosed Y) (haY : Disjoint Y (openCell m a))
    (hbY : Disjoint Y (openCell n b)) (hfY : cellFrontier n b ⊆ Y ∪ openCell m a) :
    DeformsOnto (Y ∪ (openCell m a ∪ openCell n b)) Y := by
  have hcab : closedCell m a ⊆ cellFrontier n b := by
    rw [← closure_openCell_eq_closedCell]
    exact closure_minimal hab isClosed_cellFrontier
  let φ : C(closedBall (0 : Fin n → ℝ) 1, X) := ⟨fun x => map n b x, (continuousOn n b).domRestrict⟩
  let g : C(closedBall (0 : Fin m → ℝ) 1, X) := ⟨fun x => map m a x, (continuousOn m a).domRestrict⟩
  have hball : ∀ {k : ℕ} (x : closedBall (0 : Fin k → ℝ) 1), ‖(x : Fin k → ℝ)‖ ≠ 1 →
      (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1 := fun x hx =>
    mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx)
  have hgO : ∀ y : closedBall (0 : Fin m → ℝ) 1, g y ∈ openCell m a → ‖(y : Fin m → ℝ)‖ ≠ 1 := by
    rintro y ⟨z, hz, hzy⟩ hy
    have : z = y := ha (ball_subset_closedBall hz) y.2 hzy
    rw [mem_ball_zero_iff, this, hy] at hz
    exact lt_irrefl _ hz
  have hgY : ∀ y, g y ∈ Y ↔ ‖(y : Fin m → ℝ)‖ = 1 := by
    intro y
    constructor
    · intro h
      by_contra hy
      exact haY.le_bot ⟨h, mem_image_of_mem _ (hball y hy)⟩
    · intro hy
      exact (hfY (hcab (mem_image_of_mem _ y.2))).resolve_right fun h => hgO y h hy
  have key := deformsOnto_of_freePair hY φ (fun x y h => Subtype.ext (hb x.2 y.2 h)) g
    (fun x y h => Subtype.ext (ha x.2 y.2 h))
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := hcab (mem_image_of_mem _ y.2)
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.mp hx, hxy⟩)
    hgY
    (fun x => by
      constructor
      · refine fun h => ⟨?_, fun y hy => (hgY y).mp (hy ▸ h)⟩
        by_contra hx
        exact hbY.le_bot ⟨h, mem_image_of_mem _ (hball x hx)⟩
      · rintro ⟨hx, h⟩
        refine (hfY (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hx))).resolve_right ?_
        rintro ⟨y, hy, hyx⟩
        exact (mem_ball_zero_iff.mp hy).ne (h ⟨y, ball_subset_closedBall hy⟩ hyx))
  convert key using 1
  have hr : range φ = closedCell n b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact mem_image_of_mem _ y.2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [hr, ← cellFrontier_union_openCell_eq_closedCell]
  refine Subset.antisymm (union_subset subset_union_left (union_subset ?_ ?_))
    (union_subset subset_union_left (union_subset ?_ ?_))
  · exact hab.trans (subset_union_left.trans subset_union_right)
  · exact subset_union_right.trans subset_union_right
  · exact hfY.trans (union_subset_union_right _ subset_union_left)
  · exact subset_union_right.trans subset_union_right

end Attach

end TopComb
