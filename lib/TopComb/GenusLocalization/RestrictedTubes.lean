module

public import TopComb.ChernClasses.ThomOrientation
public import TopComb.GenusLocalization.PathFrames
public import TopComb.GenusLocalization.StageThom
public import TopComb.StageLocalization.StageBundles

/-!
# The restriction of a circle vector bundle to a subspace

Let `ξ` be a smooth circle vector bundle over `A` and let `ι : F → A` be an equivariant map, for
example the inclusion of a component of the fixed point set.

* `TopComb.GenusLocalization.RestrictedTotal`: the total space of `ι^* ξ`, as a circle space;
* `TopComb.GenusLocalization.restrictedTube`: the tube of `F` in this total space.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Manifold Module MulAction Set TauCeti Topology unitInterval
open scoped ContDiff

namespace TopComb.GenusLocalization

open StageLocalization

variable {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A)
  {F : Type} [TopologicalSpace F] [MulAction Circle F] {ι : C(F, A)}
  (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x)

/-- The total space `{(x, p) | p ∈ ξ_{ι(x)}}` of the pullback of the bundle `ξ`. -/
def RestrictedTotal (_hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) : Type :=
  {q : F × ξ.Total // q.2.proj = ι q.1}

namespace RestrictedTotal

instance : TopologicalSpace (RestrictedTotal ξ hι) := instTopologicalSpaceSubtype

/-- The map to the total space of `ξ`. -/
def toTotal : C(RestrictedTotal ξ hι, ξ.Total) :=
  ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The projection to the base. -/
def base : C(RestrictedTotal ξ hι, F) :=
  ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩

variable {ξ hι} in
theorem ext {q q' : RestrictedTotal ξ hι} (h : base ξ hι q = base ξ hι q')
    (h' : toTotal ξ hι q = toTotal ξ hι q') : q = q' := Subtype.ext (Prod.ext h h')

variable {ξ hι} in
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → RestrictedTotal ξ hι} :
    Continuous f ↔ (Continuous fun z ↦ base ξ hι (f z)) ∧ Continuous fun z ↦ toTotal ξ hι (f z) :=
  continuous_induced_rng.trans continuous_prodMk

/-- The vector `v` of the fibre of `ι^* ξ` over `x`. -/
def mk (x : F) (v : ξ.Fiber (ι x)) : RestrictedTotal ξ hι := ⟨(x, ⟨ι x, v⟩), rfl⟩

/-- The zero section. -/
def zero : C(F, RestrictedTotal ξ hι) :=
  ⟨fun x ↦ mk ξ hι x 0, continuous_iff.2 ⟨continuous_id,
    (Bundle.contMDiff_zeroSection ℝ ξ.Fiber (IB := IA) (n := 0)).continuous.comp ι.continuous⟩⟩

/-- The fibre coordinate as a point of the pullback bundle. -/
def toPullback (q : RestrictedTotal ξ hι) : TotalSpace ξ.Model (ι *ᵖ ξ.Fiber) :=
  ⟨q.1.1, cast (congrArg ξ.Fiber q.2) q.1.2.2⟩

theorem lift_toPullback (q : RestrictedTotal ξ hι) :
    Bundle.Pullback.lift ι (toPullback ξ hι q) = toTotal ξ hι q := by
  obtain ⟨⟨x, ⟨y, v⟩⟩, h⟩ := q
  obtain rfl : y = ι x := h
  rfl

/-- The total space is the total space of the pullback bundle. -/
def homeomorph : RestrictedTotal ξ hι ≃ₜ TotalSpace ξ.Model (ι *ᵖ ξ.Fiber) where
  toFun := toPullback ξ hι
  invFun v := mk ξ hι v.proj v.2
  left_inv q := ext rfl (lift_toPullback ξ hι q)
  right_inv _ := rfl
  continuous_toFun := by
    refine (inducing_pullbackTotalSpaceEmbedding ξ.Model ξ.Fiber ι).continuous_iff.2 ?_
    exact (base ξ hι).continuous.prodMk
      ((toTotal ξ hι).continuous.congr fun q ↦ (lift_toPullback ξ hι q).symm)
  continuous_invFun := continuous_iff.2 ⟨FiberBundle.continuous_proj ξ.Model _,
    Pullback.continuous_lift ξ.Model ξ.Fiber ι⟩

theorem mem_range_zero (q : RestrictedTotal ξ hι) :
    q ∈ range (zero ξ hι) ↔ (homeomorph ξ hι q).2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · exact fun h ↦ ⟨base ξ hι q, (homeomorph ξ hι).injective (congrArg
      (fun v ↦ (⟨base ξ hι q, v⟩ : TotalSpace ξ.Model (ι *ᵖ ξ.Fiber))) h.symm)⟩

/-- The multiplication by scalars in the fibres. -/
def scale : C(ℝ × RestrictedTotal ξ hι, RestrictedTotal ξ hι) :=
  ⟨fun q ↦ ⟨(q.2.1.1, fiberScale q.1 q.2.1.2), q.2.2⟩, continuous_iff.2
    ⟨(continuous_fst.comp continuous_subtype_val).comp continuous_snd,
      (contMDiff_fiberScale IA).continuous.comp
      (continuous_fst.prodMk ((toTotal ξ hι).continuous.comp continuous_snd))⟩⟩

/-- The circle action on the total space of the pullback. -/
instance : MulAction Circle (RestrictedTotal ξ hι) where
  smul g q := ⟨(g • q.1.1, g • q.1.2), by
    rw [hι, ← q.2]
    exact ξ.isGBundle.proj_smul g q.1.2⟩
  one_smul q := Subtype.ext (one_smul Circle q.1)
  mul_smul g h q := Subtype.ext (mul_smul g h q.1)

/-- The action on the total space is continuous. -/
instance [ContinuousSMul Circle F] :
    ContinuousSMul Circle (RestrictedTotal ξ hι) := by
  refine ⟨continuous_iff.2 ⟨?_, ?_⟩⟩
  · exact continuous_smul.comp (continuous_fst.prodMk ((base ξ hι).continuous.comp continuous_snd))
  · exact ξ.isGBundle.contMDiff_smul.continuous.comp
      (continuous_fst.prodMk ((toTotal ξ hι).continuous.comp continuous_snd))

end RestrictedTotal

open RestrictedTotal

variable [ContinuousSMul Circle F]

/-- **The tube of** `F` **in the total space of** `ι^* ξ`. -/
def restrictedTube :
    EquivariantTube (RestrictedTotal ξ hι) F :=
  let W : ((zero ξ hι).comp (base ξ hι)).HomotopyWith (ContinuousMap.id _)
      fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x :=
    { toFun := fun q ↦ scale ξ hι (q.1, q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun q ↦ RestrictedTotal.ext rfl ((fiberScale_zero q.1.2).trans (by
        change (⟨q.1.2.proj, 0⟩ : ξ.Total) = ⟨ι q.1.1, 0⟩
        rw [q.2]))
      map_one_left := fun q ↦ RestrictedTotal.ext rfl (fiberScale_one q.1.2)
      prop' := fun t g q ↦ RestrictedTotal.ext rfl (fiberScale_circle_smul ξ t g q.1.2) }
  { Total := RestrictedTotal ξ hι
    proj := base ξ hι
    zero := zero ξ hι
    proj_zero := fun _ ↦ rfl
    homotopic := ⟨W.toHomotopy⟩
    embed := ContinuousMap.id _
    isOpenEmbedding := .id
    isClosed_range := by
      have h : range ((ContinuousMap.id _).comp (zero ξ hι)) =
          homeomorph ξ hι ⁻¹' (zeroSectionCompl ξ.Model (ι *ᵖ ξ.Fiber))ᶜ := by
        ext q
        rw [mem_preimage, mem_compl_iff, mem_zeroSectionCompl, not_not]
        exact mem_range_zero ξ hι q
      rw [h]
      exact (isOpen_zeroSectionCompl ξ.Model _).isClosed_compl.preimage
        (homeomorph ξ hι).continuous
    proj_smul := fun _ _ ↦ rfl
    zero_smul := fun g x ↦ RestrictedTotal.ext rfl (by
      change (⟨ι (g • x), 0⟩ : ξ.Total) = g • (⟨ι x, 0⟩ : ξ.Total)
      rw [hι]
      exact (ξ.isGBundle.smul_zero g (ι x)).symm)
    embed_smul := fun _ _ ↦ rfl
    homotopicWith := ⟨W⟩ }

end TopComb.GenusLocalization
