module

public import TopComb.TransformationGroups.VectorBundleSum.WhitneySum
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# The image of an idempotent endomorphism of a vector bundle

Let `p : E → E` be an endomorphism of a vector bundle over `X` with `p² = p`. The images of the maps
`p_x : E_x → E_x` form a subbundle of `E`: with the topology of a subspace of the total space of
`E`, they are a vector bundle (`TopVectorBundle.Hom.range`). For an equivariant endomorphism `p` of
a `G`-vector bundle this is a `G`-vector bundle (`EquivariantVectorBundle.rangeBundle`), and `E` is
the Whitney sum of the images of `p` and `1 - p`
(`EquivariantVectorBundle.rangeBundleSumIso`).

Used for the orthogonal complements and the inverse bundles of T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987), I.(9.7) and Exercise I.(9.10.2).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u v v' w t

open LinearBundle

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {E : TopVectorBundle.{u, v, w} 𝕜 X}

namespace Hom

variable (p : Hom E E)

/-- The inclusion of the images of `p` in the total space of `E`. -/
def rangeTotalIncl (e : LinearBundle.Total fun x => LinearMap.range (p.app x)) : E.Total :=
  ⟨e.proj, (e.2 : E.Fiber e.proj)⟩

theorem injective_rangeTotalIncl : Injective p.rangeTotalIncl := by
  rintro ⟨x, v⟩ ⟨x', v'⟩ h
  obtain rfl : x = x' := congrArg TotalSpace.proj h
  exact congrArg (TotalSpace.mk x) (Subtype.ext (TotalSpace.mk_injective (F := Unit) x h))

/-- The topology on the union of the images of `p`, as a subspace of the total space of `E`. -/
abbrev rangeTopology : TopologicalSpace (LinearBundle.Total fun x => LinearMap.range (p.app x)) :=
  .induced p.rangeTotalIncl inferInstance

variable [CompleteSpace 𝕜] (hp : ∀ x v, p.app x (p.app x v) = p.app x v)

include hp in
/-- The images of an idempotent endomorphism are locally trivial. Near `x₀`, in the coordinates of
a local frame, the operator `A_x = p_x p_{x₀} + (1 - p_x) (1 - p_{x₀})` is invertible and maps the
image of `p_{x₀}` onto the image of `p_x`. -/
theorem range_trivialization (x₀ : X) :
    letI := p.rangeTopology
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit fun x => LinearMap.range (p.app x))),
      x₀ ∈ e.baseSet ∧
        ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : LinearMap.range (p.app y) => (e ⟨y, v⟩).2 := by
  classical
  let _ := p.rangeTopology
  have hind : IsInducing p.rangeTotalIncl := ⟨rfl⟩
  have hπ : Continuous (π Unit fun x => LinearMap.range (p.app x)) :=
    E.continuous_proj.comp hind.continuous
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame x₀
  let P : X → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) := fun x =>
    LinearMap.toContinuousLinearMap (φ.coord x ∘ₗ p.app x ∘ₗ φ.frame x)
  have hPval : ∀ x w, P x w = φ.coord x (p.app x (φ.frame x w)) := fun _ _ => rfl
  have hPc : ContinuousOn P φ.base := by
    rw [continuousOn_clm_apply]
    exact fun w => φ.continuousOn_coord.comp (p.continuous.comp_continuousOn
      (φ.continuousOn_frame.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, mem_univ w⟩)) fun x hx => hx
  have hPP : ∀ x ∈ φ.base, P x * P x = P x := fun x hx => by
    ext1 w
    change P x (P x w) = P x w
    rw [hPval, hPval, φ.frame_coord x hx, hp]
  let A : X → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) := fun x => P x * P x₀ + (1 - P x) * (1 - P x₀)
  have hAc : ContinuousOn A φ.base := (hPc.mul continuousOn_const).add
    ((continuousOn_const.sub hPc).mul continuousOn_const)
  have hA₀ : A x₀ = 1 := by
    change P x₀ * P x₀ + (1 - P x₀) * (1 - P x₀) = 1
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP x₀ hφ, sub_self, sub_zero, add_sub_cancel]
  have hAP : ∀ x ∈ φ.base, A x * P x₀ = P x * A x := fun x hx => by
    change (P x * P x₀ + (1 - P x) * (1 - P x₀)) * P x₀ =
      P x * (P x * P x₀ + (1 - P x) * (1 - P x₀))
    rw [add_mul, mul_add, mul_assoc, mul_assoc, ← mul_assoc (P x) (P x),
      ← mul_assoc (P x) (1 - P x), mul_sub (P x) 1, sub_mul 1 (P x₀), hPP x₀ hφ, hPP x hx,
      mul_one, one_mul, sub_self, sub_self, mul_zero, zero_mul]
  let V : Set X := φ.base ∩ A ⁻¹' {B | IsUnit B}
  have hV : IsOpen V := hAc.isOpen_inter_preimage φ.isOpen_base Units.isOpen
  have hxV : x₀ ∈ V := ⟨hφ, by
    change IsUnit (A x₀)
    rw [hA₀]
    exact isUnit_one⟩
  let B : X → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) := fun x => Ring.inverse (A x)
  have hBc : ContinuousOn B V := fun x hx => by
    obtain ⟨a, ha⟩ := hx.2
    have h1 : ContinuousAt Ring.inverse (A x) := ha ▸ NormedRing.inverse_continuousAt a
    exact h1.comp_continuousWithinAt ((hAc x hx.1).mono inter_subset_left)
  have hAB : ∀ x ∈ V, A x * B x = 1 := fun x hx => Ring.mul_inverse_cancel _ hx.2
  have hBA : ∀ x ∈ V, B x * A x = 1 := fun x hx => Ring.inverse_mul_cancel _ hx.2
  have hBP : ∀ x ∈ V, P x₀ * B x = B x * P x := fun x hx => by
    calc P x₀ * B x = B x * A x * (P x₀ * B x) := by rw [hBA x hx, one_mul]
      _ = B x * (A x * P x₀) * B x := by simp only [mul_assoc]
      _ = B x * P x * (A x * B x) := by rw [hAP x hx.1]; simp only [mul_assoc]
      _ = B x * P x := by rw [hAB x hx, mul_one]
  let W₀ : Submodule 𝕜 (Fin n → 𝕜) := LinearMap.range (P x₀ : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜))
  have hW₀ : ∀ w : W₀, P x₀ w = w := by
    rintro ⟨_, w, rfl⟩
    exact congrArg (fun T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) => T w) (hPP x₀ hφ)
  have happ : ∀ {S T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)}, S = T → ∀ w, S w = T w :=
    fun h w => h ▸ rfl
  let ψ : LocalFrame 𝕜 (fun x => LinearMap.range (p.app x)) W₀ := .ofMaps hV
    (fun e => (P x₀ : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).rangeRestrict
      (B e.proj (φ.coord e.proj (e.2 : E.Fiber e.proj))))
    (fun q => ⟨q.1, (p.app q.1).rangeRestrict (φ.frame q.1 (A q.1 q.2))⟩)
    (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (P x₀).continuous.comp_continuousOn (ContinuousOn.clm_apply
        (hBc.comp hπ.continuousOn fun e he => he) ?_)
      exact φ.continuousOn_coord.comp hind.continuous.continuousOn fun e he => he.1)
    (by
      rw [hind.continuousOn_iff]
      refine p.continuous.comp_continuousOn (φ.continuousOn_frame.comp
        (continuousOn_fst.prodMk ?_) fun (q : X × W₀) (hq : q ∈ V ×ˢ univ) =>
          ⟨hq.1.1, mem_univ _⟩)
      exact ContinuousOn.clm_apply (f := fun q : X × W₀ => A q.1)
        (g := fun q : X × W₀ => (q.2 : Fin n → 𝕜))
        ((hAc.mono inter_subset_left).comp continuousOn_fst fun q (hq : q ∈ V ×ˢ univ) => hq.1)
        (continuous_subtype_val.comp continuous_snd).continuousOn)
    fun x hx => by
      refine ⟨.ofLinearMap ((P x₀ : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).rangeRestrict ∘ₗ
          (B x : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) ∘ₗ φ.coord x ∘ₗ Submodule.subtype _)
        ((p.app x).rangeRestrict ∘ₗ φ.frame x ∘ₗ (A x : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) ∘ₗ
          W₀.subtype) (LinearMap.ext fun w => Subtype.ext ?_)
        (LinearMap.ext fun v => Subtype.ext ?_), fun _ => rfl, fun _ => rfl⟩
      · change P x₀ (B x (φ.coord x (p.app x (φ.frame x (A x w))))) = w
        rw [← hPval]
        have h1 : P x₀ * B x * P x * A x = P x₀ := by
          rw [mul_assoc, ← hAP x hx.1, mul_assoc, ← mul_assoc (B x), hBA x hx, one_mul, hPP x₀ hφ]
        exact (happ h1 w).trans (hW₀ w)
      · obtain ⟨_, v, rfl⟩ := v
        change p.app x (φ.frame x (A x (P x₀ (B x (φ.coord x (p.app x v)))))) = p.app x v
        have h1 : A x * P x₀ * B x = P x := by rw [hAP x hx.1, mul_assoc, hAB x hx, mul_one]
        rw [show A x (P x₀ (B x (φ.coord x (p.app x v)))) = P x (φ.coord x (p.app x v)) from
          happ h1 _, hPval, φ.frame_coord x hx.1, φ.frame_coord x hx.1, hp, hp]
  exact ψ.exists_trivialization hπ hxV

/-- **The image of an idempotent endomorphism** `p` of a vector bundle `E`, as a vector bundle: the
fibre over `x` is the image of `p_x`, and the total space is a subspace of the total space of
`E`. -/
def range : TopVectorBundle.{u, v, w} 𝕜 X where
  Fiber x := LinearMap.range (p.app x)
  topologicalSpace := p.rangeTopology
  exists_trivialization := p.range_trivialization hp

/-- The inclusion of the image of `p`. -/
def rangeIncl : Hom (p.range hp) E where
  app _ := Submodule.subtype _
  continuous_total := continuous_induced_dom

theorem isEmbedding_rangeIncl : IsEmbedding (p.rangeIncl hp).total :=
  ⟨⟨rfl⟩, p.injective_rangeTotalIncl⟩

/-- The endomorphism `p`, as a map to its image. -/
def rangeRestrict : Hom E (p.range hp) where
  app x := (p.app x).rangeRestrict
  continuous_total := continuous_induced_rng.2 p.continuous_total

theorem rangeIncl_rangeRestrict (e : E.Total) :
    (p.rangeIncl hp).total ((p.rangeRestrict hp).total e) = p.total e :=
  rfl

theorem rangeRestrict_rangeIncl (e : (p.range hp).Total) :
    (p.rangeRestrict hp).total ((p.rangeIncl hp).total e) = e := by
  refine p.injective_rangeTotalIncl ?_
  obtain ⟨x, _, v, rfl⟩ := e
  exact congrArg (TotalSpace.mk x) (hp x v)

theorem total_rangeIncl (e : (p.range hp).Total) :
    p.total ((p.rangeIncl hp).total e) = (p.rangeIncl hp).total e := by
  rw [← rangeIncl_rangeRestrict p hp, rangeRestrict_rangeIncl]

end Hom

end TopVectorBundle

/-! ### Equivariant idempotents -/

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {E F D : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

/-- The difference of two morphisms of `G`-vector bundles. -/
def subHom (f g : E ⟶ F) : E ⟶ F :=
  homMk (fun e => ⟨e.proj, fiberMap f e.proj e.2 - fiberMap g e.proj e.2⟩)
    (F.toTopVectorBundle.continuous_sub E.continuous_proj (continuous_total f) (continuous_total g))
    (fun x => ⟨fiberMap f x - fiberMap g x, fun _ => rfl⟩)
    fun a e => by
      obtain ⟨x, v⟩ := e
      obtain ⟨L, hL⟩ := E.linearAt_smul a x
      obtain ⟨M, hM⟩ := F.linearAt_smul a x
      have key : ∀ h : E ⟶ F, fiberMap h (a • x) (L v) = M (fiberMap h x v) := fun h =>
        TotalSpace.mk_injective (F := Unit) (a • x)
          ((congrArg (total h) (hL v)).symm.trans ((total_smul h a _).trans (hM _)))
      refine (congrArg (fun e : E.Total => (⟨e.proj, fiberMap f e.proj e.2 -
        fiberMap g e.proj e.2⟩ : F.Total)) (hL v)).trans ?_
      refine Eq.trans ?_ (hM _).symm
      change (⟨a • x, fiberMap f (a • x) (L v) - fiberMap g (a • x) (L v)⟩ : F.Total) = _
      rw [key, key, map_sub]

theorem fiberMap_subHom (f g : E ⟶ F) (x : X) (v : E.Fiber x) :
    fiberMap (subHom f g) x v = fiberMap f x v - fiberMap g x v :=
  TotalSpace.mk_injective (F := Unit) x (total_homMk (E := E) (F := F) _ _ _ _ ⟨x, v⟩)

@[simp]
theorem fiberMap_id (x : X) (v : E.Fiber x) : fiberMap (𝟙 E) x v = v :=
  rfl

@[simp]
theorem fiberMap_comp (f : E ⟶ F) (g : F ⟶ D) (x : X) (v : E.Fiber x) :
    fiberMap (f ≫ g) x v = fiberMap g x (fiberMap f x v) :=
  rfl

theorem hom_ext_fiberMap {f g : E ⟶ F} (h : ∀ x v, fiberMap f x v = fiberMap g x v) : f = g :=
  hom_ext fun e => congrArg (TotalSpace.mk e.proj) (h e.proj e.2)

section Idempotent

variable [CompleteSpace 𝕜] (p : E ⟶ E) (hp : p ≫ p = p)

omit [CompleteSpace 𝕜] in
include hp in
theorem fiberMap_idempotent (x : X) (v : E.Fiber x) :
    fiberMap p x (fiberMap p x v) = fiberMap p x v := by
  rw [← fiberMap_comp, hp]

/-- The underlying vector bundle of the image of the equivariant idempotent `p`. -/
abbrev rangeTop : TopVectorBundle.{u, v, w} 𝕜 X :=
  (Hom.toHom p).range (fiberMap_idempotent p hp)

/-- The inclusion of the image of `p` in the total space of `E`. -/
def rangeTopIncl : (rangeTop p hp).Total → E.Total :=
  ((Hom.toHom p).rangeIncl (fiberMap_idempotent p hp)).total

/-- The map `p`, from the total space of `E` to its image. -/
def rangeTopRestrict : E.Total → (rangeTop p hp).Total :=
  ((Hom.toHom p).rangeRestrict (fiberMap_idempotent p hp)).total

/-- The action of `g ∈ G` on the image of `p`. -/
def rangeSMul (g : G) (e : (rangeTop p hp).Total) : (rangeTop p hp).Total :=
  rangeTopRestrict p hp (g • rangeTopIncl p hp e)

theorem rangeTopIncl_rangeSMul (g : G) (e : (rangeTop p hp).Total) :
    rangeTopIncl p hp (rangeSMul p hp g e) = g • rangeTopIncl p hp e := by
  refine (Hom.toHom p).rangeIncl_rangeRestrict (fiberMap_idempotent p hp) _ |>.trans ?_
  refine (total_smul p g _).trans (congrArg (g • ·) ?_)
  exact (Hom.toHom p).total_rangeIncl (fiberMap_idempotent p hp) e

theorem injective_rangeTopIncl : Injective (rangeTopIncl p hp) :=
  ((Hom.toHom p).isEmbedding_rangeIncl (fiberMap_idempotent p hp)).injective

/-- The action of `G` on the image of `p`. -/
abbrev rangeAction : MulAction G (rangeTop p hp).Total where
  smul := rangeSMul p hp
  one_smul e := injective_rangeTopIncl p hp
    ((rangeTopIncl_rangeSMul p hp 1 e).trans (one_smul G _))
  mul_smul g h e := injective_rangeTopIncl p hp (by
    refine (rangeTopIncl_rangeSMul p hp (g * h) e).trans ((mul_smul g h _).trans ?_)
    refine Eq.trans ?_ (rangeTopIncl_rangeSMul p hp g (rangeSMul p hp h e)).symm
    exact congrArg (g • ·) (rangeTopIncl_rangeSMul p hp h e).symm)

/-- **The image of an equivariant idempotent** `p : E → E`, `p² = p`, as a `G`-vector bundle. -/
def rangeBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  letI := rangeAction p hp
  { rangeTop p hp with
    mulAction := rangeAction p hp
    continuousSMul := ⟨((Hom.toHom p).rangeRestrict (fiberMap_idempotent p hp)).continuous.comp
      (continuous_fst.smul (((Hom.toHom p).rangeIncl (fiberMap_idempotent p hp)).continuous.comp
        continuous_snd))⟩
    linearAt_smul := fun g x =>
      (((Hom.toHom p).rangeRestrict (fiberMap_idempotent p hp)).linearAt (g • x)).comp
        ((E.linearAt_smul g x).comp
          (((Hom.toHom p).rangeIncl (fiberMap_idempotent p hp)).linearAt x)) }

/-- The inclusion of the image of the idempotent `p` in `E`. -/
def rangeBundleIncl : rangeBundle p hp ⟶ E where
  toHom := (Hom.toHom p).rangeIncl (fiberMap_idempotent p hp)
  total_smul := rangeTopIncl_rangeSMul p hp

/-- The idempotent `p`, as a morphism to its image. -/
def rangeBundleRestrict : E ⟶ rangeBundle p hp where
  toHom := (Hom.toHom p).rangeRestrict (fiberMap_idempotent p hp)
  total_smul g e := injective_rangeTopIncl p hp (by
    refine Eq.trans ?_ (rangeTopIncl_rangeSMul p hp g _).symm
    exact total_smul p g e)

theorem isEmbedding_rangeBundleIncl : IsEmbedding (total (rangeBundleIncl p hp)) :=
  (Hom.toHom p).isEmbedding_rangeIncl (fiberMap_idempotent p hp)

@[simp]
theorem rangeBundleRestrict_comp_incl : rangeBundleRestrict p hp ≫ rangeBundleIncl p hp = p :=
  hom_ext fun _ => rfl

@[simp]
theorem rangeBundleIncl_comp_restrict :
    rangeBundleIncl p hp ≫ rangeBundleRestrict p hp = 𝟙 (rangeBundle p hp) :=
  hom_ext ((Hom.toHom p).rangeRestrict_rangeIncl (fiberMap_idempotent p hp))

theorem injective_fiberMap_rangeBundleIncl (x : X) :
    Injective (fiberMap (rangeBundleIncl p hp) x) :=
  Submodule.injective_subtype _

/-- The image of the inclusion of the image of `p`. -/
theorem range_fiberMap_rangeBundleIncl (x : X) :
    LinearMap.range (fiberMap (rangeBundleIncl p hp) x) = LinearMap.range (fiberMap p x) :=
  Submodule.range_subtype _

omit [CompleteSpace 𝕜] in
include hp in
theorem subHom_idempotent : subHom (𝟙 E) p ≫ subHom (𝟙 E) p = subHom (𝟙 E) p :=
  hom_ext_fiberMap fun x v => by
    simp [fiberMap_subHom, fiberMap_idempotent p hp]

variable [ContinuousSMul G X]

/-- **The splitting by an idempotent**: `E` is the Whitney sum of the images of `p` and
`1 - p`. -/
def rangeBundleSumIso :
    (rangeBundle p hp).whitneySum (rangeBundle (subHom (𝟙 E) p) (subHom_idempotent p hp)) ≅ E :=
  whitneySumIso (rangeBundleIncl p hp) (rangeBundleIncl _ (subHom_idempotent p hp)) fun x => by
    have h1 : ∀ v : LinearMap.range (fiberMap p x), fiberMap p x v = v := by
      rintro ⟨_, v, rfl⟩
      exact fiberMap_idempotent p hp x v
    have h2 : ∀ v : LinearMap.range (fiberMap (subHom (𝟙 E) p) x), fiberMap p x v = 0 := by
      rintro ⟨_, v, rfl⟩
      simp [fiberMap_subHom, fiberMap_idempotent p hp]
    change Bijective fun q : LinearMap.range (fiberMap p x) ×
      LinearMap.range (fiberMap (subHom (𝟙 E) p) x) => (q.1 : E.Fiber x) + q.2
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h0 : (a : E.Fiber x) + (b : E.Fiber x) = a' + b' := h
      have h3 : (a : E.Fiber x) = a' := by
        have := congrArg (fiberMap p x) h0
        rwa [map_add, map_add, h1 a, h1 a', h2 b, h2 b', add_zero, add_zero] at this
      rw [h3, add_right_inj] at h0
      exact Prod.ext (Subtype.ext h3) (Subtype.ext h0)
    · intro v
      refine ⟨(⟨_, v, rfl⟩, ⟨_, v, rfl⟩), ?_⟩
      change fiberMap p x v + fiberMap (subHom (𝟙 E) p) x v = v
      rw [fiberMap_subHom, fiberMap_id, add_sub_cancel]

end Idempotent

end EquivariantVectorBundle

end TopComb
