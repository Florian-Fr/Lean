module

public import TopComb.Cohomology.BorelLocalization
public import TopComb.StageLocalization.Tubes

/-!
# Associated spaces of circle actions and equivariant tubes

Let `S` be a circle space, for example an odd sphere, and let `X` be a circle space. The orbit
space `S ×_{S¹} X` of the diagonal action is a finite-dimensional approximation of the Borel
construction of `X`. This file describes its functoriality in `X` and passes from equivariant tubes
in `X` to tubes in `S ×_{S¹} X`.

* `TopComb.StageLocalization.Stage`: the space `S ×_{S¹} X`;
* `TopComb.StageLocalization.stageMap`: the map of an equivariant map, an open embedding for
  equivariant open embeddings;
* `TopComb.StageLocalization.fiberIncl`: the inclusion `X → S ×_{S¹} X` of a fibre;
* `TopComb.StageLocalization.EquivariantTube`, `TopComb.StageLocalization.EquivariantTube.stage`:
  equivariant tubes of `F` in `X` and the tubes of `S ×_{S¹} F` in `S ×_{S¹} X` that they induce;
* `TopComb.StageLocalization.EquivariantTube.pull_fiberIncl_push`: the restriction of a
  push-forward to the fibre `X` is a push-forward from `F`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.StageLocalization

variable (S : Type) [TopologicalSpace S] [MulAction Circle S]
  {X Y Z : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y] [MulAction Circle Y]
  [TopologicalSpace Z] [MulAction Circle Z]

variable (X) in
/-- The orbit space `S ×_{S¹} X` of the diagonal circle action on `S × X`. -/
abbrev Stage : Type := orbitRel.Quotient Circle (S × X)

/-- The map `S ×_{S¹} X → S ×_{S¹} Y` of an equivariant map `X → Y`. -/
def stageMap (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g • f x) :
    C(Stage S X, Stage S Y) :=
  MilnorJoin.onOrbits ((ContinuousMap.id S).prodMap f) fun g z ↦ Prod.ext rfl (hf g z.2)

variable {S}

/-- The class of `(z, x)` in `S ×_{S¹} X`. -/
abbrev stageMk (z : S × X) : Stage S X := Quotient.mk (orbitRel Circle (S × X)) z

/-- The induced map on the class of a pair. -/
@[simp] theorem stageMap_mk (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (z : S × X) :
    stageMap S f hf (stageMk z) = stageMk (z.1, f z.2) := rfl

/-- The induced maps are functorial. -/
theorem stageMap_comp (g : C(Y, Z)) (hg : ∀ (a : Circle) y, g (a • y) = a • g y) (f : C(X, Y))
    (hf : ∀ (a : Circle) x, f (a • x) = a • f x) :
    stageMap S (g.comp f) (fun a x ↦ (congrArg g (hf a x)).trans (hg a (f x))) =
      (stageMap S g hg).comp (stageMap S f hf) :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- A class lies in the image of the induced map exactly if its second coordinate lies in the
image. -/
theorem stageMk_mem_range {f : C(X, Y)} {hf : ∀ (g : Circle) x, f (g • x) = g • f x} {z : S × Y} :
    stageMk z ∈ range (stageMap S f hf) ↔ z.2 ∈ range f := by
  constructor
  · rintro ⟨w, hw⟩
    induction w using Quotient.inductionOn with | _ w
    obtain ⟨g, hg⟩ := Quotient.exact hw
    have hg' : g • z.2 = f w.2 := congrArg Prod.snd hg
    exact ⟨g⁻¹ • w.2, by rw [hf, ← hg', inv_smul_smul]⟩
  · rintro ⟨x, hx⟩
    exact ⟨stageMk (z.1, x), by rw [stageMap_mk, hx]⟩

/-- An injective equivariant map induces an injective map. -/
theorem injective_stageMap {f : C(X, Y)} {hf : ∀ (g : Circle) x, f (g • x) = g • f x}
    (h : Function.Injective f) : Function.Injective (stageMap S f hf) := by
  intro v w hvw
  induction v using Quotient.inductionOn with | _ v
  induction w using Quotient.inductionOn with | _ w
  obtain ⟨g, hg⟩ := Quotient.exact hvw
  have h₁ : g • w.1 = v.1 := congrArg Prod.fst hg
  have h₂ : g • f w.2 = f v.2 := congrArg Prod.snd hg
  exact Quotient.sound ⟨g, Prod.ext h₁ (h (by rw [← h₂]; exact hf g w.2))⟩

/-- An equivariant open embedding induces an open embedding. -/
theorem isOpenEmbedding_stageMap [ContinuousConstSMul Circle S] [ContinuousConstSMul Circle Y]
    {f : C(X, Y)} {hf : ∀ (g : Circle) x, f (g • x) = g • f x} (h : IsOpenEmbedding f) :
    IsOpenEmbedding (stageMap S f hf) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Circle (S × Y))) :=
    isOpenQuotientMap_quotientMk
  have ho : IsOpenMap fun z : S × X ↦ Quotient.mk (orbitRel Circle (S × Y)) (z.1, f z.2) :=
    hq.isOpenMap.comp (IsOpenMap.id.prodMap h.isOpenMap)
  exact .of_continuous_injective_isOpenMap (stageMap S f hf).continuous
    (injective_stageMap h.injective)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel Circle (S × X)))
      continuous_quotient_mk' Quotient.mk_surjective ho)

/-- An equivariant map with closed image induces a map with closed image. -/
theorem isClosed_range_stageMap {f : C(X, Y)} {hf : ∀ (g : Circle) x, f (g • x) = g • f x}
    (h : IsClosed (range f)) : IsClosed (range (stageMap S f hf)) := by
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have e : (Quotient.mk (orbitRel Circle (S × Y))) ⁻¹' range (stageMap S f hf) =
      Prod.snd ⁻¹' range f := Set.ext fun _ ↦ stageMk_mem_range
  exact e ▸ h.preimage continuous_snd

/-- Equivariantly homotopic maps induce homotopic maps. -/
theorem stageMap_homotopic [ContinuousConstSMul Circle S] [ContinuousConstSMul Circle X]
    {f₀ f₁ : C(X, Y)} (h₀ : ∀ (g : Circle) x, f₀ (g • x) = g • f₀ x)
    (h₁ : ∀ (g : Circle) x, f₁ (g • x) = g • f₁ x)
    (H : f₀.HomotopicWith f₁ fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x) :
    (stageMap S f₀ h₀).Homotopic (stageMap S f₁ h₁) := by
  obtain ⟨H⟩ := H
  let F := (ContinuousMap.Homotopy.refl (ContinuousMap.id S)).prodMap H.toHomotopy
  have he (t : unitInterval) (a : Circle) (z : S × X) : F (t, a • z) = a • F (t, z) :=
    Prod.ext rfl (H.prop' t a z.2)
  exact MilnorJoin.homotopy_onOrbits (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨⟨F, he⟩⟩

/-! ### Fibres -/

variable (X) in
/-- The inclusion `x ↦ [z, x]` of the fibre `X` of `S ×_{S¹} X → S/S¹` over the class of `z`. -/
def fiberIncl (z : S) : C(X, Stage S X) :=
  ⟨fun x ↦ stageMk (z, x), continuous_quotient_mk'.comp (by fun_prop)⟩

/-- The inclusions of the fibres are natural. -/
theorem stageMap_comp_fiberIncl (z : S) (f : C(X, Y))
    (hf : ∀ (g : Circle) x, f (g • x) = g • f x) :
    (stageMap S f hf).comp (fiberIncl X z) = (fiberIncl Y z).comp f := rfl

/-! ### Equivariant tubes -/

/-- **An equivariant tube** of the circle space `F` in the circle space `Y`: a tube with a circle
action on its total space, such that all maps are equivariant and the homotopy from `zero ∘ proj` to
the identity is a homotopy through equivariant maps. -/
structure EquivariantTube (Y F : Type) [TopologicalSpace Y] [MulAction Circle Y]
    [TopologicalSpace F] [MulAction Circle F] extends Tube Y F where
  /-- The circle action on the total space. -/
  [action : MulAction Circle Total]
  [continuousConstSMul : ContinuousConstSMul Circle Total]
  proj_smul : ∀ (g : Circle) x, proj (g • x) = g • proj x
  zero_smul : ∀ (g : Circle) b, zero (g • b) = g • zero b
  embed_smul : ∀ (g : Circle) x, embed (g • x) = g • embed x
  homotopicWith : (zero.comp proj).HomotopicWith (ContinuousMap.id Total)
    fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x

namespace EquivariantTube

attribute [instance] EquivariantTube.action EquivariantTube.continuousConstSMul

variable {F : Type} [TopologicalSpace F] [MulAction Circle F] (τ : EquivariantTube Y F)

/-- The inclusion of `F` is equivariant. -/
theorem core_smul (g : Circle) (b : F) : τ.core (g • b) = g • τ.core b :=
  (congrArg τ.embed (τ.zero_smul g b)).trans (τ.embed_smul g _)

variable (S) in
/-- **The tube of** `S ×_{S¹} F` **in** `S ×_{S¹} Y` of an equivariant tube of `F` in `Y`. -/
def stage [ContinuousConstSMul Circle S] [ContinuousConstSMul Circle Y] :
    Tube (Stage S Y) (Stage S F) where
  Total := Stage S τ.Total
  proj := stageMap S τ.proj τ.proj_smul
  zero := stageMap S τ.zero τ.zero_smul
  proj_zero b := Quotient.inductionOn b fun z ↦
    congrArg (fun x ↦ stageMk (z.1, x)) (τ.proj_zero z.2)
  homotopic := by
    rw [← stageMap_comp]
    refine (stageMap_homotopic _ (fun _ _ ↦ rfl) τ.homotopicWith).trans ?_
    rw [show stageMap S (ContinuousMap.id τ.Total) (fun _ _ ↦ rfl) = ContinuousMap.id _ from
      ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl]
  embed := stageMap S τ.embed τ.embed_smul
  isOpenEmbedding := isOpenEmbedding_stageMap τ.isOpenEmbedding
  isClosed_range := by
    rw [← stageMap_comp]
    exact isClosed_range_stageMap τ.isClosed_range

section Fibre

variable [ContinuousConstSMul Circle S] [ContinuousConstSMul Circle Y]

/-- The inclusion of `S ×_{S¹} F` in `S ×_{S¹} Y`. -/
theorem stage_core : (τ.stage S).core = stageMap S τ.core τ.core_smul :=
  (stageMap_comp τ.embed τ.embed_smul τ.zero τ.zero_smul).symm

/-- A class lies in `S ×_{S¹} F` exactly if its second coordinate lies in `F`. -/
theorem stageMk_mem_range_core {z : S × Y} :
    stageMk z ∈ range (τ.stage S).core ↔ z.2 ∈ range τ.core := by
  rw [stage_core]
  exact stageMk_mem_range

/-- A class of the total space lies in the zero section exactly if its second coordinate does. -/
theorem stageMk_mem_support {z : S × τ.Total} :
    (stageMk z : (τ.stage S).Total) ∈ (τ.stage S).support ↔ z.2 ∈ τ.support :=
  stageMk_mem_range (hf := τ.zero_smul)

variable {K : Type} [CommRing K] {p r m : ℕ}

/-- The restriction `H^r(S ×_{S¹} T, S ×_{S¹} (T ∖ F)) → H^r(T, T ∖ F)` to a fibre. -/
def fiberThom (z : S) (r : ℕ) :
    (τ.stage S).ThomGroup K r →ₗ[K] τ.ThomGroup K r :=
  supportPull (A := τ.support) (B := (τ.stage S).support) (fiberIncl τ.Total z)
    (fun _ h ↦ τ.stageMk_mem_support.1 h) r

variable {τ}

/-- **The restriction of a push-forward to a fibre** is the push-forward for the tube of `F` in `Y`
and the restriction of the Thom class: `(b_!)|_Y = (b|_F)_!`. -/
theorem pull_fiberIncl_push (z : S) (t : (τ.stage S).ThomGroup K r) (h : p + r = m)
    (b : CohomologyGroup K (TopCat.of (Stage S F)) p) :
    pull (fiberIncl Y z) m (Tube.push t h b) =
      Tube.push (τ := τ.toTube) (τ.fiberThom z r t) h (pull (fiberIncl F z) p b) :=
  Tube.pull_push (τ := τ.stage S) (τ' := τ.toTube) (fiberIncl Y z) (fiberIncl F z)
    (fiberIncl τ.Total z) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ τ.stageMk_mem_support.1 h)
    (fun _ h ↦ τ.stageMk_mem_range_core.1 h) t h b

end Fibre

end EquivariantTube

end TopComb.StageLocalization
