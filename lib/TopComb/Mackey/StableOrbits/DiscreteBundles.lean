module

public import TopComb.Mackey.StableOrbits.BisetSections
public import TopComb.TransformationGroups.BundleGrothendieckGroup.Basic

/-!
# Equivariant vector bundles over finite discrete spaces and their sections

Let `X` be a discrete space. A fibrewise linear map between vector bundles, the first of them over
`X`, is continuous (`TopComb.TopVectorBundle.continuous_of_linearAt_discrete`), and every family of
finite dimensional vector spaces over `X` is a vector bundle (`TopComb.TopVectorBundle.ofFibers`).

Let the group `G` act on the finite discrete space `X`. The space of sections `Γ(E) = ∏ₓ Eₓ` of a
`G`-vector bundle `E` is a representation of `G` with `(g s)(x) = g s(g⁻¹ x)`, and `[E] ↦ [Γ(E)]` is
a homomorphism

`TopComb.EquivariantVectorBundle.pointTransfer : K_G(X) → R(G)`.

This is the transfer of the finite covering `X → Point` in equivariant `K`-theory, given by the
direct image of bundles: the fibre of the direct image over the point is `⊕ₓ Eₓ`. It is used in
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 7, p. 279.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory TauCeti

namespace TopComb

open LinearBundle BisetSections

universe u u' v v' w t

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X] [DiscreteTopology X]

omit [CompleteSpace 𝕜] in
/-- A fibrewise linear map of total spaces of vector bundles is continuous if the first bundle is a
bundle over a discrete space. -/
theorem continuous_of_linearAt_discrete {Y : Type u'} [TopologicalSpace Y]
    {E : TopVectorBundle.{u, v, w} 𝕜 X} {F : TopVectorBundle.{u', v', w} 𝕜 Y}
    (T : E.Total → F.Total) (hT : ∀ x, ∃ y, LinearAt 𝕜 T x y) : Continuous T := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  obtain ⟨y, L, hL⟩ := hT e.proj
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame e.proj
  obtain ⟨m, ψ, hψ⟩ := F.exists_localFrame y
  let M : (Fin n → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) := (ψ.coord y).comp (L.comp (φ.frame e.proj))
  have hU : IsOpen (π Unit E.Fiber ⁻¹' {e.proj}) := (isOpen_discrete _).preimage E.continuous_proj
  have h1 : ContinuousOn (fun d : E.Total ↦ φ.coord d.proj d.2) (π Unit E.Fiber ⁻¹' {e.proj}) :=
    φ.continuousOn_coord.mono (preimage_mono (singleton_subset_iff.2 hφ))
  have h2 : ContinuousOn (fun d : E.Total ↦ (⟨y, ψ.frame y (M (φ.coord d.proj d.2))⟩ : F.Total))
      (π Unit E.Fiber ⁻¹' {e.proj}) := by
    refine ψ.continuousOn_frame.comp (f := fun d : E.Total ↦ (y, M (φ.coord d.proj d.2)))
      (continuousOn_const.prodMk ((LinearMap.continuous_on_pi M).comp_continuousOn h1))
      fun d _ ↦ ⟨hψ, mem_univ _⟩
  refine (h2.congr fun d hd ↦ ?_).continuousAt (hU.mem_nhds rfl)
  obtain ⟨x, a⟩ := d
  obtain rfl : x = e.proj := hd
  change T ⟨e.proj, a⟩ = ⟨y, ψ.frame y (ψ.coord y (L (φ.frame e.proj (φ.coord e.proj a))))⟩
  rw [φ.frame_coord _ hφ, ψ.frame_coord _ hψ, hL]

section OfFibers

variable (𝕜) (A : X → Type v) [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)]
  [∀ x, FiniteDimensional 𝕜 (A x)]

/-- Coordinates on the fibres of a family of finite dimensional vector spaces. -/
def fiberCoord (e : TotalSpace Unit A) : Σ x, (Fin (Module.finrank 𝕜 (A x)) → 𝕜) :=
  ⟨e.proj, (Module.finBasis 𝕜 (A e.proj)).equivFun e.2⟩

omit [CompleteSpace 𝕜] [TopologicalSpace X] [DiscreteTopology X] in
theorem bijective_fiberCoord : Function.Bijective (fiberCoord 𝕜 A) := by
  refine ⟨?_, fun ⟨x, a⟩ ↦ ⟨⟨x, (Module.finBasis 𝕜 (A x)).equivFun.symm a⟩, ?_⟩⟩
  · rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain rfl : x = y := congrArg Sigma.fst h
    exact congrArg (TotalSpace.mk x) ((Module.finBasis 𝕜 (A x)).equivFun.injective
      (eq_of_heq (Sigma.ext_iff.1 h).2))
  · exact Sigma.ext rfl (heq_of_eq (LinearEquiv.apply_symm_apply _ _))

/-- **The vector bundle over a discrete space** with a given family of finite dimensional fibres. -/
def ofFibers : TopVectorBundle.{u, v, w} 𝕜 X :=
  let : TopologicalSpace (TotalSpace Unit A) := .induced (fiberCoord 𝕜 A) inferInstance
  { Fiber := A
    exists_trivialization := fun x ↦ by
      classical
      have hc : Continuous (fiberCoord 𝕜 A) := continuous_induced_dom
      have hπ : Continuous (π Unit A) :=
        (continuous_sigma fun _ ↦ continuous_const :
          Continuous (Sigma.fst : (Σ x, (Fin (Module.finrank 𝕜 (A x)) → 𝕜)) → X)).comp hc
      let c' : (Σ y, (Fin (Module.finrank 𝕜 (A y)) → 𝕜)) → (Fin (Module.finrank 𝕜 (A x)) → 𝕜) :=
        fun p ↦ if h : p.1 = x then h ▸ p.2 else 0
      have hc' : Continuous c' := by
        refine continuous_sigma fun y ↦ ?_
        by_cases h : y = x
        · subst h
          exact continuous_id.congr fun b ↦ by simp [c']
        · exact (continuous_const (y := (0 : Fin (Module.finrank 𝕜 (A x)) → 𝕜))).congr
            fun b ↦ by simp [c', h]
      let d : X × (Fin (Module.finrank 𝕜 (A x)) → 𝕜) → TotalSpace Unit A :=
        fun q ↦ ⟨x, (Module.finBasis 𝕜 (A x)).equivFun.symm q.2⟩
      have hd : Continuous d := by
        have h1 : Continuous fun b : Fin (Module.finrank 𝕜 (A x)) → 𝕜 ↦
            (⟨x, b⟩ : Σ y, (Fin (Module.finrank 𝕜 (A y)) → 𝕜)) :=
          continuous_sigmaMk (σ := fun y ↦ Fin (Module.finrank 𝕜 (A y)) → 𝕜)
        refine continuous_induced_rng.2 ((h1.comp continuous_snd).congr fun q ↦ ?_)
        exact Sigma.ext rfl (heq_of_eq (LinearEquiv.apply_symm_apply _ _).symm)
      let φ : LocalFrame 𝕜 A (Fin (Module.finrank 𝕜 (A x)) → 𝕜) :=
        LocalFrame.ofMaps (isOpen_discrete {x}) (c' ∘ fiberCoord 𝕜 A) d
          (hc'.comp hc).continuousOn hd.continuousOn fun y hy ↦ by
            obtain rfl : y = x := hy
            exact ⟨(Module.finBasis 𝕜 (A y)).equivFun, fun v ↦ dite_eq_left (c := y = y) rfl,
              fun _ ↦ rfl⟩
      exact φ.exists_trivialization hπ (mem_singleton x) }

end OfFibers

end TopVectorBundle

namespace EquivariantVectorBundle

section OfFibers

variable (𝕜 : Type w) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
  [MulAction G X] (A : X → Type v) [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)]
  [∀ x, FiniteDimensional 𝕜 (A x)]

/-- **The** `G`-**vector bundle over a discrete space** with a given family of finite dimensional
fibres and a given fibrewise linear action on the total space, for a discrete group `G`. -/
def ofFibers (act : MulAction G (TotalSpace Unit A))
    (h : ∀ (g : G) (x : X), LinearAt 𝕜 (fun e : TotalSpace Unit A ↦ g • e) x (g • x)) :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  { TopVectorBundle.ofFibers 𝕜 A with
    mulAction := act
    continuousSMul :=
      let E := TopVectorBundle.ofFibers 𝕜 A
      let : MulAction G E.Total := act
      ⟨continuous_prod_of_discrete_left.2 fun g ↦
        TopVectorBundle.continuous_of_linearAt_discrete (E := E) (F := E) (fun e ↦ act.smul g e)
          fun x ↦ ⟨g • x, h g x⟩⟩
    linearAt_smul := h }

end OfFibers

/-! ### The representation on the space of sections -/

section Sections

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The isomorphism `E_x ≅ E_y` of the fibres which is given by an element `g` with `g x = y`. -/
def translate (g : G) {x y : X} (h : g • x = y) : E.Fiber x ≃ₗ[𝕜] E.Fiber y :=
  (E.linearEquivAt_smul_of_eq h).choose

theorem mk_translate (g : G) {x y : X} (h : g • x = y) (v : E.Fiber x) :
    (⟨y, E.translate g h v⟩ : E.Total) = g • ⟨x, v⟩ :=
  ((E.linearEquivAt_smul_of_eq h).choose_spec v).symm

/-- **The representation of** `G` **on the space of sections** `Γ(E) = ∏ₓ Eₓ` of a `G`-vector bundle
over a discrete space: `(g s)(x) = g s(g⁻¹ x)`. -/
def sectionRep : Representation 𝕜 G (∀ x, E.Fiber x) where
  toFun g :=
    { toFun := fun s x ↦ E.translate g (smul_inv_smul g x) (s (g⁻¹ • x))
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  map_one' := LinearMap.ext fun s ↦ funext fun x ↦
      TotalSpace.mk_injective (F := Unit) (E := E.Fiber) x <| by
    refine (E.mk_translate 1 (smul_inv_smul 1 x) _).trans ((one_smul G _).trans ?_)
    exact congrArg (fun y ↦ (⟨y, s y⟩ : E.Total)) (by rw [inv_one, one_smul])
  map_mul' g g' := LinearMap.ext fun s ↦ funext fun x ↦
      TotalSpace.mk_injective (F := Unit) (E := E.Fiber) x <| by
    refine (E.mk_translate (g * g') (smul_inv_smul _ x) _).trans ((mul_smul g g' _).trans ?_)
    refine Eq.trans (congrArg (g • ·) ?_) (E.mk_translate g (smul_inv_smul g x) _).symm
    refine Eq.trans ?_ (E.mk_translate g' (smul_inv_smul g' (g⁻¹ • x)) _).symm
    exact congrArg (fun y ↦ g' • (⟨y, s y⟩ : E.Total)) (by rw [mul_inv_rev, mul_smul])

/-- The defining property of the action on sections. -/
theorem mk_sectionRep (g : G) (s : ∀ x, E.Fiber x) (x : X) :
    (⟨x, E.sectionRep g s x⟩ : E.Total) = g • ⟨g⁻¹ • x, s (g⁻¹ • x)⟩ :=
  E.mk_translate g (smul_inv_smul g x) _

end Sections

/-! ### The transfer to the point -/

section Transfer

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X] [Finite X]

/-- The fibres of a vector bundle are finite dimensional. -/
instance finiteDimensional_fiber (E : EquivariantVectorBundle.{0, v, w, t} 𝕜 G X) (x : X) :
    FiniteDimensional 𝕜 (E.Fiber x) := by
  obtain ⟨n, φ, hφ⟩ := E.exists_localFrame x
  exact Module.Finite.equiv (φ.equivAt hφ).symm

/-- The direct image of a `G`-vector bundle over a finite discrete space for the map to a point: the
representation of `G` on the space of sections. -/
def sectionObj (E : EquivariantVectorBundle.{0, w, w, t} 𝕜 G X) : FDRep 𝕜 G := FDRep.of E.sectionRep

omit [CompleteSpace 𝕜] in
/-- Isomorphic bundles have isomorphic spaces of sections. -/
theorem of_sectionObj_congr {E F : EquivariantVectorBundle.{0, w, w, t} 𝕜 G X} (i : E ≅ F) :
    SplitK0.of E.sectionObj = SplitK0.of F.sectionObj := by
  choose L hL using linearEquivAt_iso i
  refine SplitK0.of_congr (LinearEquiv.toFDRepIso (X := E.sectionObj) (Y := F.sectionObj)
    (LinearEquiv.piCongrRight L) fun g s ↦ funext fun x ↦
      TotalSpace.mk_injective (F := Unit) (E := F.Fiber) x ?_)
  refine (hL x _).symm.trans ((congrArg (total i.hom) (E.mk_sectionRep g s x)).trans ?_)
  refine (total_smul i.hom g _).trans (Eq.trans ?_ (F.mk_sectionRep g _ x).symm)
  exact congrArg (g • ·) (hL _ _)

variable [ContinuousSMul G X]

variable (𝕜 G X) in
/-- The homomorphism `[E] ↦ [Γ(E)]` on isomorphism classes. -/
def pointTransferClasses : IsoClasses.{0, w, w, t} 𝕜 G X →+ repRing 𝕜 G :=
  AddMonoidHom.mk' (Quotient.lift (fun E ↦ SplitK0.of E.sectionObj) fun _ _ ⟨i⟩ ↦
    of_sectionObj_congr i) (by
      rintro ⟨E⟩ ⟨F⟩
      refine of_eq_add_of_prod (Z := (E.whitneySum F).sectionObj) (X := E.sectionObj)
        (Y := F.sectionObj)
        { toFun := fun s ↦ (fun x ↦ (s x).1, fun x ↦ (s x).2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun p x ↦ (p.1 x, p.2 x)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } fun g s ↦ ?_
      have h (x : X) := (E.whitneySum F).mk_sectionRep g s x
      refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
      · exact TotalSpace.mk_injective (F := Unit) (E := E.Fiber) x
          ((congrArg (E.sumFst F) (h x)).trans
            ((E.sumFst_smul F g _).trans (E.mk_sectionRep g (fun x ↦ (s x).1) x).symm))
      · exact TotalSpace.mk_injective (F := Unit) (E := F.Fiber) x
          ((congrArg (E.sumSnd F) (h x)).trans
            ((E.sumSnd_smul F g _).trans (F.mk_sectionRep g (fun x ↦ (s x).2) x).symm)))

variable (𝕜 G X) in
/-- **The transfer** `K_G(X) → R(G)` of a finite discrete `G`-space `X` over a point: the class of a
`G`-vector bundle `E` is sent to the class of the representation on the space of sections
`Γ(E) = ⊕ₓ Eₓ`. -/
def pointTransfer : KGroup.{0, w, w, t} 𝕜 G X →+ repRing 𝕜 G :=
  Algebra.GrothendieckAddGroup.lift (pointTransferClasses 𝕜 G X)

theorem pointTransfer_cls (E : EquivariantVectorBundle.{0, w, w, t} 𝕜 G X) :
    pointTransfer 𝕜 G X (Algebra.GrothendieckAddGroup.of E.cls) = SplitK0.of E.sectionObj :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    (pointTransferClasses 𝕜 G X)) E.cls

end Transfer

end EquivariantVectorBundle

end TopComb
