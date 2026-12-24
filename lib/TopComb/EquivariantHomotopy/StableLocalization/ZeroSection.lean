module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import TopComb.GCW.Adjunction

/-!
# The zero section `X → S^V ∧ X`

For a pointed `G`-space `X` and a representation `V` the inclusion `{0} ⊂ V` induces the pointed
`G`-map `X → S^V ∧ X`, `x ↦ 0 ∧ x` (`TopComb.PointedGSpace.zeroSection`; T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 194). It is natural in `X`, compatible with direct
sums and isomorphisms of representations, and an isomorphism for `V = 0`.

* `TopComb.PointedGSpace.zeroSection_homotopic_const`: if there is a `G`-map `X → V ∖ {0}`, then the
  zero section of `X⁺` is null-homotopic (the proof of III.(3.10), p. 194).
* `TopComb.PointedGSpace.exists_deformation_to_suspension`: let `A ⊆ X` be a pointed
  `G`-cofibration and `f : X → V` a `G`-map without zeros outside of `A`. Then the zero section of
  `X` factors up to homotopy as `X → S^V ∧ A → S^V ∧ X`, and the composite `A → X → S^V ∧ A` is
  homotopic to the zero section of `A`. The first map is `x ↦ θ(x) f(x) ∧ r(x)`, where `r` is the
  end of a deformation of a neighbourhood of `A` into `A` and `θ` is a function with values in
  `[0, ∞]` which vanishes on `A` and is infinite outside of the neighbourhood. This is the geometric
  part of the localization theorem for stable theories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval OnePoint TauCeti Filter

universe u v w

namespace TopComb

/-! ### Stretching vectors to infinity -/

section Stretch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Classical in
/-- The point `s / (1 - s) • v` of `S^V`, for `s ∈ [0, 1]` and `v ∈ V`; it is `∞` for `s = 1`. -/
def stretchToInfty (s : I) (v : V) : OnePoint V :=
  if s = 1 then ∞ else (((s : ℝ) / (1 - s)) • v : V)

theorem stretchToInfty_one (v : V) : stretchToInfty 1 v = ∞ := ite_eq_left rfl

theorem stretchToInfty_of_ne {s : I} (hs : s ≠ 1) (v : V) :
    stretchToInfty s v = (((s : ℝ) / (1 - s)) • v : V) := ite_eq_right hs

theorem stretchToInfty_zero (v : V) : stretchToInfty 0 v = ((0 : V) : OnePoint V) := by
  rw [stretchToInfty_of_ne (zero_ne_one' I)]
  simp

theorem smul_stretchToInfty {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (g : G) (s : I) (v : V) : stretchToInfty s (g • v) = g • stretchToInfty s v := by
  by_cases hs : s = 1
  · rw [hs, stretchToInfty_one, stretchToInfty_one, onePoint_smul_infty]
  · rw [stretchToInfty_of_ne hs, stretchToInfty_of_ne hs, onePoint_smul_coe, smul_comm g]

/-- The stretching map is continuous in all points `(s, v)` with `s ≠ 1` or `v ≠ 0`. -/
theorem continuousAt_stretchToInfty [FiniteDimensional ℝ V] {s : I} {v : V} (h : s = 1 → v ≠ 0) :
    ContinuousAt (fun p : I × V ↦ stretchToInfty p.1 p.2) (s, v) := by
  have hpr : Continuous fun p : I × V ↦ ((p.1 : I) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  by_cases hs : s = 1
  · subst hs
    have hv := h rfl
    have h1 : Tendsto (fun p : I × V ↦ ((p.1 : ℝ) / (1 - p.1)) • p.2)
        (𝓝[{p | p.1 ≠ 1}] ((1 : I), v)) (cocompact V) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h2 : Tendsto (fun p : I × V ↦ (1 - (p.1 : ℝ))⁻¹) (𝓝[{p | p.1 ≠ 1}] ((1 : I), v))
          atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h3 : Tendsto (fun p : I × V ↦ 1 - (p.1 : ℝ)) (𝓝 ((1 : I), v)) (𝓝 (1 - 1)) :=
            (continuous_const.sub hpr).tendsto _
          rw [sub_self] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact sub_pos.2 (lt_of_le_of_ne p.1.2.2 fun h ↦ hp (Subtype.ext h))
      have h4 : Tendsto (fun p : I × V ↦ (p.1 : ℝ) * ‖p.2‖) (𝓝[{p | p.1 ≠ 1}] ((1 : I), v))
          (𝓝 (1 * ‖v‖)) :=
        ((hpr.mul continuous_snd.norm).tendsto _).mono_left nhdsWithin_le_nhds
      refine (h2.atTop_mul_pos (by simpa using norm_pos_iff.2 hv) h4).congr fun p ↦ ?_
      have h5 : 0 ≤ (p.1 : ℝ) / (1 - p.1) := div_nonneg p.1.2.1 (sub_nonneg.2 p.1.2.2)
      rw [norm_smul, Real.norm_of_nonneg h5]
      ring
    rw [ContinuousAt, stretchToInfty_one, ← nhdsWithin_univ, show (univ : Set (I × V)) =
      {p | p.1 ≠ 1} ∪ {p | p.1 = 1} from (by ext p; simp [em']), nhdsWithin_union, tendsto_sup]
    constructor
    · have h6 : Tendsto (fun p : I × V ↦ ((((p.1 : ℝ) / (1 - p.1)) • p.2 : V) : OnePoint V))
          (𝓝[{p | p.1 ≠ 1}] ((1 : I), v)) (𝓝 ∞) := by
        refine Tendsto.comp ?_ h1
        rw [← coclosedCompact_eq_cocompact]
        exact tendsto_coe_infty
      refine h6.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (stretchToInfty_of_ne hp _).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : p.1 = 1 := hp
      rw [hp', stretchToInfty_one]
  · have hcont : ContinuousAt
        (fun p : I × V ↦ ((((p.1 : ℝ) / (1 - p.1)) • p.2 : V) : OnePoint V)) (s, v) := by
      refine continuous_coe.continuousAt.comp ?_
      have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 fun h ↦ hs (Subtype.ext h.symm)
      exact ((hpr.continuousAt.div (continuous_const.sub hpr).continuousAt h1).smul
        continuous_snd.continuousAt)
    refine hcont.congr ?_
    have h2 : {p : I × V | p.1 ≠ 1} ∈ 𝓝 (s, v) :=
      (isOpen_ne.preimage continuous_fst).mem_nhds hs
    filter_upwards [h2] with p hp
    exact (stretchToInfty_of_ne hp _).symm

theorem continuous_stretchToInfty_comp [FiniteDimensional ℝ V] {Z : Type*} [TopologicalSpace Z]
    {s : Z → I} {f : Z → V} (hs : Continuous s) (hf : Continuous f) (h : ∀ z, s z = 1 → f z ≠ 0) :
    Continuous fun z ↦ stretchToInfty (s z) (f z) :=
  continuous_iff_continuousAt.2 fun z ↦
    (continuousAt_stretchToInfty (h z)).comp_of_eq (hs.prodMk hf).continuousAt rfl

end Stretch

/-! ### Deformations of a neighbourhood of a cofibration -/

section Deformation

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X)

/-- **A `G`-cofibration is a deformation retract of a neighbourhood**: there are a `G`-homotopy
`H : I × X → X`, relative to `A`, which starts at the identity, and an invariant function
`w : X → [0, 1]` which vanishes on `A`, such that `H(1, x) ∈ A` whenever `w(x) ≠ 1`. -/
theorem IsGCofibration.exists_relativeDeformation (h : IsGCofibration G (A : Set X)) :
    ∃ (H : C(I × X, X)) (w : C(X, I)),
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ (g : G) x, w (g • x) = w x) ∧
      (∀ x, H (0, x) = x) ∧ (∀ t, ∀ x ∈ A, H (t, x) = x) ∧ (∀ x ∈ A, w x = 0) ∧
      ∀ x, w x ≠ 1 → H (1, x) ∈ A := by
  classical
  let Z' := {p : X × I // p.2 = 0 ∨ p.1 ∈ A}
  let : MulAction G Z' := {
    smul := fun g p ↦ ⟨(g • p.1.1, p.1.2), p.2.imp_right (A.smul_mem g)⟩
    one_smul := fun p ↦ Subtype.ext (Prod.ext (one_smul G p.1.1) rfl)
    mul_smul := fun g g' p ↦ Subtype.ext (Prod.ext (mul_smul g g' p.1.1) rfl) }
  have : ContinuousSMul G Z' := ⟨((continuous_fst.smul
    (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _⟩
  let f : C(X, Z') := ⟨fun x ↦ ⟨(x, 0), Or.inl rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let φ : I × X → Z' := fun p ↦ if hx : p.2 ∈ A then ⟨(p.2, p.1), Or.inr hx⟩ else f p.2
  have hφ (t : I) (a : X) (ha : a ∈ A) : (φ (t, a)).val = (a, t) := by simp [φ, ha]
  have hφc : ContinuousOn φ (univ ×ˢ (A : Set X)) := by
    refine (IsInducing.subtypeVal (Y := X × I)
      (t := {p : X × I | p.2 = 0 ∨ p.1 ∈ A})).continuousOn_iff.2 ?_
    exact continuous_swap.continuousOn.congr fun p hp ↦ hφ p.1 p.2 hp.2
  obtain ⟨Φ, he, h0, hA⟩ := h.2.2 Z' f φ (fun _ _ ↦ rfl) hφc (by
    intro g t a ha
    apply Subtype.ext
    change (φ (t, g • a)).val = (g • (φ (t, a)).val.1, (φ (t, a)).val.2)
    rw [hφ _ _ (A.smul_mem g ha), hφ _ _ ha]) fun a ha ↦ Subtype.ext (hφ 0 a ha)
  have hfix (t : I) (a : X) (ha : a ∈ A) : (Φ (t, a)).val = (a, t) :=
    (congrArg Subtype.val (hA t a ha)).trans (hφ t a ha)
  refine ⟨⟨fun p ↦ (Φ p).val.1, (continuous_subtype_val.comp Φ.continuous).fst⟩,
    ⟨fun x ↦ σ (Φ (1, x)).val.2, continuous_symm.comp (continuous_subtype_val.comp
      (Φ.continuous.comp (continuous_const.prodMk continuous_id))).snd⟩,
    fun g t x ↦ congrArg (fun z : Z' ↦ z.val.1) (he g t x),
    fun g x ↦ (congrArg (fun z : Z' ↦ σ z.val.2) (he g 1 x)).trans rfl,
    fun x ↦ congrArg (fun z : Z' ↦ z.val.1) (h0 x),
    fun t x hx ↦ congrArg Prod.fst (hfix t x hx), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (congrArg (fun p : X × I ↦ σ p.2) (hfix 1 x hx)).trans symm_one
  · refine (Φ (1, x)).property.resolve_left fun h ↦ hx ?_
    exact (congrArg σ h).trans symm_zero

end Deformation

namespace PointedGSpace

variable {G : Type v} [Group G]

/-! ### The zero section -/

section ZeroSection

variable (V : Type) [NormedAddCommGroup V] [DistribMulAction G V]

/-- **The zero section** `X → S^V ∧ X`, `x ↦ 0 ∧ x`, induced by the inclusion `{0} ⊂ V` (T. tom
Dieck, *Transformation Groups*, p. 194). -/
def zeroSection (X : PointedGSpace.{u} G) : X ⟶ (suspension V).obj X :=
  ⟨⟨⟨fun x ↦ Smash.mk ((0 : V) : OnePoint V) x,
    Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩, fun g x ↦
      congrArg (fun v : V ↦ (Smash.mk (v : OnePoint V) (g • x) : RepSuspension G V X.smul_pt))
        (smul_zero g).symm⟩, Smash.mk_right _⟩

theorem zeroSection_apply (X : PointedGSpace.{u} G) (x : X) :
    (map (zeroSection V X)).1 x = Smash.mk ((0 : V) : OnePoint V) x := rfl

/-- The zero section is natural. -/
theorem zeroSection_naturality {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    f ≫ zeroSection V Y = zeroSection V X ≫ (suspension V).map f :=
  Subtype.ext (EquivariantMap.ext fun _ ↦ rfl)

end ZeroSection

section Representations

/-- The zero section is compatible with isomorphisms of representations. -/
theorem zeroSection_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (X : PointedGSpace.{u} G) :
    zeroSection U X ≫ suspensionCongr e he X = zeroSection V X :=
  Subtype.ext (EquivariantMap.ext fun x ↦ congrArg
    (fun v : V ↦ (Smash.mk (v : OnePoint V) x : RepSuspension G V X.smul_pt)) (map_zero e))

/-- The composite `X → S^V ∧ X → S^U ∧ S^V ∧ X ≅ S^{U ⊕ V} ∧ X` of zero sections is a zero
section. -/
theorem zeroSection_prod (U V : ComplexRep G) (X : PointedGSpace.{u} G) :
    zeroSection V X ≫ zeroSection U _ ≫ suspensionProd U V X = zeroSection (U.prod V) X :=
  Subtype.ext (EquivariantMap.ext fun x ↦ sphereSumHomeomorph_mk X.smul_pt
    (LinearEquiv.refl ℝ (U × V)) ((0 : U) : OnePoint U) ((0 : V) : OnePoint V) x)

/-- The composite `S^V ∧ X → S^V ∧ S^U ∧ X ≅ S^{V ⊕ U} ∧ X` of the zero section of `U` with the
canonical homeomorphism is `v ∧ x ↦ (v, 0) ∧ x`. -/
theorem suspension_map_zeroSection_prod_apply (U V : ComplexRep G) (X : PointedGSpace.{u} G)
    (v : V) (x : X) :
    (map ((suspension V).map (zeroSection U X) ≫ suspensionProd V U X)).1
      (Smash.mk (v : OnePoint V) x) = Smash.mk ((v, (0 : U)) : OnePoint (V × U)) x :=
  sphereSumHomeomorph_mk X.smul_pt (LinearEquiv.refl ℝ (V × U)) (v : OnePoint V)
    ((0 : U) : OnePoint U) x

end Representations

/-! ### Null-homotopic zero sections -/

/-- The pointed `G`-space `Y⁺` obtained from a `G`-space `Y` by adding a separate base point. -/
def addBasepoint (Y : Type u) [TopologicalSpace Y] [MulAction G Y] : PointedGSpace.{u} G :=
  ⟨AddBasepoint Y, Sum.inr (), AddBasepoint.smul_base⟩

/-- The constant morphism to the base point. -/
def constHom (X Y : PointedGSpace.{u} G) : X ⟶ Y := PointedEquivariantMap.const X.pt Y.smul_pt

/-- **If there is a `G`-map `u : Y → V ∖ {0}`, then the zero section `Y⁺ → S^V ∧ Y⁺` is
null-homotopic** (T. tom Dieck, *Transformation Groups*, proof of III.(3.10), p. 194): the points
`0 ∧ y` are moved along the rays through `u(y)` to `∞ ∧ y`. -/
theorem zeroSection_homotopic_const (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {Y : Type u}
    [TopologicalSpace Y] [MulAction G Y] (u : EquivariantMap G Y V) (hu : ∀ y, u y ≠ 0) :
    Homotopic (zeroSection V (addBasepoint (G := G) Y)) (constHom _ _) := by
  let f : AddBasepoint Y → V := Sum.elim u fun _ ↦ 0
  let F : I × AddBasepoint Y → RepSuspension G V (addBasepoint (G := G) Y).smul_pt := fun p ↦
    p.2.elim (fun y ↦ Smash.mk (stretchToInfty p.1 (u y)) (Sum.inl y)) fun _ ↦ Smash.base
  have hF : Continuous F := by
    have h1 : Continuous fun p : I × Y ↦ F (p.1, Sum.inl p.2) :=
      Collapse.continuous_mk.comp ((continuous_stretchToInfty_comp continuous_fst
        (u.continuous.comp continuous_snd) fun p _ ↦ hu p.2).prodMk
          (continuous_inl.comp continuous_snd))
    have h2 : Continuous fun p : I × Unit ↦ F (p.1, Sum.inr p.2) := continuous_const
    have h3 := (h1.sumElim h2).comp
      (Homeomorph.prodSumDistrib (X := I) (Y := Y) (Z := Unit)).continuous
    refine h3.congr ?_
    rintro ⟨t, y | y⟩ <;> rfl
  refine ⟨{
    toFun := F
    continuous_toFun := hF
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }, fun _ ↦ rfl⟩
  · rintro (y | y)
    · exact congrArg (fun v ↦ (Smash.mk v (Sum.inl y) : RepSuspension G V
        (addBasepoint (G := G) Y).smul_pt)) (stretchToInfty_zero (u y))
    · exact (Smash.mk_right _).symm
  · rintro (y | y)
    · exact (congrArg (fun v ↦ (Smash.mk v (Sum.inl y) : RepSuspension G V
        (addBasepoint (G := G) Y).smul_pt)) (stretchToInfty_one (u y))).trans (Smash.mk_left _)
    · rfl
  · rintro t g (y | y)
    · refine congrArg (fun v ↦ (Smash.mk v (Sum.inl (g • y)) : RepSuspension G V
        (addBasepoint (G := G) Y).smul_pt)) ?_
      exact (congrArg (stretchToInfty t) (u.map_smul g y)).trans (smul_stretchToInfty g t (u y))
    · exact (Smash.smul_base g).symm

/-! ### Deformation into the suspension of a subspace -/

section Sub

variable (X : PointedGSpace.{u} G) (A : SubMulAction G X) (hA : X.pt ∈ A)

/-- An invariant subspace which contains the base point, as a pointed `G`-space. -/
def sub : PointedGSpace.{u} G := ⟨A, ⟨X.pt, hA⟩, fun g ↦ Subtype.ext (X.smul_pt g)⟩

/-- The inclusion of an invariant subspace which contains the base point. -/
def subIncl : X.sub A hA ⟶ X := ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

variable [TopologicalSpace G] [ContinuousSMul G X]

/-- **Deformation into the suspension of a subspace.** Let `A ⊆ X` be a pointed `G`-cofibration and
let `f : X → V` be a `G`-map with `f(x) ≠ 0` for `x ∉ A`. There is a pointed `G`-map
`ψ : X → S^V ∧ A` such that the composites `A → X → S^V ∧ A` and `X → S^V ∧ A → S^V ∧ X` are
homotopic to the zero sections `x ↦ 0 ∧ x` of `A` and of `X`. -/
theorem exists_deformation_to_suspension (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (h : IsGCofibration G (A : Set X)) (f : EquivariantMap G X V) (hf : ∀ x ∉ A, f x ≠ 0) :
    ∃ ψ : X ⟶ (suspension V).obj (X.sub A hA),
      Homotopic (X.subIncl A hA ≫ ψ) (zeroSection V _) ∧
        Homotopic (ψ ≫ (suspension V).map (X.subIncl A hA)) (zeroSection V X) := by
  classical
  obtain ⟨H, w, hHG, hwG, hH0, hHA, hwA, hw⟩ := h.exists_relativeDeformation A
  have hne : ∀ x, w x = 1 → f x ≠ 0 := fun x hx ↦ hf x fun hxA ↦
    zero_ne_one' I ((hwA x hxA).symm.trans hx)
  let ψ₀ : X → RepSuspension G V (X.sub A hA).smul_pt := fun x ↦
    if hx : H (1, x) ∈ A then Smash.mk (stretchToInfty (w x) (f x)) ⟨H (1, x), hx⟩ else Smash.base
  have hψ1 : ∀ x (hx : H (1, x) ∈ A), ψ₀ x =
      Smash.mk (stretchToInfty (w x) (f x)) ⟨H (1, x), hx⟩ := fun x hx ↦ dite_eq_left hx
  have hψ2 : ∀ x, w x = 1 → ψ₀ x = Smash.base := fun x hx ↦ by
    by_cases hx' : H (1, x) ∈ A
    · rw [hψ1 x hx', hx, stretchToInfty_one]
      exact Smash.mk_left _
    · exact dite_eq_right hx'
  have hH1 : Continuous fun x : X ↦ H (1, x) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous ψ₀ := by
    have hF : IsClosed {x : X | H (1, x) ∈ A} := h.1.preimage hH1
    have hW : IsClosed {x : X | w x = 1} := isClosed_singleton.preimage w.continuous
    rw [← continuousOn_univ, show (univ : Set X) = {x : X | H (1, x) ∈ A} ∪ {x : X | w x = 1} from
      (eq_univ_of_forall fun x ↦ or_iff_not_imp_right.2 (hw x)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF hW
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun x : {x : X | H (1, x) ∈ A} ↦
          (Smash.mk (stretchToInfty (w x) (f x)) ⟨H (1, x), x.2⟩ :
            RepSuspension G V (X.sub A hA).smul_pt) :=
        Collapse.continuous_mk.comp ((continuous_stretchToInfty_comp
          (w.continuous.comp continuous_subtype_val) (f.continuous.comp continuous_subtype_val)
            fun x ↦ hne x).prodMk ((hH1.comp continuous_subtype_val).subtype_mk _))
      exact h1.congr fun x ↦ (hψ1 x x.2).symm
    · exact continuousOn_const.congr fun x hx ↦ hψ2 x hx
  have hstr : ∀ (s : I) (g : G) (x : X),
      stretchToInfty s (f (g • x)) = g • stretchToInfty s (f x) :=
    fun s g x ↦ (congrArg (stretchToInfty s) (f.map_smul g x)).trans (smul_stretchToInfty g s (f x))
  have hψG : ∀ (g : G) x, ψ₀ (g • x) = g • ψ₀ x := by
    intro g x
    by_cases hx : H (1, x) ∈ A
    · have hx' : H (1, g • x) ∈ A := by
        rw [hHG]
        exact A.smul_mem g hx
      rw [hψ1 _ hx', hψ1 _ hx, hwG, hstr]
      exact congrArg (fun a : X.sub A hA ↦ (Smash.mk (g • stretchToInfty (w x) (f x)) a :
        RepSuspension G V (X.sub A hA).smul_pt)) (Subtype.ext (hHG g 1 x))
    · have h1 : w x = 1 := by
        by_contra h1
        exact hx (hw x h1)
      rw [hψ2 x h1, hψ2 (g • x) ((hwG g x).trans h1), Smash.smul_base]
  have hψA : ∀ x (hx : x ∈ A), ψ₀ x = Smash.mk ((0 : V) : OnePoint V) ⟨x, hx⟩ := by
    intro x hx
    have h1 : H (1, x) ∈ A := by rwa [hHA 1 x hx]
    rw [hψ1 x h1, hwA x hx, stretchToInfty_zero]
    exact congrArg _ (Subtype.ext (hHA 1 x hx))
  let ψ : X ⟶ (suspension V).obj (X.sub A hA) :=
    ⟨⟨⟨ψ₀, hcont⟩, hψG⟩, (hψA _ hA).trans (Smash.mk_right _)⟩
  refine ⟨ψ, ?_, PointedEquivariantHomotopic.symm ?_⟩
  · have h1 : X.subIncl A hA ≫ ψ = zeroSection V (X.sub A hA) :=
      Subtype.ext (EquivariantMap.ext fun a ↦ hψA a.1 a.2)
    rw [h1]
    exact .refl _
  · refine ⟨{
      toFun := fun p ↦ Smash.mk (stretchToInfty (p.1 * w p.2) (f p.2)) (H p)
      continuous_toFun := Collapse.continuous_mk.comp ((continuous_stretchToInfty_comp
        (continuous_fst.mul (w.continuous.comp continuous_snd)) (f.continuous.comp continuous_snd)
          fun p hp ↦ hne p.2 ?_).prodMk H.continuous)
      map_zero_left := fun x ↦ ?_
      map_one_left := fun x ↦ ?_
      prop' := fun t g x ↦ ?_ }, fun t ↦ ?_⟩
    · refine le_antisymm le_one' (hp ▸ ?_)
      exact mul_le_of_le_one_left' le_one'
    · change Smash.mk (stretchToInfty (0 * w x) (f x)) (H (0, x)) =
        Smash.mk ((0 : V) : OnePoint V) x
      rw [zero_mul, stretchToInfty_zero, hH0]
    · change Smash.mk (stretchToInfty (1 * w x) (f x)) (H (1, x)) =
        (map ((suspension V).map (X.subIncl A hA))).1 (ψ₀ x)
      rw [one_mul]
      by_cases h1 : w x = 1
      · rw [hψ2 x h1, h1, stretchToInfty_one]
        exact (Smash.mk_left _).trans (map ((suspension V).map (X.subIncl A hA))).2.symm
      · rw [hψ1 x (hw x h1)]
        rfl
    · change Smash.mk (stretchToInfty (t * w (g • x)) (f (g • x))) (H (t, g • x)) = _
      rw [hwG, hstr, hHG]
      rfl
    · change Smash.mk _ (H (t, X.pt)) = _
      rw [hHA t _ hA]
      exact Smash.mk_right _

end Sub

end PointedGSpace

end TopComb
