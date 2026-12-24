module

public import TopComb.TransformationGroups.VectorBundle.LocalObject
public import TopComb.TransformationGroups.HaarIntegral
public import TopComb.TransformationGroups.OrbitStructure
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Equivariant vector bundles near a fixed point, and over tubes

Let `E` be a `G`-vector bundle over `X` and let the compact group `K` act through a homomorphism
`φ : K → G`. Near a fixed point `x` of `K`, averaging a local trivialization over `K` gives a
`K`-equivariant map from `E` to the fibre `E_x` which is an isomorphism on each fibre
(`EquivariantVectorBundle.exists_equivariant_retraction`). It follows that `E` is trivial over a
`G`-neighbourhood of every orbit which has a tube
(`EquivariantVectorBundle.exists_isTrivialOver_of_tube`), so that all `G`-vector bundles over a
`G`-space with tubes about its orbits are locally trivial
(`EquivariantVectorBundle.isLocallyTrivial_of_tubes`; T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, Corollary I.(9.3)).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction MeasureTheory

namespace TopComb

universe u v w t

open LinearBundle TwistedProduct

namespace EquivariantVectorBundle

section Retraction

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- **Bundles near a fixed point.** Let the compact group `K` act through `φ : K → G`, and let `x`
be a fixed point of `K`. There are an open `K`-invariant neighbourhood `V` of `x` and a
`K`-equivariant continuous map `T` from the part of `E` over `V` to the fibre `E_x`, which is a
linear isomorphism on each fibre. -/
theorem exists_equivariant_retraction (φ : K →* G) (hφ : Continuous φ) (x : X)
    (hx : ∀ k, φ k • x = x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (∀ k, ∀ y ∈ V, φ k • y ∈ V) ∧
      ∃ T : E.Total → E.Total, ContinuousOn T {e | e.proj ∈ V} ∧
        (∀ y ∈ V, LinearEquivAt 𝕜 T y x) ∧
          ∀ (k : K) (e : E.Total), e.proj ∈ V → T (φ k • e) = φ k • T e := by
  classical
  borelize K
  let μ : Measure K := TauCeti.haarProb K
  obtain ⟨n, c, hxc⟩ := E.exists_localFrame x
  let co : E.Total → (Fin n → 𝕜) := fun e => c.coord e.proj e.2
  let fr : (Fin n → 𝕜) → E.Total := fun a => ⟨x, c.frame x a⟩
  have hfr : Continuous fr := c.continuousOn_frame.comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => ⟨hxc, mem_univ _⟩
  have hco : ContinuousOn co {e | e.proj ∈ c.base} := c.continuousOn_coord
  have hcofr : ∀ a, co (fr a) = a := fun a => c.coord_frame x hxc a
  have hfrco : ∀ e : E.Total, e.proj = x → fr (co e) = e := by
    rintro ⟨y, v⟩ rfl
    exact congrArg (TotalSpace.mk y) (c.frame_coord y hxc v)
  have hfixproj : ∀ (k : K) (e : E.Total), e.proj = x → (φ k • e).proj = x := fun k e he => by
    rw [proj_smul, he, hx]
  -- the integrand
  let Ψ : K → E.Total → (Fin n → 𝕜) := fun k e => co (φ k • fr (co ((φ k)⁻¹ • e)))
  have hΨlin : ∀ k y, ∃ L : E.Fiber y →ₗ[𝕜] (Fin n → 𝕜), ∀ v, Ψ k ⟨y, v⟩ = L v := fun k y => by
    obtain ⟨L₁, hL₁⟩ := E.linearAt_smul (φ k)⁻¹ y
    obtain ⟨L₂, hL₂⟩ := E.linearAt_smul (φ k) x
    refine ⟨c.coord _ ∘ₗ L₂ ∘ₗ c.frame x ∘ₗ c.coord _ ∘ₗ L₁, fun v => ?_⟩
    change co (φ k • fr (co ((φ k)⁻¹ • (⟨y, v⟩ : E.Total)))) = _
    rw [show (φ k)⁻¹ • (⟨y, v⟩ : E.Total) = ⟨_, L₁ v⟩ from hL₁ v]
    change co (φ k • (⟨x, _⟩ : E.Total)) = _
    rw [show ∀ w, φ k • (⟨x, w⟩ : E.Total) = ⟨_, L₂ w⟩ from hL₂]
    rfl
  let V₀ : Set X := {y | ∀ k, φ k • y ∈ c.base}
  have hV₀inv : ∀ k, ∀ y ∈ V₀, φ k • y ∈ V₀ := fun k y hy l => by
    rw [← mul_smul, ← map_mul]
    exact hy _
  have hV₀ : IsOpen V₀ := by
    have h1 : IsClosed {p : K × X | φ p.1 • p.2 ∉ c.base} :=
      (c.isOpen_base.preimage ((hφ.comp continuous_fst).smul continuous_snd)).isClosed_compl
    have h2 := isClosedMap_snd_of_compactSpace _ h1
    have h3 : V₀ = (Prod.snd '' {p : K × X | φ p.1 • p.2 ∉ c.base})ᶜ := by
      ext y
      simp [V₀]
    rw [h3]
    exact h2.isOpen_compl
  have hxV₀ : x ∈ V₀ := fun k => by rw [hx]; exact hxc
  have hΨc : Continuous fun p : K × {e : E.Total | e.proj ∈ V₀} => Ψ p.1 p.2 := by
    have h1 : Continuous fun p : K × {e : E.Total | e.proj ∈ V₀} => (φ p.1)⁻¹ • (p.2 : E.Total) :=
      ((hφ.comp continuous_inv).comp continuous_fst).congr (fun p => by simp) |>.smul
        (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : K × {e : E.Total | e.proj ∈ V₀} =>
        co ((φ p.1)⁻¹ • (p.2 : E.Total)) := hco.comp_continuous h1 fun p => by
      change ((φ p.1)⁻¹ • (p.2 : E.Total)).proj ∈ c.base
      rw [proj_smul, ← map_inv]
      exact p.2.2 _
    refine hco.comp_continuous ((hφ.comp continuous_fst).smul (hfr.comp h2)) fun p => ?_
    change (φ p.1 • fr _).proj ∈ c.base
    rw [hfixproj _ _ rfl]
    exact hxc
  have hΨint : ∀ e : E.Total, e.proj ∈ V₀ → Integrable (fun k => Ψ k e) μ := fun e he => by
    have h1 : Continuous fun k => Ψ k e := hΨc.comp (continuous_id.prodMk
      (continuous_const (y := (⟨e, he⟩ : {e : E.Total | e.proj ∈ V₀}))))
    simpa only [integrableOn_univ] using
      h1.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  let I : E.Total → (Fin n → 𝕜) := fun e => ∫ k, Ψ k e ∂μ
  have hIc : ContinuousOn I {e | e.proj ∈ V₀} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_of_compactSpace (μ := μ)
      (fun p : K × {e : E.Total | e.proj ∈ V₀} => Ψ p.1 p.2) hΨc
  have hIlin : ∀ y ∈ V₀, ∃ L : E.Fiber y →ₗ[𝕜] (Fin n → 𝕜), ∀ v, I ⟨y, v⟩ = L v := fun y hy => by
    choose L hL using fun k => hΨlin k y
    refine ⟨{ toFun := fun v => I ⟨y, v⟩, map_add' := fun v w => ?_, map_smul' := fun a v => ?_ },
      fun _ => rfl⟩
    · change ∫ k, Ψ k ⟨y, v + w⟩ ∂μ = ∫ k, Ψ k ⟨y, v⟩ ∂μ + ∫ k, Ψ k ⟨y, w⟩ ∂μ
      rw [← integral_add (hΨint ⟨y, v⟩ hy) (hΨint ⟨y, w⟩ hy)]
      exact integral_congr_ae (.of_forall fun k => by simp only [hL, map_add])
    · change ∫ k, Ψ k ⟨y, a • v⟩ ∂μ = a • ∫ k, Ψ k ⟨y, v⟩ ∂μ
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun k => by simp only [hL, _root_.map_smul])
  -- equivariance
  have hIeq : ∀ (l : K) (e : E.Total), e.proj ∈ V₀ → I (φ l • e) = co (φ l • fr (I e)) := by
    intro l e he
    obtain ⟨L₂, hL₂⟩ := E.linearAt_smul (φ l) x
    let R : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
      LinearMap.toContinuousLinearMap (c.coord _ ∘ₗ L₂ ∘ₗ c.frame x)
    have hR : ∀ a, co (φ l • fr a) = R a := fun a => congrArg co (hL₂ _)
    have h1 : ∀ k, Ψ (l * k) (φ l • e) = R (Ψ k e) := fun k => by
      rw [← hR]
      change co (φ (l * k) • fr (co ((φ (l * k))⁻¹ • φ l • e))) =
        co (φ l • fr (co (φ k • fr (co ((φ k)⁻¹ • e)))))
      rw [hfrco (φ k • _) (hfixproj _ _ rfl), map_mul, mul_inv_rev, mul_smul, mul_smul,
        inv_smul_smul]
    calc I (φ l • e) = ∫ k, Ψ (l * k) (φ l • e) ∂μ :=
          (integral_mul_left_eq_self (fun k => Ψ k (φ l • e)) l).symm
      _ = ∫ k, R (Ψ k e) ∂μ := integral_congr_ae (.of_forall h1)
      _ = R (I e) := R.integral_comp_comm (hΨint e he)
      _ = co (φ l • fr (I e)) := (hR _).symm
  have hIx : ∀ e : E.Total, e.proj = x → I e = co e := fun e he => by
    have h1 : ∀ k, Ψ k e = co e := fun k => by
      have h2 : ((φ k)⁻¹ • e).proj = x := by rw [← map_inv, hfixproj _ _ he]
      change co (φ k • fr (co ((φ k)⁻¹ • e))) = co e
      rw [hfrco _ h2, smul_inv_smul]
    change ∫ k, Ψ k e ∂μ = _
    rw [integral_congr_ae (.of_forall h1)]
    simp
  -- the locus where the averaged map is an isomorphism
  choose L hL using hIlin
  let A : X → (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) := fun y =>
    if hy : y ∈ V₀ then LinearMap.toContinuousLinearMap (L y hy ∘ₗ c.frame y) else 0
  have hAval : ∀ y ∈ V₀, ∀ a, A y a = I ⟨y, c.frame y a⟩ := fun y hy a => by
    simp [A, hy, hL y hy]
  have hV₀c : V₀ ⊆ c.base := fun y hy => by simpa using hy 1
  have hAc : ContinuousOn A V₀ := by
    rw [continuousOn_clm_apply]
    intro a
    refine (hIc.comp (c.continuousOn_frame.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy => ⟨hV₀c hy, mem_univ a⟩) fun y hy => hy).congr fun y hy => hAval y hy a
  let V : Set X := V₀ ∩ A ⁻¹' {B | IsUnit B}
  have hV : IsOpen V := hAc.isOpen_inter_preimage hV₀ Units.isOpen
  let T : E.Total → E.Total := fun e => fr (I e)
  have hTeq : ∀ (k : K) (e : E.Total), e.proj ∈ V₀ → T (φ k • e) = φ k • T e := fun k e he => by
    change fr (I (φ k • e)) = φ k • fr (I e)
    rw [hIeq k e he, hfrco _ (hfixproj _ _ rfl)]
  have hTlin : ∀ y ∈ V₀, (y ∈ V ↔ LinearEquivAt 𝕜 T y x) := fun y hy => by
    have h1 : y ∈ V ↔ Bijective (A y) :=
      ⟨fun h => ContinuousLinearMap.isUnit_iff_bijective.1 h.2,
        fun h => ⟨hy, ContinuousLinearMap.isUnit_iff_bijective.2 h⟩⟩
    rw [h1]
    constructor
    · intro h
      let B : (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜) := .ofBijective (A y : (Fin n → 𝕜) →ₗ[𝕜] _) h
      refine ⟨((c.equivAt (hV₀c hy)).trans B).trans (c.equivAt hxc).symm, fun v => ?_⟩
      change (⟨x, _⟩ : E.Total) = ⟨x, c.frame x (A y (c.coord y v))⟩
      rw [hAval y hy, c.frame_coord y (hV₀c hy)]
    · rintro ⟨M, hM⟩
      have h2 : ⇑(A y) = c.equivAt hxc ∘ M ∘ (c.equivAt (hV₀c hy)).symm := by
        ext1 a
        change _ = co ⟨x, M (c.frame y a)⟩
        rw [← hM, hAval y hy]
        exact (hcofr _).symm
      rw [h2]
      exact (c.equivAt hxc).bijective.comp
        (M.bijective.comp (c.equivAt (hV₀c hy)).symm.bijective)
  refine ⟨V, hV, ?_, fun k y hy => ?_, T, hfr.comp_continuousOn (hIc.mono fun e he => he.1),
    fun y hy => (hTlin y hy.1).1 hy, fun k e he => hTeq k e he.1⟩
  · refine (hTlin x hxV₀).2 ((linearEquivAt_id (𝕜 := 𝕜) x).congr fun v => ?_)
    change fr (I ⟨x, v⟩) = ⟨x, v⟩
    rw [hIx _ rfl, hfrco _ rfl]
  · refine (hTlin _ (hV₀inv k y hy.1)).2 ?_
    refine (((E.linearEquivAt_smul_of_eq (hx k)).comp ((hTlin y hy.1).1 hy)).comp
      (E.linearEquivAt_smul_of_eq (g := (φ k)⁻¹) (inv_smul_smul (φ k) y))).congr fun v => ?_
    change T ⟨φ k • y, v⟩ = φ k • T ((φ k)⁻¹ • ⟨φ k • y, v⟩)
    rw [← hTeq, smul_inv_smul]
    rw [proj_smul]
    change (φ k)⁻¹ • φ k • y ∈ V₀
    rw [inv_smul_smul]
    exact hy.1

end Retraction

/-! ### Bundles over tubes -/

section Tube

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The `G`-map `G/H → X`, `g H ↦ g x`, for a point `x` fixed by `H`. -/
def orbitPointMap (H : Subgroup G) (x : X) (hx : ∀ h ∈ H, h • x = x) :
    EquivariantMap G (G ⧸ H) X where
  toFun := Quotient.lift (fun g : G => g • x) fun a b hab => by
    have h : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    have h1 := hx _ h
    change a • x = b • x
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at h1
  continuous_toFun := continuous_quot_lift _ (continuous_id.smul continuous_const)
  map_smul' g q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact mul_smul g a x

omit [IsTopologicalGroup G] in
@[simp]
theorem orbitPointMap_coe (H : Subgroup G) (x : X) (hx : ∀ h ∈ H, h • x = x) (g : G) :
    orbitPointMap H x hx (g : G ⧸ H) = g • x :=
  rfl

/-- **Bundles over tubes.** Let `H` be a compact subgroup of `G` such that `G → G/H` has a local
section, `f : U → G/H` a `G`-map from an open `G`-subset `U` of `X`, and `x` a point of `f⁻¹(eH)`
fixed by `H`. Then every `G`-vector bundle over `X` is trivial over an open `G`-subset of `U` which
contains `x`. -/
theorem exists_isTrivialOver_of_tube {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hHc : IsCompact (H : Set G)) (hs : HasLocalSection H) {U : SubMulAction G X}
    (hU : IsOpen (U : Set X)) (f : EquivariantMap G U (G ⧸ H)) (x : U)
    (hfx : f x = ((1 : G) : G ⧸ H)) (hx : ∀ h ∈ H, h • (x : X) = x) :
    ∃ U' : SubMulAction G X, IsOpen (U' : Set X) ∧ (x : X) ∈ U' ∧ U' ≤ U ∧ E.IsTrivialOver U' := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc
  obtain ⟨V, hV, hxV, hVinv, T, hTc, hTlin, hTeq⟩ :=
    E.exists_equivariant_retraction H.subtype continuous_subtype_val (x : X) fun h => hx h h.2
  have hstep : ∀ {g g' : G}, ((g : G) : G ⧸ H) = g' → ∃ h : H, g' = g * h := fun {g g'} h =>
    ⟨⟨_, QuotientGroup.eq.1 h⟩, by simp⟩
  -- the condition `g⁻¹ y ∈ V` depends on the coset of `g` only
  have hindep : ∀ {g g' : G} {y : X}, ((g : G) : G ⧸ H) = g' → g⁻¹ • y ∈ V → g'⁻¹ • y ∈ V := by
    intro g g' y h hy
    obtain ⟨k, rfl⟩ := hstep h
    rw [mul_inv_rev, mul_smul]
    simpa using hVinv k⁻¹ _ hy
  let U' : SubMulAction G X :=
    { carrier := {y | ∃ hy : y ∈ U, ∃ g : G, ((g : G) : G ⧸ H) = f ⟨y, hy⟩ ∧ g⁻¹ • y ∈ V}
      smul_mem' := by
        rintro a y ⟨hy, g, hg, hgy⟩
        refine ⟨U.smul_mem a hy, a * g, ?_, ?_⟩
        · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hg, ← f.map_smul]
          rfl
        · rwa [mul_inv_rev, mul_smul, inv_smul_smul] }
  have hU'mem : ∀ {y : X} (hy : y ∈ U') {g : G}, ((g : G) : G ⧸ H) = f ⟨y, hy.choose⟩ →
      g⁻¹ • y ∈ V := fun {y} hy {g} hg => by
    obtain ⟨g', hg', h⟩ := hy.choose_spec
    exact hindep (hg'.trans hg.symm) h
  have hU'U : U' ≤ U := fun y hy => hy.choose
  have hU' : IsOpen (U' : Set X) := by
    rw [isOpen_iff_mem_nhds]
    intro y hyU'
    obtain ⟨hy, g, hg, hgy⟩ : ∃ hy : y ∈ U, ∃ g : G, ((g : G) : G ⧸ H) = f ⟨y, hy⟩ ∧ g⁻¹ • y ∈ V :=
      hyU'
    obtain ⟨O, hO, hyO, σ, hσ, hσO⟩ := hs.exists_section (f ⟨y, hy⟩)
    have h1 : ContinuousAt (fun z : U => (σ (f z))⁻¹ • (z : X)) ⟨y, hy⟩ :=
      (((hσ.continuousAt (hO.mem_nhds hyO)).comp f.continuous.continuousAt).inv).smul
        continuous_subtype_val.continuousAt
    have h2 : {z : U | f z ∈ O ∧ (σ (f z))⁻¹ • (z : X) ∈ V} ∈ 𝓝 (⟨y, hy⟩ : U) :=
      Filter.inter_mem ((hO.preimage f.continuous).mem_nhds hyO)
        (h1.eventually_mem (hV.mem_nhds (hindep (hg.trans (hσO _ hyO).symm) hgy)))
    have h3 := hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h2
    refine Filter.mem_of_superset h3 ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨z.2, σ (f z), hσO _ hz1, hz2⟩
  refine ⟨U', hU', ⟨x.2, 1, by rw [hfx], by simpa using hxV⟩, hU'U, ?_⟩
  let f' : EquivariantMap G U' (G ⧸ H) :=
    ⟨⟨fun y => f ⟨y, hU'U y.2⟩, f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun g y => f.map_smul g ⟨y, hU'U y.2⟩⟩
  let o : EquivariantMap G (G ⧸ H) X := orbitPointMap H x hx
  -- the bundle map `e ↦ g T(g⁻¹ e)`, for `e` over `y` with `f y = g H`
  let ι : (E.restrict U').Total → E.Total := E.inducedTo (subspaceInclusion U')
  let S : G → (E.restrict U').Total → E.Total := fun g e => g • T (g⁻¹ • ι e)
  have hSmem : ∀ {g : G} {e : (E.restrict U').Total}, ((g : G) : G ⧸ H) = f' e.proj →
      (g⁻¹ • ι e).proj ∈ V := fun {g e} h => by
    rw [proj_smul]
    exact hU'mem e.proj.2 h
  have hSindep : ∀ {g g' : G} {e : (E.restrict U').Total}, ((g : G) : G ⧸ H) = f' e.proj →
      ((g' : G) : G ⧸ H) = f' e.proj → S g e = S g' e := by
    intro g g' e h h'
    obtain ⟨k, rfl⟩ := hstep (h.trans h'.symm)
    change g • T (g⁻¹ • ι e) = (g * k) • T ((g * k)⁻¹ • ι e)
    have h1 := hTeq k⁻¹ _ (hSmem h)
    simp only [Subgroup.subtype_apply, Subgroup.coe_inv] at h1
    rw [mul_inv_rev, mul_smul, mul_smul, h1, smul_inv_smul]
  choose γ hγ using fun q : G ⧸ H => QuotientGroup.mk_surjective q
  let S' : (E.restrict U').Total → E.Total := fun e => S (γ (f' e.proj)) e
  have hS' : ∀ {g : G} {e : (E.restrict U').Total}, ((g : G) : G ⧸ H) = f' e.proj →
      S' e = S g e := fun h => hSindep (hγ _) h
  have hS'c : Continuous S' := by
    refine continuous_iff_continuousAt.2 fun e => ?_
    obtain ⟨O, hO, heO, σ, hσ, hσO⟩ := hs.exists_section (f' e.proj)
    have hpr : Continuous fun e : (E.restrict U').Total => f' e.proj :=
      f'.continuous.comp (E.restrict U').continuous_proj
    have h1 : ContinuousAt (fun e : (E.restrict U').Total => σ (f' e.proj)) e :=
      (hσ.continuousAt (hO.mem_nhds heO)).comp (f := fun e : (E.restrict U').Total => f' e.proj)
        hpr.continuousAt
    have hι : Continuous ι := E.continuous_inducedTo _
    have h2 : ContinuousAt (fun e => (σ (f' e.proj))⁻¹ • ι e) e := h1.inv.smul hι.continuousAt
    have h3 : ContinuousAt T ((σ (f' e.proj))⁻¹ • ι e) :=
      hTc.continuousAt ((hV.preimage E.continuous_proj).mem_nhds (hSmem (hσO _ heO)))
    have h4 : ContinuousAt (fun e => S (σ (f' e.proj)) e) e :=
      h1.smul (ContinuousAt.comp (f := fun e => (σ (f' e.proj))⁻¹ • ι e) h3 h2)
    exact h4.congr (Filter.mem_of_superset ((hO.preimage hpr).mem_nhds heO)
      fun e' he' => (hS' (hσO _ he')).symm)
  have hS'lin : ∀ y, LinearEquivAt 𝕜 S' y (o (f' y)) := fun y => by
    have hg := hγ (f' y)
    have h1 : LinearEquivAt 𝕜 T ((γ (f' y))⁻¹ • (y : X)) x := hTlin _ (hU'mem y.2 hg)
    have h2 := (E.linearEquivAt_smul (γ (f' y)) x).comp (h1.comp
      ((E.linearEquivAt_smul (γ (f' y))⁻¹ (y : X)).comp
        (E.linearEquivAt_inducedTo (subspaceInclusion U') y)))
    have h3 : o (f' y) = γ (f' y) • (x : X) := by
      conv_lhs => rw [← hg]
      rfl
    rw [h3]
    exact h2.congr fun v => rfl
  have hS'eq : ∀ (a : G) (e : (E.restrict U').Total), S' (a • e) = a • S' e := fun a e => by
    have h1 : ((a * γ (f' e.proj) : G) : G ⧸ H) = f' (a • e).proj := by
      rw [proj_smul, f'.map_smul, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, hγ]
    rw [hS' h1]
    change (a * _) • T ((a * _)⁻¹ • ι (a • e)) = a • γ (f' e.proj) • T ((γ (f' e.proj))⁻¹ • ι e)
    rw [show ι (a • e) = a • ι e from E.inducedTo_smul _ a e, mul_inv_rev, mul_smul, mul_smul,
      inv_smul_smul]
  exact ⟨H, hH, inferInstance, E.induced o, f', ⟨isoInduced (o.comp f') S' hS'c hS'lin hS'eq ≪≫
    (inducedInduced o f' (o.comp f') (fun _ => rfl) E).symm⟩⟩

/-- **Local triviality of `G`-vector bundles** (tom Dieck, *Transformation Groups*,
Corollary I.(9.3)). Let `G` be a compact group such that `G → G/H` has a local section for the
isotropy groups `H` of `X`, let these be closed, and suppose that each `x ∈ X` has a tube, that is,
an open `G`-neighbourhood with a `G`-map to `G/G_x`. Then every `G`-vector bundle over `X` is
locally trivial. -/
theorem isLocallyTrivial_of_tubes [CompactSpace G]
    (hcl : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (hs : ∀ x : X, HasLocalSection (stabilizer G x))
    (htube : ∀ x : X, ∃ U : SubMulAction G X, IsOpen (U : Set X) ∧ x ∈ U ∧
      Nonempty (EquivariantMap G U (G ⧸ stabilizer G x))) : E.IsLocallyTrivial := by
  intro x
  obtain ⟨U, hU, hxU, ⟨f⟩⟩ := htube x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f ⟨x, hxU⟩)
  let H := stabilizer G x
  -- the point `a⁻¹ x` lies over `e H` and has the isotropy group `H`
  have hconj : ∀ h ∈ H, a⁻¹ * h * a ∈ H := fun h hh => by
    have h1 : h • f ⟨x, hxU⟩ = f ⟨x, hxU⟩ := by
      rw [← f.map_smul]
      exact congrArg f (Subtype.ext hh)
    rw [← ha, MulAction.Quotient.smul_coe, eq_comm, QuotientGroup.eq] at h1
    simpa only [smul_eq_mul, mul_assoc] using h1
  have hstab : stabilizer G (a⁻¹ • x) = H.map (MulAut.conj a⁻¹).toMonoidHom :=
    stabilizer_smul_eq_stabilizer_map_conj a⁻¹ x
  have hle : stabilizer G (a⁻¹ • x) ≤ H := by
    rw [hstab]
    rintro _ ⟨h, hh, rfl⟩
    simpa using hconj h hh
  have heq : H = stabilizer G (a⁻¹ • x) := eq_of_le_of_map_conj_eq (hcl _) hle hstab.symm
  obtain ⟨U', hU', hxU', -, ht⟩ := E.exists_isTrivialOver_of_tube (hcl x) (hcl x).isCompact (hs x)
    hU f ⟨a⁻¹ • x, U.smul_mem _ hxU⟩ (by
      have : (⟨a⁻¹ • x, U.smul_mem _ hxU⟩ : U) = a⁻¹ • ⟨x, hxU⟩ := rfl
      rw [this, f.map_smul, ← ha, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel])
    fun h hh => by
      have h1 : h ∈ stabilizer G (a⁻¹ • x) := heq ▸ hh
      exact h1
  refine ⟨U', hU'.mem_nhds ?_, ht⟩
  simpa using U'.smul_mem a hxU'

end Tube

end EquivariantVectorBundle

end TopComb
