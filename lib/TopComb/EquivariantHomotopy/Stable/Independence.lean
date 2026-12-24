module

public import TopComb.EquivariantHomotopy.Stable.SphereSum
public import TopComb.LinAlg.EquivariantIsomorphismHomotopy

/-!
# The stabilization maps do not depend on the chosen isomorphism

For representations `U`, `V`, `W` of a group `G` and an equivariant isomorphism `φ : U ⊕ V ≅ W`,
let `TopComb.stabClasses` be the stabilization map
`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G`. This file proves

* `TopComb.stabClasses_stabClasses`: composites of stabilization maps are stabilization maps, and
  the map depends on `φ` only up to isomorphisms of `U`;
* `TopComb.stabClasses_eq_of_path`: isomorphisms which are connected by a path of equivariant
  isomorphisms have the same stabilization map;
* `TopComb.stabClasses_eq_of_complex`: for complex representations the stabilization map does not
  depend on `φ` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140, after (6.1)).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti Filter

namespace TopComb

/-! ### Algebraic properties -/

section Algebra

variable {G : Type*} [Group G] {U U' U'' V W Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup U''] [NormedSpace ℝ U'']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [DistribMulAction G U] [DistribMulAction G U'] [DistribMulAction G U'']
  [DistribMulAction G V] [DistribMulAction G W] [DistribMulAction G Z] {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

omit [NormedSpace ℝ V] [TopologicalSpace X] in
theorem RepSuspension.induction {p : RepSuspension G V hx₀ → Prop} (hbase : p Smash.base)
    (hmk : ∀ (v : V) x, p (Smash.mk (v : OnePoint V) x)) (z) : p z := by
  rcases Collapse.mk_or_pt z with ⟨⟨v, x⟩, rfl⟩ | rfl
  · cases v with
    | infty =>
      have h : (Smash.mk ∞ x : RepSuspension G V hx₀) = Smash.base := Smash.mk_left x
      exact (congrArg p h).mpr hbase
    | coe v => exact hmk v x
  · exact hbase

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ U'']
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem translate_congr (φ : (U × V) ≃ₗ[ℝ] W) (φ' : (U' × V) ≃ₗ[ℝ] W) {u : U} {u' : U'}
    (h : ∀ v, φ (u, v) = φ' (u', v)) (z : RepSuspension G V hx₀) :
    translate hx₀ φ u z = translate hx₀ φ' u' z := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, translate_base]
  | hmk v x => rw [translate_mk, translate_mk, h]

theorem translate_translate (ψ : (U' × W) ≃ₗ[ℝ] Z) (φ : (U × V) ≃ₗ[ℝ] W)
    (χ : (U'' × V) ≃ₗ[ℝ] Z) {u : U} {u' : U'} {u'' : U''}
    (h : ∀ v, χ (u'', v) = ψ (u', φ (u, v))) (z : RepSuspension G V hx₀) :
    translate hx₀ ψ u' (translate hx₀ φ u z) = translate hx₀ χ u'' z := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, translate_base, translate_base]
  | hmk v x => rw [translate_mk, translate_mk, translate_mk, h]

theorem translate_eq_self (φ : (U × V) ≃ₗ[ℝ] V) {u : U} (h : ∀ v, φ (u, v) = v)
    (z : RepSuspension G V hx₀) : translate hx₀ φ u z = z := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base]
  | hmk v x => rw [translate_mk, h]

omit [FiniteDimensional ℝ W] in
/-- The stabilization map depends on `φ` only up to isomorphisms of `U`. -/
theorem stabClasses_congr (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (φ' : (U' × V) ≃ₗ[ℝ] W) (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (h : ∀ u, ∃ u', ∀ v, φ (u, v) = φ' (u', v)) (c) :
    stabClasses hx₀ hy₀ φ hφ c = stabClasses hx₀ hy₀ φ' hφ' c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate hx₀ hy₀ φ hφ f fun u z ↦ ?_).symm
    obtain ⟨u', hu'⟩ := h u
    rw [translate_congr φ φ' hu', translate_congr φ φ' hu', stabMap_translate]

/-- **Composites of stabilization maps** are stabilization maps (T. tom Dieck, *Transformation
Groups*, p. 140: `b_{W,V} b_{V,U} = b_{W,U}`). -/
theorem stabClasses_stabClasses (ψ : (U' × W) ≃ₗ[ℝ] Z)
    (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p) (φ : (U × V) ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (χ : (U'' × V) ≃ₗ[ℝ] Z)
    (hχ : ∀ (g : G) p, χ (g • p) = g • χ p)
    (h : ∀ u'', ∃ u' u, ∀ v, χ (u'', v) = ψ (u', φ (u, v))) (c) :
    stabClasses hx₀ hy₀ ψ hψ (stabClasses hx₀ hy₀ φ hφ c) = stabClasses hx₀ hy₀ χ hχ c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate hx₀ hy₀ χ hχ f fun u'' z ↦ ?_)
    obtain ⟨u', u, hu⟩ := h u''
    rw [← translate_translate ψ φ χ hu, ← translate_translate ψ φ χ hu, stabMap_translate,
      stabMap_translate]

theorem stabClasses_eq_self (φ : (U × V) ≃ₗ[ℝ] V) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (h : ∀ u v, φ (u, v) = v) (c) : stabClasses hx₀ hy₀ φ hφ c = c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate hx₀ hy₀ φ hφ f fun u z ↦ ?_).symm
    rw [translate_eq_self φ (h u), translate_eq_self φ (h u)]

end Algebra

/-! ### Paths of isomorphisms -/

section Path

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The inverses of a continuous family of linear automorphisms form a continuous family. -/
theorem continuous_symm_family {T : Type*} [TopologicalSpace T] (E : T → W ≃ₗ[ℝ] W)
    (hE : Continuous fun p : T × W ↦ E p.1 p.2) :
    Continuous fun p : T × W ↦ (E p.1).symm p.2 := by
  let L : T → (W →L[ℝ] W)ˣ := fun t ↦ ContinuousLinearEquiv.toUnit (E t).toContinuousLinearEquiv
  have h1 : Continuous fun t ↦ (L t : W →L[ℝ] W) :=
    continuous_clm_apply.2 fun w ↦ hE.comp (Continuous.prodMk_left w)
  have h2 : Continuous fun t ↦ ((L t)⁻¹ : (W →L[ℝ] W)ˣ).1 := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have h3 := (NormedRing.inverse_continuousAt (L t)).comp (f := fun t ↦ (L t : W →L[ℝ] W))
      h1.continuousAt
    refine h3.congr (.of_forall fun s ↦ ?_)
    exact Ring.inverse_unit (L s)
  exact (h2.comp continuous_fst).clm_apply continuous_snd

/-- A continuous family of linear automorphisms, parametrized by a compact space, extends to a
continuous family of maps of the one-point compactification. -/
theorem continuous_onePoint_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T]
    (E : T → W ≃ₗ[ℝ] W) (hE : Continuous fun p : T × W ↦ E p.1 p.2) :
    Continuous fun p : T × OnePoint W ↦ OnePoint.map (E p.1) p.2 := by
  let F : T × OnePoint W → OnePoint W := fun p ↦ OnePoint.map (E p.1) p.2
  let j : T × W → T × OnePoint W := Prod.map id (↑)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
  have hr : ∀ p, F p ≠ ∞ → ∃ q, j q = p := by
    rintro ⟨t, w⟩ h
    cases w with
    | infty => exact absurd rfl h
    | coe w => exact ⟨(t, w), rfl⟩
  change Continuous F
  rw [continuous_iff_isClosed]
  intro C hC
  by_cases h : ∞ ∈ C
  · rw [← isOpen_compl_iff]
    have : (F ⁻¹' C)ᶜ = j '' ((fun p : T × W ↦ E p.1 p.2) ⁻¹' ((↑) ⁻¹' Cᶜ)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, rfl⟩ := hr p fun h' ↦ hp (h' ▸ h : F p ∈ C)
        exact ⟨q, hp, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [this]
    exact hj.isOpenMap _ ((hC.isOpen_compl.preimage continuous_coe).preimage hE)
  · have hK : IsCompact ((↑) ⁻¹' C : Set W) := ((isClosed_iff_of_notMem h).1 hC).2
    have : F ⁻¹' C = j '' ((fun p : T × W ↦ (p.1, (E p.1).symm p.2)) ''
        ((univ : Set T) ×ˢ ((↑) ⁻¹' C))) := by
      ext p
      constructor
      · intro hp
        obtain ⟨⟨t, w⟩, rfl⟩ := hr p fun h' ↦ h (h' ▸ hp)
        exact ⟨(t, w), ⟨(t, E t w), ⟨mem_univ _, hp⟩,
          Prod.ext rfl ((E t).symm_apply_apply w)⟩, rfl⟩
      · rintro ⟨_, ⟨⟨t, w⟩, hq, rfl⟩, rfl⟩
        change ((E t ((E t).symm w) : W) : OnePoint W) ∈ C
        rw [LinearEquiv.apply_symm_apply]
        exact hq.2
    rw [this]
    exact (((isCompact_univ.prod hK).image (continuous_fst.prodMk
      (continuous_symm_family E hE))).image hj.continuous).isClosed

variable {G : Type*} [Group G] [DistribMulAction G W] {X : Type*} [TopologicalSpace X]
  [MulAction G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

variable (hx₀) in
/-- The map `S^W ∧ X → S^W ∧ X`, `w ∧ x ↦ e(w) ∧ x`, of a linear automorphism `e`. -/
def linSmash (e : W ≃ₗ[ℝ] W) (z : RepSuspension G W hx₀) : RepSuspension G W hx₀ :=
  translate hx₀ ((LinearEquiv.uniqueProd (M₂ := PUnit.{1})).trans e) PUnit.unit z

theorem linSmash_coe (e : W ≃ₗ[ℝ] W) (w : W) (x : X) :
    linSmash hx₀ e (Smash.mk (w : OnePoint W) x) = Smash.mk (e w : OnePoint W) x :=
  translate_mk _ _ _ w x

theorem linSmash_base (e : W ≃ₗ[ℝ] W) : linSmash hx₀ e Smash.base = Smash.base :=
  translate_base _ _ _

theorem linSmash_mk (e : W ≃ₗ[ℝ] W) (w : OnePoint W) (x : X) :
    linSmash hx₀ e (Smash.mk w x) = Smash.mk (OnePoint.map e w) x := by
  cases w with
  | infty =>
    exact (congrArg (linSmash hx₀ e) (Smash.mk_left x)).trans
      ((linSmash_base e).trans (Smash.mk_left x).symm)
  | coe w => exact linSmash_coe e w x

theorem linSmash_eq_self (e : W ≃ₗ[ℝ] W) (he : ∀ w, e w = w) (z : RepSuspension G W hx₀) :
    linSmash hx₀ e z = z :=
  translate_eq_self _ (fun w ↦ he w) z

theorem linSmash_symm_apply (e : W ≃ₗ[ℝ] W) (z : RepSuspension G W hx₀) :
    linSmash hx₀ e.symm (linSmash hx₀ e z) = z := by
  induction z using RepSuspension.induction with
  | hbase => rw [linSmash_base, linSmash_base]
  | hmk v x => rw [linSmash_coe, linSmash_coe, LinearEquiv.symm_apply_apply]

theorem linSmash_smul (e : W ≃ₗ[ℝ] W) (he : ∀ (g : G) w, e (g • w) = g • e w) (g : G)
    (z : RepSuspension G W hx₀) : linSmash hx₀ e (g • z) = g • linSmash hx₀ e z := by
  induction z using RepSuspension.induction with
  | hbase => rw [Smash.smul_base, linSmash_base, Smash.smul_base]
  | hmk v x =>
    rw [linSmash_coe]
    refine (linSmash_coe e (g • v) (g • x)).trans ?_
    rw [he]
    rfl

theorem continuous_linSmash_family (E : I → W ≃ₗ[ℝ] W)
    (hE : Continuous fun p : I × W ↦ E p.1 p.2) :
    Continuous fun p : I × RepSuspension G W hx₀ ↦ linSmash hx₀ (E p.1) p.2 := by
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun p : I × (OnePoint W × X) ↦
        (Smash.mk (OnePoint.map (E p.1) p.2.1) p.2.2 : RepSuspension G W hx₀) :=
      Collapse.continuous_mk.comp (((continuous_onePoint_family E hE).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    exact h.congr fun p ↦ (linSmash_mk _ _ _).symm
  · exact continuous_const.congr fun p ↦ (linSmash_base (hx₀ := hx₀) (E p.1)).symm

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G U]
  [DistribMulAction G V] {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

theorem linSmash_translate (φ φ' : (U × V) ≃ₗ[ℝ] W) (e : W ≃ₗ[ℝ] W) {u : U}
    (h : ∀ v, e (φ (u, v)) = φ' (u, v)) (z : RepSuspension G V hx₀) :
    linSmash hx₀ e (translate hx₀ φ u z) = translate hx₀ φ' u z :=
  translate_translate _ _ _ (fun v ↦ (h v).symm) z

theorem continuous_conj_linSmash (E : I → W ≃ₗ[ℝ] W) (hE : Continuous fun p : I × W ↦ E p.1 p.2)
    {F : RepSuspension G W hx₀ → RepSuspension G W hy₀} (hF : Continuous F) :
    Continuous fun p : I × RepSuspension G W hx₀ ↦
      linSmash hy₀ (E p.1) (F (linSmash hx₀ (E p.1).symm p.2)) := by
  let A : I × RepSuspension G W hy₀ → RepSuspension G W hy₀ := fun p ↦ linSmash hy₀ (E p.1) p.2
  let B : I × RepSuspension G W hx₀ → RepSuspension G W hx₀ :=
    fun p ↦ linSmash hx₀ (E p.1).symm p.2
  have hA : Continuous A := continuous_linSmash_family E hE
  have hB : Continuous B :=
    continuous_linSmash_family (fun t ↦ (E t).symm) (continuous_symm_family E hE)
  have hC : Continuous fun p ↦ A (p.1, F (B p)) := by
    clear_value A B
    exact hA.comp (continuous_fst.prodMk (hF.comp hB))
  have hD : (fun p : I × RepSuspension G W hx₀ ↦ A (p.1, F (B p))) = fun p ↦
      linSmash hy₀ (E p.1) (F (linSmash hx₀ (E p.1).symm p.2)) := by
    funext p
    simp only [A, B]
  rwa [hD] at hC

/-- **Homotopy invariance of the stabilization maps**: if `φ₀` and `φ₁ : U ⊕ V ≅ W` are connected
by a path of equivariant isomorphisms, then they have the same stabilization map. -/
theorem stabClasses_eq_of_path (φ₀ φ₁ : (U × V) ≃ₗ[ℝ] W)
    (h₀ : ∀ (g : G) p, φ₀ (g • p) = g • φ₀ p) (h₁ : ∀ (g : G) p, φ₁ (g • p) = g • φ₁ p)
    (E : I → W ≃ₗ[ℝ] W) (hE : Continuous fun p : I × W ↦ E p.1 p.2)
    (hEG : ∀ t (g : G) w, E t (g • w) = g • E t w) (hE0 : ∀ w, E 0 w = w)
    (hE1 : ∀ p, E 1 (φ₀ p) = φ₁ p) (c) :
    stabClasses hx₀ hy₀ φ₀ h₀ c = stabClasses hx₀ hy₀ φ₁ h₁ c := by
  induction c using Quotient.inductionOn with
  | h f =>
    have hEG' : ∀ t (g : G) w, (E t).symm (g • w) = g • (E t).symm w := fun t g w ↦ by
      rw [LinearEquiv.symm_apply_eq, hEG, LinearEquiv.apply_symm_apply]
    let K : I × RepSuspension G W hx₀ → RepSuspension G W hy₀ := fun p ↦
      linSmash hy₀ (E p.1) ((stabMap φ₀ h₀ f).1 (linSmash hx₀ (E p.1).symm p.2))
    have hK : Continuous K := continuous_conj_linSmash E hE (stabMap φ₀ h₀ f).1.continuous
    have hKG : ∀ t (g : G) z, K (t, g • z) = g • K (t, z) := fun t g z ↦ by
      change linSmash hy₀ (E t) ((stabMap φ₀ h₀ f).1 (linSmash hx₀ (E t).symm (g • z))) = _
      rw [linSmash_smul _ (hEG' t), (stabMap φ₀ h₀ f).1.map_smul, linSmash_smul _ (hEG t)]
    have hK0 : ∀ z, K (0, z) = (stabMap φ₀ h₀ f).1 z := fun z ↦ by
      change linSmash hy₀ (E 0) ((stabMap φ₀ h₀ f).1 (linSmash hx₀ (E 0).symm z)) = _
      rw [linSmash_eq_self (E 0) hE0, linSmash_eq_self (E 0).symm
        fun w ↦ (LinearEquiv.symm_apply_eq _).2 (hE0 w).symm]
    have hKb : ∀ t, K (t, Smash.base) = Smash.base := fun t ↦ by
      change linSmash hy₀ (E t) ((stabMap φ₀ h₀ f).1 (linSmash hx₀ (E t).symm Smash.base)) = _
      rw [linSmash_base, (stabMap φ₀ h₀ f).2, linSmash_base]
    let f' : PointedEquivariantMap G (RepSuspension G W hx₀) (RepSuspension G W hy₀)
        Smash.base Smash.base :=
      ⟨⟨⟨fun z ↦ K (1, z), hK.comp (Continuous.prodMk_right 1)⟩, hKG 1⟩, hKb 1⟩
    have hf' : f' = stabMap φ₁ h₁ f := by
      refine eq_stabMap_of_translate hx₀ hy₀ φ₁ h₁ f fun u z ↦ ?_
      change linSmash hy₀ (E 1) ((stabMap φ₀ h₀ f).1
        (linSmash hx₀ (E 1).symm (translate hx₀ φ₁ u z))) = _
      rw [linSmash_translate φ₁ φ₀ (E 1).symm
        (fun v ↦ (LinearEquiv.symm_apply_eq _).2 (hE1 _).symm), stabMap_translate,
        linSmash_translate φ₀ φ₁ (E 1) fun v ↦ hE1 _]
    refine Quotient.sound ⟨{
      toFun := K
      continuous_toFun := hK
      map_zero_left := hK0
      map_one_left := fun z ↦ congrArg (fun F : PointedEquivariantMap G _ _ _ _ ↦ F.1 z) hf'
      prop' := hKG }, hKb⟩

end Path

/-! ### Complex representations -/

section Complex

variable {G : Type*} [Group G] {U U' V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [FiniteDimensional ℂ U] [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [DistribMulAction G U] [DistribMulAction G U'] [DistribMulAction G V]
  [DistribMulAction G W] [SMulCommClass G ℂ W] {X Y : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **Independence of the isomorphism** (T. tom Dieck, *Transformation Groups*, p. 140): for complex
representations `U`, `V`, `W` two isomorphisms `φ₀, φ₁ : U ⊕ V ≅ W` have the same stabilization map
`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G`. -/
theorem stabClasses_eq_of_complex (φ₀ φ₁ : (U × V) ≃ₗ[ℂ] W)
    (h₀ : ∀ (g : G) p, φ₀ (g • p) = g • φ₀ p) (h₁ : ∀ (g : G) p, φ₁ (g • p) = g • φ₁ p) (c) :
    stabClasses hx₀ hy₀ (φ₀.restrictScalars ℝ) h₀ c =
      stabClasses hx₀ hy₀ (φ₁.restrictScalars ℝ) h₁ c := by
  have : FiniteDimensional ℂ W := φ₀.finiteDimensional
  let ρ : Representation ℂ G W := Representation.ofDistribMulAction ℂ G W
  let e : W ≃ₗ[ℂ] W := φ₀.symm.trans φ₁
  have he : ∀ (g : G) w, e (g • w) = g • e w := fun g w ↦ by
    change φ₁ (φ₀.symm (g • w)) = g • φ₁ (φ₀.symm w)
    rw [← h₁]
    refine congrArg φ₁ ((LinearEquiv.symm_apply_eq _).2 ?_)
    rw [h₀, LinearEquiv.apply_symm_apply]
  obtain ⟨H, H0, H1, H2⟩ := exists_equivariant_linearEquiv_homotopy ρ ρ (.refl ℂ W) e
    (fun _ _ ↦ rfl) he
  choose E hE hEG using H2
  refine stabClasses_eq_of_path _ _ h₀ h₁ (fun t ↦ (E t).restrictScalars ℝ)
    (H.continuous.congr fun p ↦ hE p.1 p.2) hEG (fun w ↦ (hE 0 w).symm.trans (H0 w))
    (fun p ↦ (hE 1 _).symm.trans ((H1 _).trans ?_)) c
  exact congrArg φ₁ (φ₀.symm_apply_apply p)

end Complex

end TopComb
