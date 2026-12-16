module

public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.SliceRestrict
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.Pullback
public import TopComb.TransformationGroups.IntervalProduct
public import TopComb.TransformationGroups.ParacompactOrbit

/-!
# The covering homotopy theorem

Theorem II.7.1 and the covering homotopy theorem of Palais (Theorems II.7.3 and II.7.4) of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), for compact
Lie groups in the form `TopologicalGroup.IsFiniteDimRealLieGroup`.

A homeomorphism `e : W/G ≅ Y × I` gives the coordinates `productBase e : W → Y` and
`productLevel e : W → ℝ` of the orbit map. Product structures over parts of `Y × I` are encoded
by `IsLevelMove` (`TopComb.TransformationGroups.IntervalProduct`).

* `orbitTypeOf_eq_of_isSlice`: for the isotropy group `G_x` acting on a part of a slice at `x`,
  orbit types (for `G`) constant along the lines `{u} × I` are constant for `G_x` too;
* `HasLevelMoves`: the conclusion of Theorem II.7.1 for a group, the statement of the induction;
* `exists_isLevelMove_of_hasLevelMoves`: Part A of the proof of Theorem II.7.1, a product
  structure near every point of `W`, from the statement for `G_x`;
* `exists_isLevelMove_of_compl_fixed`: Part D, the extension over the image of the fixed points;
* `hasLevelMoves`: Theorem II.7.1 as a product structure of `W` over `Y × I`, by induction over
  closed subgroups (`compactLieGroup_induction`);
* `exists_homeomorph_levelZero_prod`, `levelZeroOrbitHomeomorph`: Theorem II.7.1 as printed,
  `W ≅ X × I` over `Y × I` with `X = π⁻¹(Y × {0})` and `X/G ≅ Y`;
* `exists_covering_homotopy`, `exists_homeomorph_of_covering_homotopy`: Theorem II.7.3, existence
  and uniqueness of covering homotopies;
* `exists_equivariantHomeomorph_pullback_of_homotopy`: Theorem II.7.4, pull-backs along homotopic
  maps.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function

namespace TopComb

/-! ### Coordinates on `W` from `W/G ≅ Y × I` -/

section Coordinates

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]

/-- The base coordinate `x ↦ y` of the orbit map `X → X/G ≅ Y × I`. -/
def productBase (e : orbitRel.Quotient G X ≃ₜ Y × unitInterval) (x : X) : Y :=
  (e (Quotient.mk _ x)).1

/-- The level coordinate `x ↦ t` of the orbit map `X → X/G ≅ Y × I`, as a real number. -/
def productLevel (e : orbitRel.Quotient G X ≃ₜ Y × unitInterval) (x : X) : ℝ :=
  ((e (Quotient.mk _ x)).2 : ℝ)

variable (e : orbitRel.Quotient G X ≃ₜ Y × unitInterval)

theorem productBase_smul (g : G) (x : X) : productBase e (g • x) = productBase e x := by
  rw [productBase, productBase, quotient_mk_orbitRel_smul]

theorem productLevel_smul (g : G) (x : X) : productLevel e (g • x) = productLevel e x := by
  rw [productLevel, productLevel, quotient_mk_orbitRel_smul]

theorem continuous_productBase : Continuous (productBase e) :=
  continuous_fst.comp (e.continuous.comp continuous_quotient_mk')

theorem continuous_productLevel : Continuous (productLevel e) :=
  continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp continuous_quotient_mk'))

theorem productLevel_mem (x : X) : productLevel e x ∈ Icc (0 : ℝ) 1 :=
  (e (Quotient.mk _ x)).2.2

theorem mk_productBase_productLevel (x : X) :
    e (Quotient.mk _ x) = (productBase e x, ⟨productLevel e x, productLevel_mem e x⟩) :=
  rfl

/-- A point of `X` over `(y, t)`. -/
def pointOver (y : Y) (t : unitInterval) : X :=
  (e.symm (y, t)).out

theorem mk_pointOver (y : Y) (t : unitInterval) :
    Quotient.mk (orbitRel G X) (pointOver e y t) = e.symm (y, t) :=
  Quotient.out_eq _

theorem productBase_pointOver (y : Y) (t : unitInterval) : productBase e (pointOver e y t) = y := by
  rw [productBase, mk_pointOver, e.apply_symm_apply]

theorem productLevel_pointOver (y : Y) (t : unitInterval) :
    productLevel e (pointOver e y t) = t := by
  rw [productLevel, mk_pointOver, e.apply_symm_apply]

/-- Points with the same coordinates lie in the same orbit. -/
theorem mk_eq_of_productBase_eq {x x' : X} (hb : productBase e x = productBase e x')
    (hl : productLevel e x = productLevel e x') :
    Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) x' :=
  e.injective (Prod.ext hb (Subtype.ext hl))

end Coordinates

/-! ### Orbit types on a part of a slice -/

section SliceOrbitType

variable {K X : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] [T2Space X]

omit [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul K X] [T2Space X] in
/-- On an `G_x`-invariant part `X'` of a slice at `x`, the isotropy groups of `G_x` are those of
`G`. -/
theorem map_subtype_stabilizer_of_isSlice {x : X} {T X' : SubMulAction (stabilizer K x) X}
    (hT : IsSlice K x (T : Set X)) (hX'T : (X' : Set X) ⊆ T) (s : X') :
    (stabilizer (stabilizer K x) s).map (stabilizer K x).subtype = stabilizer K (s : X) := by
  ext g
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact congrArg Subtype.val (mem_stabilizer_iff.1 hl)
  · intro hg
    have hgx : g ∈ stabilizer K x :=
      hT.mem_stabilizer (hX'T s.2) (by rw [mem_stabilizer_iff.1 hg]; exact hX'T s.2)
    exact ⟨⟨g, hgx⟩, Subtype.ext (mem_stabilizer_iff.1 hg), rfl⟩

/-- **Orbit types on a part of a slice.** Let `S` be a slice at `x` for a compact Lie group `G`,
and `X' ⊆ S` a `G_x`-invariant set with `X'/G_x ≅ Y' × I`. If the `G`-orbit types are constant
along the lines `{u} × I` of `X'`, so are the `G_x`-orbit types. Along such a line the
`G_x`-orbit type is locally constant: near a point `s` the points of a `G_x`-slice at `s` have
isotropy groups inside `G_s` and conjugate to it in `G`, hence equal to it. -/
theorem orbitTypeOf_eq_of_isSlice (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    [CompletelyRegularSpace X] {x : X} {T X' : SubMulAction (stabilizer K x) X}
    (hT : IsSlice K x (T : Set X)) (hX'T : (X' : Set X) ⊆ T) {Y' : Type*} [TopologicalSpace Y']
    (e' : orbitRel.Quotient (stabilizer K x) X' ≃ₜ Y' × unitInterval)
    (hconst : ∀ s s' : X', productBase e' s = productBase e' s' →
      orbitTypeOf K (s : X) = orbitTypeOf K (s' : X)) (s s' : X')
    (hss' : productBase e' s = productBase e' s') :
    orbitTypeOf (stabilizer K x) s = orbitTypeOf (stabilizer K x) s' := by
  have hL := isFiniteDimRealLieGroup_stabilizer hK x
  have : CompactSpace (stabilizer K x) := compactSpace_stabilizer x
  set u := productBase e' s
  let f : unitInterval → OrbitType (stabilizer K x) := fun t =>
    orbitStructure (stabilizer K x) (e'.symm (u, t))
  have hf : ∀ s₀ : X', productBase e' s₀ = u →
      orbitTypeOf (stabilizer K x) s₀ = f ⟨productLevel e' s₀, productLevel_mem e' s₀⟩ :=
    fun s₀ hs₀ => by
    simp only [f, ← hs₀, ← mk_productBase_productLevel, e'.symm_apply_apply, orbitStructure_mk]
  have hloc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun t => ?_
    set s₁ : X' := pointOver e' u t
    obtain ⟨Sg, hSg⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hL s₁
    have hO : IsOpen (e' '' (Quotient.mk _ '' Sg)) :=
      e'.isOpenMap _ hSg.isOpen_image_quotient_mk
    have hut : (u, t) ∈ e' '' (Quotient.mk _ '' Sg) :=
      ⟨_, ⟨s₁, hSg.mem, rfl⟩, by rw [mk_pointOver, e'.apply_symm_apply]⟩
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hut)] with t' ht'
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hσt⟩ := ht'
    replace hσt : e' (Quotient.mk _ σ) = (u, t') := hσt
    have hσu : productBase e' σ = u := by rw [productBase, hσt]
    have h₁ : f t' = orbitTypeOf (stabilizer K x) σ := by
      simp only [f]
      rw [← hσt, e'.symm_apply_apply, orbitStructure_mk]
    have h₂ : f t = orbitTypeOf (stabilizer K x) s₁ := by
      simp only [f, s₁, ← mk_pointOver e' u t, orbitStructure_mk]
    rw [h₁, h₂]
    have hle : stabilizer (stabilizer K x) σ ≤ stabilizer (stabilizer K x) s₁ := fun l hl =>
      hSg.mem_stabilizer hσ (by rw [mem_stabilizer_iff.1 hl]; exact hσ)
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
      (hconst s₁ σ (by rw [hσu, productBase_pointOver]))
    have hK' : stabilizer K (s₁ : X) = stabilizer K (σ : X) := by
      refine eq_of_le_of_map_conj_eq
        (isClosed_stabilizer_of_continuousSMul (G := K) (σ : X)) ?_ ha
      rw [← map_subtype_stabilizer_of_isSlice hT hX'T σ,
        ← map_subtype_stabilizer_of_isSlice hT hX'T s₁]
      exact Subgroup.map_mono hle
    have hL' : stabilizer (stabilizer K x) σ = stabilizer (stabilizer K x) s₁ := by
      refine Subgroup.map_injective (stabilizer K x).subtype_injective ?_
      rw [map_subtype_stabilizer_of_isSlice hT hX'T σ,
        map_subtype_stabilizer_of_isSlice hT hX'T s₁, hK']
    rw [orbitTypeOf, orbitTypeOf, hL']
  rw [hf s rfl, hf s' hss'.symm]
  exact hloc.apply_eq_of_preconnectedSpace _ _

end SliceOrbitType

/-! ### The level sets -/

/-- The level set `τ⁻¹(a)` of an invariant function `τ`, as an invariant set. -/
def levelSubMulAction (H : Type*) [Group H] {Z : Type*} [MulAction H Z] (τ : Z → ℝ)
    (hτ : ∀ (h : H) z, τ (h • z) = τ z) (a : ℝ) : SubMulAction H Z where
  carrier := {z | τ z = a}
  smul_mem' h z hz := by
    change τ (h • z) = a
    rw [hτ]
    exact hz

/-- The part `{(y, s) | y ∈ U, s ∈ [a, b]}` of `Y × I`, as a part of a space `Q ≅ Y × I`, is
homeomorphic to `U × I`. -/
def intervalPieceHomeomorph {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (e : Q ≃ₜ Y × unitInterval) (U : Set Y) {a b : ℝ} (hab : a < b) (h01 : Icc a b ⊆ Icc 0 1) :
    {z : Q | (e z).1 ∈ U ∧ ((e z).2 : ℝ) ∈ Icc a b} ≃ₜ U × unitInterval where
  toFun z := (⟨(e z).1, z.2.1⟩, iccHomeoI a b hab ⟨(e z).2, z.2.2⟩)
  invFun p := ⟨e.symm (p.1, ⟨(iccHomeoI a b hab).symm p.2, h01 ((iccHomeoI a b hab).symm p.2).2⟩),
    by
      rw [mem_ofPred_eq, e.apply_symm_apply]
      exact ⟨p.1.2, ((iccHomeoI a b hab).symm p.2).2⟩⟩
  left_inv z := by
    apply Subtype.ext
    simp only [Homeomorph.symm_apply_apply, Subtype.coe_eta, Prod.mk.eta]
  right_inv p := by
    simp only [Homeomorph.apply_symm_apply, Subtype.coe_eta, Prod.mk.eta]
  continuous_toFun := by
    have hc : Continuous fun z : {z : Q | (e z).1 ∈ U ∧ ((e z).2 : ℝ) ∈ Icc a b} => e z :=
      e.continuous.comp continuous_subtype_val
    exact ((continuous_fst.comp hc).subtype_mk _).prodMk
      ((iccHomeoI a b hab).continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp hc)).subtype_mk _))
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp ((iccHomeoI a b hab).symm.continuous.comp
        continuous_snd)).subtype_mk _)

theorem intervalPieceHomeomorph_apply {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (e : Q ≃ₜ Y × unitInterval) (U : Set Y) {a b : ℝ} (hab : a < b) (h01 : Icc a b ⊆ Icc 0 1)
    (z : {z : Q | (e z).1 ∈ U ∧ ((e z).2 : ℝ) ∈ Icc a b}) :
    intervalPieceHomeomorph e U hab h01 z =
      (⟨(e z).1, z.2.1⟩, iccHomeoI a b hab ⟨(e z).2, z.2.2⟩) :=
  rfl

/-! ### Part A: product structures near points that are not fixed -/

universe u v w

/-- **The conclusion of Theorem II.7.1 for a group `K`**: for every `K`-space `W` and every
homeomorphism `e : W/K ≅ Y × I` with `Y` Hausdorff and hereditarily paracompact, such that the
orbit types are constant along the lines `{y} × I`, there is a `K`-equivariant product structure
of `W` over `Y × I`. -/
def HasLevelMoves (K : Type u) [Group K] [TopologicalSpace K] : Prop :=
  ∀ (W : Type v) [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] [T2Space W]
    (Y : Type w) [TopologicalSpace Y] [T2Space Y], HereditarilyParacompact Y →
    ∀ e : orbitRel.Quotient K W ≃ₜ Y × unitInterval,
    (∀ x x' : W, productBase e x = productBase e x' → orbitTypeOf K x = orbitTypeOf K x') →
    ∃ m : ℝ → W → W, IsLevelMove (productBase e) (productLevel e) univ (Icc 0 1) m ∧
      LevelMoveCommutes K (productBase e) (productLevel e) univ (Icc 0 1) m

section PartA

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {W : Type v} [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] [T2Space W]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y]

/-- **Part A of the proof of Theorem II.7.1.** If the conclusion of Theorem II.7.1 holds for the
isotropy group `K_x`, then over a neighbourhood `U × [t - ε, t + ε]` of the image `(y, t)` of `x`
in `W/K ≅ Y × I` there is a `K`-equivariant product structure: on a slice `S` at `x` over
`U × [a, b]` there is one for `K_x`, and `K ×_{K_x} S ≅ (K ×_{K_x} S₀) × [a, b]`. -/
theorem exists_isLevelMove_of_hasLevelMoves (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    [CompletelyRegularSpace W] (hY : HereditarilyParacompact Y)
    (e : orbitRel.Quotient K W ≃ₜ Y × unitInterval)
    (hconst : ∀ x x' : W, productBase e x = productBase e x' →
      orbitTypeOf K x = orbitTypeOf K x') (x : W)
    (IH : HasLevelMoves.{u, v, w} (stabilizer K x)) :
    ∃ U ∈ 𝓝 (productBase e x), ∃ ε > 0, ∃ m : ℝ → W → W,
      IsLevelMove (productBase e) (productLevel e) U
        (Icc (productLevel e x - ε) (productLevel e x + ε) ∩ Icc 0 1) m ∧
      LevelMoveCommutes K (productBase e) (productLevel e) U
        (Icc (productLevel e x - ε) (productLevel e x + ε) ∩ Icc 0 1) m := by
  set q := productBase e
  set τ := productLevel e
  have hqG : ∀ (g : K) w, q (g • w) = q w := productBase_smul e
  have hτG : ∀ (g : K) w, τ (g • w) = τ w := productLevel_smul e
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hK x
  set T := subMulActionOfSMulSubset (stabilizer K x) S hS.2.1.subset
  have hT : IsSlice K x (T : Set W) := hS
  -- a product neighbourhood `U × V` of `(y, t)` inside the orbits meeting `S`
  have hΩ : IsOpen (e '' (Quotient.mk _ '' S)) := e.isOpenMap _ hS.isOpen_image_quotient_mk
  have hxΩ : (q x, (⟨τ x, productLevel_mem e x⟩ : unitInterval)) ∈ e '' (Quotient.mk _ '' S) :=
    ⟨_, ⟨x, hS.mem, rfl⟩, rfl⟩
  obtain ⟨U, V, hU, hV, hxU, htV, hUV⟩ := isOpen_prod_iff.1 hΩ _ _ hxΩ
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV _ htV
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := half_pos hδ
  set a := max (τ x - ε) 0 with ha
  set b := min (τ x + ε) 1 with hb
  have hIcc : Icc (τ x - ε) (τ x + ε) ∩ Icc 0 1 = Icc a b := Icc_inter_Icc
  have hx01 := productLevel_mem e x
  have hab : a < b := max_lt (lt_min (by linarith) (by linarith [hx01.2]))
    (lt_min (by linarith [hx01.1]) one_pos)
  have h01 : Icc a b ⊆ Icc 0 1 := hIcc ▸ inter_subset_right
  have hεI : Icc a b ⊆ Icc (τ x - ε) (τ x + ε) := hIcc ▸ inter_subset_left
  set A : Set (orbitRel.Quotient K W) := {z | (e z).1 ∈ U ∧ ((e z).2 : ℝ) ∈ Icc a b}
  have hAS : A ⊆ Quotient.mk _ '' (T : Set W) := fun z hz => by
    have hzV : (e z).2 ∈ V := by
      refine hδV ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := hεI hz.2
      constructor <;> linarith [this.1, this.2]
    obtain ⟨z', hz', hzz'⟩ := hUV ⟨hz.1, hzV⟩
    rwa [← e.injective hzz']
  -- the `K_x`-space over `U × [a, b]` in the slice
  set X' := sliceOver T A
  set e' : orbitRel.Quotient (stabilizer K x) X' ≃ₜ U × unitInterval :=
    (hT.sliceOverOrbitHomeomorph T hAS).trans (intervalPieceHomeomorph e U hab h01)
  have he' : ∀ s : X', e' (Quotient.mk _ s) =
      (⟨q s, s.2.2.1⟩, iccHomeoI a b hab ⟨τ s, s.2.2.2⟩) := fun s => rfl
  have hq' : ∀ s : X', ((productBase e' s : U) : Y) = q (s : W) := fun s => rfl
  have hL := orbitTypeOf_eq_of_isSlice hK hT (X' := X') (fun s hs => hs.1) e'
    (fun s s' h => hconst _ _ (by rw [← hq', ← hq', h]))
  obtain ⟨m', hm', hm'G⟩ := IH X' U (hY.subtype hU) e' hL
  -- the level `0` part and the product structure `X' ≅ X'₀ × [a, b]`
  set τ' := productLevel e'
  set T₀ := levelSubMulAction (stabilizer K x) τ' (productLevel_smul e') 0
  set ψ₀ : X' ≃ₜ T₀ × Icc (0 : ℝ) 1 :=
    hm'.homeomorph zero_le_one (continuous_productLevel e') (productLevel_mem e')
  set ψ : X' ≃ₜ T₀ × Icc a b :=
    ψ₀.trans ((Homeomorph.refl T₀).prodCongr (iccHomeoI a b hab).symm)
  have hψ2 : ∀ s : X', (((ψ s).2 : Icc a b) : ℝ) = τ s := fun s => by
    change (((iccHomeoI a b hab).symm (iccHomeoI a b hab ⟨τ s, s.2.2.2⟩) : Icc a b) : ℝ) = τ s
    rw [Homeomorph.symm_apply_apply]
  have hψ : ∀ (h : stabilizer K x) (s : X'), ψ (h • s) = (h • (ψ s).1, (ψ s).2) := by
    intro h s
    have hs := productLevel_mem e' s
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact hm'G h 0 ⟨le_rfl, zero_le_one⟩ s trivial hs
    · rw [hψ2, hψ2]
      exact hτG h (s : W)
  have hψsymm : ∀ (s₀ : T₀) (t : Icc a b),
      (ψ.symm (s₀, t) : X') = m' (iccHomeoI a b hab t) s₀ := fun _ _ => rfl
  set Φ := hT.twistedSliceOverHomeomorph T hAS
  set Ψ := Φ.symm.trans (TwistedProduct.prodHomeomorph ψ hψ)
  have hΦmk : ∀ (g : K) (s : X'), (Φ (TwistedProduct.mk g s) : W) = g • (s : W) := fun g s => by
    rw [IsSlice.coe_twistedSliceOverHomeomorph, TwistedProduct.twistedSMul_mk]
  have hΨsymm : ∀ (g : K) (s₀ : T₀) (t : Icc a b),
      (Ψ.symm (TwistedProduct.mk g s₀, t) : W) = g • (ψ.symm (s₀, t) : W) := fun g s₀ t => by
    have : (TwistedProduct.prodHomeomorph ψ hψ).symm (TwistedProduct.mk g s₀, t) =
        TwistedProduct.mk g (ψ.symm (s₀, t)) := by
      rw [Homeomorph.symm_apply_eq, TwistedProduct.prodHomeomorph_mk, ψ.apply_symm_apply]
    simp only [Ψ, Homeomorph.symm_trans_apply, Homeomorph.symm_symm, this]
    exact hΦmk g _
  have hD : ∀ w : W, w ∈ (Quotient.mk (orbitRel K W) ⁻¹' A : Set W) ↔ q w ∈ U ∧ τ w ∈ Icc a b :=
    fun w => Iff.rfl
  have hτΨ : ∀ w, (((Ψ w).2 : Icc a b) : ℝ) = τ w := by
    intro w
    obtain ⟨z, rfl⟩ := Φ.surjective w
    induction z using TwistedProduct.ind with
    | hp g s =>
    simp only [Ψ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      TwistedProduct.prodHomeomorph_mk]
    rw [hψ2, hΦmk, hτG]
  have hqΨ : ∀ z t t', q (Ψ.symm (z, t) : W) = q (Ψ.symm (z, t') : W) := by
    intro z t t'
    induction z using TwistedProduct.ind with
    | hp g s₀ =>
    have hbase : ∀ t : Icc a b, q (Ψ.symm (TwistedProduct.mk g s₀, t) : W) = q s₀ := by
      intro t
      have hs₀ := productLevel_mem e' (s₀ : X')
      rw [hΨsymm, hqG, hψsymm, ← hq', ← hq',
        hm'.base_eq _ (iccHomeoI a b hab t).2 _ trivial hs₀]
    rw [hbase, hbase]
  have hDG : ∀ (g : K) w, w ∈ (Quotient.mk (orbitRel K W) ⁻¹' A : Set W) →
      g • w ∈ (Quotient.mk (orbitRel K W) ⁻¹' A : Set W) := fun g w hw => by
    rw [mem_preimage, quotient_mk_orbitRel_smul]
    exact hw
  have hΨG : ∀ (g : K) (w : (Quotient.mk (orbitRel K W) ⁻¹' A : Set W)),
      Ψ ⟨g • (w : W), hDG g w w.2⟩ = (g • (Ψ w).1, (Ψ w).2) := by
    intro g w
    have h1 : Φ.symm ⟨g • (w : W), hDG g w w.2⟩ = g • Φ.symm w := by
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      rw [IsSlice.twistedSliceOverHomeomorph_smul, Homeomorph.apply_symm_apply]
    simp only [Ψ, Homeomorph.trans_apply, h1, TwistedProduct.prodHomeomorph_smul]
  refine ⟨U, hU.mem_nhds hxU, ε, hε, levelMoveOfHomeomorph hab.le Ψ, ?_⟩
  rw [hIcc]
  exact ⟨isLevelMove_of_homeomorph hab.le hD Ψ hτΨ hqΨ,
    levelMoveCommutes_of_homeomorph hab.le hD Ψ hDG hΨG⟩

end PartA

/-! ### Fixed points -/

section Fixed

variable {K W : Type*} [Group K] [MulAction K W]

/-- Orbit types equal to that of a fixed point are those of fixed points. -/
theorem mem_fixedPoints_of_orbitTypeOf_eq {x x' : W} (h : orbitTypeOf K x = orbitTypeOf K x')
    (hx : x ∈ fixedPoints K W) : x' ∈ fixedPoints K W := by
  rw [orbitTypeOf, orbitTypeOf, orbitType_mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have h1 : stabilizer K x = ⊤ := (Subgroup.eq_top_iff' _).2 fun g => mem_stabilizer_iff.2 (hx g)
  rw [h1, Subgroup.map_top_of_surjective _ (MulAut.conj a).surjective] at ha
  intro g
  exact mem_stabilizer_iff.1 (ha ▸ Subgroup.mem_top g)

variable [TopologicalSpace K] [CompactSpace K] [TopologicalSpace W] [ContinuousSMul K W]

/-- **Continuity at fixed values.** A function `φ : Z → W` to a `K`-space, `K` compact, whose
composite with the orbit map is continuous at `z` (within `s`), is continuous at `z` when `φ z` is
a fixed point: the invariant open sets form a basis of neighbourhoods of a fixed point (as in the
proof of Lemma II.7.2 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem continuousWithinAt_of_mem_fixedPoints {Z : Type*} [TopologicalSpace Z] {φ : Z → W}
    {ψ : Z → orbitRel.Quotient K W} {s : Set Z} {z : Z} (hψ : ContinuousWithinAt ψ s z)
    (hcomm : ∀ z' ∈ s, Quotient.mk (orbitRel K W) (φ z') = ψ z') (hz : z ∈ s)
    (hfix : φ z ∈ fixedPoints K W) : ContinuousWithinAt φ s z := by
  intro V hV
  obtain ⟨V', hV'V, hV'o, hzV'⟩ := mem_nhds_iff.1 hV
  let O : Set W := {y | ∀ g : K, g • y ∈ V'}
  have hOo : IsOpen O := TauCeti.isOpen_setOf_forall_smul_mem hV'o
  have hNo : IsOpen (Quotient.mk (orbitRel K W) '' O) :=
    isOpenQuotientMap_quotientMk.isOpenMap _ hOo
  have hzN : ψ z ∈ Quotient.mk (orbitRel K W) '' O :=
    ⟨φ z, fun g => by rw [hfix g]; exact hzV', hcomm z hz⟩
  refine Filter.mem_map.2 ?_
  filter_upwards [hψ (hNo.mem_nhds hzN), self_mem_nhdsWithin] with z' hz' hz's
  obtain ⟨y, hy, hyz⟩ := hz'
  rw [← hcomm z' hz's] at hyz
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hyz.symm))
  rw [mem_preimage, ← hg]
  exact hV'V (hy g)

end Fixed

/-! ### Theorem II.7.1 -/

section Main

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {W : Type v} [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] [T2Space W]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- A `K`-space with orbit space `Y × I`, `Y` paracompact, is completely regular. -/
theorem completelyRegularSpace_of_orbitRel_quotient_prod (hY : ParacompactSpace Y)
    (e : orbitRel.Quotient K W ≃ₜ Y × unitInterval) : CompletelyRegularSpace W := by
  have : ParacompactSpace (Y × unitInterval) :=
    paracompactSpace_of_isProperMap (isProperMap_fst_of_compactSpace (X := Y) (Y := unitInterval))
  have : ParacompactSpace (orbitRel.Quotient K W) := e.isClosedEmbedding.paracompactSpace
  exact completelyRegularSpace_of_orbitRel_quotient (G := K)

omit [IsTopologicalGroup K] [T2Space W] [T2Space Y] in
/-- **Part D of the proof of Theorem II.7.1.** If over the complement of the image `F ⊆ Y` of
the fixed points there is a `K`-equivariant product structure, then there is one over all of
`Y × I`: over `F × I` the orbits are points. -/
theorem exists_isLevelMove_of_compl_fixed (e : orbitRel.Quotient K W ≃ₜ Y × unitInterval)
    {O : Set Y} (hO : IsOpen O)
    (hOfix : ∀ x : W, productBase e x ∈ O ↔ x ∉ fixedPoints K W) {M : ℝ → W → W}
    (hM : IsLevelMove (productBase e) (productLevel e) O (Icc 0 1) M)
    (hMG : LevelMoveCommutes K (productBase e) (productLevel e) O (Icc 0 1) M) :
    ∃ m : ℝ → W → W, IsLevelMove (productBase e) (productLevel e) univ (Icc 0 1) m ∧
      LevelMoveCommutes K (productBase e) (productLevel e) univ (Icc 0 1) m := by
  classical
  set q := productBase e
  set τ := productLevel e
  have hqG : ∀ (g : K) w, q (g • w) = q w := productBase_smul e
  have hfix : ∀ x : W, q x ∉ O → x ∈ fixedPoints K W := fun x hx => by
    by_contra h
    exact hx ((hOfix x).2 h)
  let m : ℝ → W → W := fun t w =>
    if q w ∈ O then M t w else pointOver e (q w) (projIcc 0 1 zero_le_one t)
  have hmO : ∀ t w, q w ∈ O → m t w = M t w := fun t w hw =>
    ite_eq_left_of_eq_true _ _ (eq_true hw)
  have hmF : ∀ t w, q w ∉ O → m t w = pointOver e (q w) (projIcc 0 1 zero_le_one t) :=
    fun t w hw => ite_eq_right_of_eq_false _ _ (eq_false hw)
  have hbase : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, q (m t w) = q w := by
    intro t ht w
    by_cases hw : q w ∈ O
    · rw [hmO t w hw]
      exact hM.base_eq t ht w hw (productLevel_mem e w)
    · rw [hmF t w hw]
      exact productBase_pointOver e _ _
  have hlevel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, τ (m t w) = t := by
    intro t ht w
    by_cases hw : q w ∈ O
    · rw [hmO t w hw]
      exact hM.level_eq t ht w hw (productLevel_mem e w)
    · rw [hmF t w hw]
      change productLevel e _ = t
      rw [productLevel_pointOver, projIcc_of_mem _ ht]
  have hmk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w,
      Quotient.mk (orbitRel K W) (m t w) = e.symm (q w, projIcc 0 1 zero_le_one t) := by
    intro t ht w
    rw [← e.symm_apply_apply (Quotient.mk _ (m t w)), mk_productBase_productLevel]
    congr 2
    · exact hbase t ht w
    · rw [projIcc_of_mem _ ht]
      exact Subtype.ext (hlevel t ht w)
  -- the points over `F × I` are fixed, and the only points of their orbits
  have hfixed : ∀ w w' : W, q w ∉ O → Quotient.mk (orbitRel K W) w =
      Quotient.mk (orbitRel K W) w' → w = w' := by
    intro w w' hw hww'
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hww'.symm))
    rw [← hg]
    exact (hfix w hw g).symm
  refine ⟨m, ⟨?_, fun t ht w _ _ => hbase t ht w, fun t ht w _ _ => hlevel t ht w,
    fun t ht s hs w _ _ => ?_, fun w _ hτ => ?_⟩, fun g t ht w _ _ => ?_⟩
  · intro p hp
    obtain ⟨t, w⟩ := p
    have ht : t ∈ Icc (0 : ℝ) 1 := hp.1
    by_cases hw : q w ∈ O
    · -- over `O × I` the product structure is `M`
      have hN : {p : ℝ × W | q p.2 ∈ O} ∈ 𝓝 (t, w) :=
        (hO.preimage ((continuous_productBase e).comp continuous_snd)).mem_nhds hw
      have hsub : Icc (0 : ℝ) 1 ×ˢ {w | q w ∈ univ ∧ τ w ∈ Icc (0 : ℝ) 1} ∩ {p | q p.2 ∈ O} ⊆
          Icc (0 : ℝ) 1 ×ˢ {w | q w ∈ O ∧ τ w ∈ Icc (0 : ℝ) 1} :=
        fun p hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩
      have h1 := (hM.continuousOn (t, w) ⟨ht, hw, productLevel_mem e w⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ hN) hsub)
      refine h1.congr_of_eventuallyEq ?_ (hmO t w hw)
      filter_upwards [nhdsWithin_le_nhds hN] with p hp
      exact hmO p.1 p.2 hp
    · -- over `F × I` the values are fixed points
      refine continuousWithinAt_of_mem_fixedPoints (K := K)
        (ψ := fun p : ℝ × W => e.symm (q p.2, projIcc 0 1 zero_le_one p.1)) ?_
        (fun p hp => hmk p.1 hp.1 p.2) hp ?_
      · exact (e.symm.continuous.comp (((continuous_productBase e).comp continuous_snd).prodMk
          (continuous_projIcc.comp continuous_fst))).continuousWithinAt
      · refine hfix _ ?_
        rw [hbase t ht w]
        exact hw
  · by_cases hw : q w ∈ O
    · rw [hmO t _ (by rw [hbase s hs w]; exact hw), hmO s w hw, hmO t w hw]
      exact hM.move_move t ht s hs w hw (productLevel_mem e w)
    · rw [hmF t _ (by rw [hbase s hs w]; exact hw), hmF t w hw, hbase s hs w]
  · by_cases hw : q w ∈ O
    · rw [hmO _ w hw]
      exact hM.move_self w hw hτ
    · refine (hfixed w _ hw ?_).symm
      rw [hmk _ hτ, ← e.symm_apply_apply (Quotient.mk _ w), mk_productBase_productLevel,
        projIcc_of_mem _ hτ]
  · by_cases hw : q w ∈ O
    · rw [hmO t _ (by rw [hqG]; exact hw), hmO t w hw]
      exact hMG g t ht w hw (productLevel_mem e w)
    · rw [hmF t _ (by rw [hqG]; exact hw), hmF t w hw, hqG]
      refine (hfix _ ?_ g).symm
      change productBase e _ ∉ O
      rw [productBase_pointOver]
      exact hw

/-- **The induction step of Theorem II.7.1**: the conclusion of Theorem II.7.1 for a compact Lie
group `K`, given it for all proper closed subgroups. Part A (`exists_isLevelMove_of_hasLevelMoves`)
near each point of `(Y - F) × I`, Part B (`exists_isLevelMove_of_forall_mem_Icc`) over `U × I`,
Part C (`exists_isLevelMove_of_forall_nhds`) over `(Y - F) × I`, and Part D
(`exists_isLevelMove_of_compl_fixed`). -/
theorem hasLevelMoves_of_forall_subgroup (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    (IH : ∀ L : Subgroup K, IsClosed (L : Set K) → L ≠ ⊤ → HasLevelMoves.{u, v, w} L) :
    HasLevelMoves.{u, v, w} K := by
  intro W _ _ _ _ Y _ _ hY e hconst
  have : CompletelyRegularSpace W :=
    completelyRegularSpace_of_orbitRel_quotient_prod hY.paracompactSpace e
  set q := productBase e
  set τ := productLevel e
  -- the complement `O = Y - F` of the image of the fixed points
  let O : Set Y := (fun y => (y, (0 : unitInterval))) ⁻¹'
    (e '' (Quotient.mk (orbitRel K W) '' (fixedPoints K W)ᶜ))
  have hOo : IsOpen O := by
    refine IsOpen.preimage (continuous_id.prodMk continuous_const) (e.isOpenMap _ ?_)
    exact isOpenMap_quotient_mk'_mul _
      TauCeti.isClosed_fixedPoints_of_continuousConstSMul.isOpen_compl
  have hfixq : ∀ x x' : W, q x = q x' → x ∈ fixedPoints K W → x' ∈ fixedPoints K W :=
    fun x x' h => mem_fixedPoints_of_orbitTypeOf_eq (hconst x x' h)
  have hOfix : ∀ x : W, q x ∈ O ↔ x ∉ fixedPoints K W := by
    intro x
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, hx'x⟩ hx
      exact hx' (hfixq x x' (congrArg Prod.fst hx'x).symm hx)
    · intro hx
      refine ⟨_, ⟨pointOver e (q x) 0, fun h => hx (hfixq _ x ?_ h), rfl⟩, ?_⟩
      · exact productBase_pointOver e _ _
      · rw [mk_pointOver, e.apply_symm_apply]
  -- Parts A and B near each point of `O`
  have hB : ∀ y ∈ O, ∃ U ∈ 𝓝 y, ∃ m : ℝ → W → W, IsLevelMove q τ U (Icc 0 1) m ∧
      LevelMoveCommutes K q τ U (Icc 0 1) m := by
    intro y hy
    refine exists_isLevelMove_of_forall_mem_Icc (continuous_productLevel e)
      (productLevel_smul e) fun t => ?_
    set x := pointOver e y t
    have hqx : q x = y := productBase_pointOver e y t
    have hτx : τ x = t := productLevel_pointOver e y t
    have hx : stabilizer K x ≠ ⊤ := by
      refine stabilizer_ne_top_iff.2 ?_
      have := (hOfix x).1 (by rw [hqx]; exact hy)
      simpa [mem_fixedPoints] using this
    have := exists_isLevelMove_of_hasLevelMoves hK hY e hconst x
      (IH _ (isClosed_stabilizer_of_continuousSMul x) hx)
    rwa [show productBase e x = y from hqx, show productLevel e x = t from hτx] at this
  -- Part C over `O`, then Part D
  have : ParacompactSpace O := hY O hOo
  obtain ⟨M, hM, hMG⟩ := exists_isLevelMove_of_forall_nhds (continuous_productBase e)
    (continuous_productLevel e) (productBase_smul e) (productLevel_smul e) hOo hB
  exact exists_isLevelMove_of_compl_fixed e hOo hOfix hM hMG

end Main

/-- **Theorem II.7.1, as a product structure.** Let `G` be a compact Lie group, `W` a `G`-space
and `e : W/G ≅ Y × I` with `Y` Hausdorff and hereditarily paracompact, such that the orbit types
are constant along the lines `{y} × I`. Then there is a `G`-equivariant product structure of `W`
over `Y × I`: maps `m t : W → W` moving each point along its line to level `t`. -/
theorem hasLevelMoves {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : HasLevelMoves.{u, v, w} G :=
  compactLieGroup_induction (P := fun K _ _ => HasLevelMoves.{u, v, w} K)
    (fun _ _ _ _ _ _ hK IH => hasLevelMoves_of_forall_subgroup hK IH) G hG

/-! ### Theorem II.7.1 as an equivalence `W ≅ X × I` -/

section Product

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {W : Type v} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  {Y : Type w} [TopologicalSpace Y]

/-- The part `X = π⁻¹(Y × {0})` of `W` over `Y × {0}`, for `e : W/G ≅ Y × I`, as an invariant
set. -/
def levelZero (e : orbitRel.Quotient G W ≃ₜ Y × unitInterval) : SubMulAction G W :=
  levelSubMulAction G (productLevel e) (productLevel_smul e) 0

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
theorem mem_levelZero {e : orbitRel.Quotient G W ≃ₜ Y × unitInterval} {x : W} :
    x ∈ levelZero e ↔ ((e (Quotient.mk _ x)).2 : ℝ) = 0 :=
  Iff.rfl

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- The base `Y` of a homeomorphism `W/G ≅ Y × I` is Hausdorff when `W/G` is. -/
theorem t2Space_of_orbitRel_quotient_prod [T2Space (orbitRel.Quotient G W)]
    (e : orbitRel.Quotient G W ≃ₜ Y × unitInterval) : T2Space Y :=
  have : T2Space (Y × unitInterval) := e.symm.isEmbedding.t2Space
  (isEmbedding_prodMkLeft (0 : unitInterval)).t2Space

/-- **Theorem II.7.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 93). Let `G`
be a compact Lie group, `W` a `G`-space and `e : W/G ≅ Y × I` with `Y` hereditarily paracompact,
such that the orbit types are constant along the lines `{y} × I`. Let `X = π⁻¹(Y × {0})`. Then
there is a homeomorphism `φ : W ≅ X × I`, equivariant for `G` acting on the first factor, over
`Y × I` (`e(π(w)) = (y, t)` where `φ(w) = (x, t)` and `x` lies over `(y, 0)`), with `φ(x) = (x, 0)`
for `x ∈ X`. -/
theorem exists_homeomorph_levelZero_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hY : HereditarilyParacompact Y) (e : orbitRel.Quotient G W ≃ₜ Y × unitInterval)
    (hconst : ∀ x x' : W, productBase e x = productBase e x' →
      orbitTypeOf G x = orbitTypeOf G x') :
    ∃ φ : W ≃ₜ levelZero e × unitInterval, (∀ (g : G) w, φ (g • w) = (g • (φ w).1, (φ w).2)) ∧
      (∀ w, e (Quotient.mk _ w) = (productBase e ((φ w).1 : W), (φ w).2)) ∧
      ∀ x : levelZero e, φ x = (x, 0) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G W) := t2Space_orbitRel_quotient
  have : T2Space Y := t2Space_of_orbitRel_quotient_prod e
  obtain ⟨m, hm, hmG⟩ := hasLevelMoves.{u, v, w} hG W Y hY e hconst
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let φ : W ≃ₜ levelZero e × unitInterval :=
    hm.homeomorph zero_le_one (continuous_productLevel e) (productLevel_mem e)
  have hφ : ∀ w, φ w = (⟨m 0 w, hm.level_eq 0 h0 w trivial (productLevel_mem e w)⟩,
      ⟨productLevel e w, productLevel_mem e w⟩) := fun _ => rfl
  refine ⟨φ, fun g w => ?_, fun w => ?_, fun x => ?_⟩
  · rw [hφ, hφ]
    exact Prod.ext (Subtype.ext (hmG g 0 h0 w trivial (productLevel_mem e w)))
      (Subtype.ext (productLevel_smul e g w))
  · rw [hφ, mk_productBase_productLevel]
    simp only
    rw [hm.base_eq 0 h0 w trivial (productLevel_mem e w)]
  · have hx : productLevel e (x : W) = 0 := x.2
    rw [hφ]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hx)
    exact hm.move_eq_self trivial (productLevel_mem e x) hx

/-- **The orbit space of `X` in Theorem II.7.1.** For an equivariant retraction `r : W → X` onto
an invariant set `X` over `Y × {0}`, with `e(π(w)) = (y, t)` for `r(w)` over `(y, 0)`, the base
coordinate induces a homeomorphism `X/G ≅ Y`. -/
def levelZeroOrbitHomeomorph {G : Type*} [Group G] [TopologicalSpace G] {W : Type*}
    [TopologicalSpace W] [MulAction G W] {Y : Type*} [TopologicalSpace Y]
    (e : orbitRel.Quotient G W ≃ₜ Y × unitInterval) (r : W → levelZero e) (hr : Continuous r)
    (hrG : ∀ (g : G) w, r (g • w) = g • r w) (hrx : ∀ x : levelZero e, r x = x)
    (hre : ∀ w, productBase e (r w : W) = productBase e w) :
    orbitRel.Quotient G (levelZero e) ≃ₜ Y where
  toFun := Quotient.lift (fun x : levelZero e => productBase e (x : W)) fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact productBase_smul e g (b : W)
  invFun y := orbitSpaceMap r hrG (e.symm (y, 0))
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h x =>
    have hx : e.symm (productBase e (x : W), 0) = Quotient.mk _ (x : W) := by
      rw [Homeomorph.symm_apply_eq, mk_productBase_productLevel]
      exact Prod.ext rfl (Subtype.ext x.2.symm)
    change orbitSpaceMap r hrG (e.symm (productBase e (x : W), 0)) = _
    rw [hx]
    exact congrArg (Quotient.mk _) (hrx x)
  right_inv y := by
    obtain ⟨w, hw⟩ := Quotient.mk_surjective (e.symm (y, 0))
    dsimp only
    rw [← hw]
    exact (hre w).trans (by rw [productBase, hw, e.apply_symm_apply])
  continuous_toFun := (continuous_productBase e |>.comp continuous_subtype_val).quotient_lift _
  continuous_invFun := (continuous_orbitSpaceMap hr hrG).comp
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const))

end Product

/-! ### The covering homotopy theorem -/

/-- An injective map `φ : W → Z × J`, equivariant for `G` acting on the first factor, keeps
isotropy groups. -/
theorem stabilizer_eq_stabilizer_fst {G W Z J : Type*} [Group G] [MulAction G W] [MulAction G Z]
    {φ : W → Z × J} (hinj : Injective φ) (hφ : ∀ (g : G) w, φ (g • w) = (g • (φ w).1, (φ w).2))
    (w : W) : stabilizer G w = stabilizer G (φ w).1 := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · intro h
    have := hφ g w
    rw [h] at this
    exact (congrArg Prod.fst this).symm
  · intro h
    apply hinj
    rw [hφ, h]

section CoveringHomotopy

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]

/-- **The pull-back `F'*Y` is `X × I`.** In the situation of Theorem II.7.3 there is a
homeomorphism `Ξ : X × I ≅ F'*Y`, equivariant for `G` acting on `X`, over `X/G × I`, which is
`x ↦ (π(x), 0, f(x))` on `X × {0}`. -/
theorem exists_homeomorph_pullback (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : HereditarilyParacompact (orbitRel.Quotient G X)) (f : EquivariantMap G X Y)
    (F' : C(orbitRel.Quotient G X × unitInterval, orbitRel.Quotient G Y))
    (hF' : ∀ q t, orbitStructure G (F' (q, t)) = orbitStructure G q)
    (hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap f f.map_smul q) :
    ∃ Ξ : X × unitInterval ≃ₜ Pullback F', (∀ (g : G) x t, Ξ (g • x, t) = g • Ξ (x, t)) ∧
      (∀ x t, Pullback.fst F' (Ξ (x, t)) = (Quotient.mk _ x, t)) ∧
      ∀ x, Pullback.snd F' (Ξ (x, 0)) = f x := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  set e := Pullback.orbitHomeomorph F'
  have he : ∀ w, e (Quotient.mk _ w) = Pullback.fst F' w := fun _ => rfl
  have key : ∀ w : Pullback F', orbitTypeOf G w = orbitStructure G (productBase e w) := by
    intro w
    rw [← orbitStructure_mk, Pullback.orbitStructure_eq, Pullback.orbitHomeomorph_mk]
    exact hF' _ _
  obtain ⟨φ, hφG, hφe, hφ0⟩ := exists_homeomorph_levelZero_prod hG hX e
    fun w w' h => by rw [key, key, h]
  have hφsymm : ∀ (g : G) a t, φ.symm (g • a, t) = g • φ.symm (a, t) := fun g a t => by
    rw [Homeomorph.symm_apply_eq, hφG, φ.apply_symm_apply]
  -- the orbit space of `X₀ = π⁻¹(X/G × {0})` is `X/G`
  let eX := levelZeroOrbitHomeomorph e (fun w => (φ w).1) (continuous_fst.comp φ.continuous)
    (fun g w => by rw [hφG]) (fun x => by rw [hφ0]) fun w => (congrArg Prod.fst (hφe w)).symm
  -- the map `X → X₀`, `x ↦ (π(x), 0, f(x))`
  let θ₀ : X → Pullback F' := fun x =>
    Pullback.mk (Quotient.mk _ x, 0) (f x) (by rw [hF'0]; rfl)
  have hθ₀ : ∀ x, θ₀ x ∈ levelZero e := fun x => Set.Icc.coe_zero
  let θ : EquivariantMap G X (levelZero e) :=
    ⟨⟨fun x => ⟨θ₀ x, hθ₀ x⟩, Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_quotient_mk'.prodMk continuous_const).prodMk f.continuous) _) _⟩,
      fun g x => Subtype.ext (Pullback.ext (by
        change ((Quotient.mk _ (g • x), 0) : orbitRel.Quotient G X × unitInterval) =
          (Quotient.mk _ x, 0)
        rw [quotient_mk_orbitRel_smul]) (f.map_smul g x))⟩
  have hθ : ∀ x, (θ x : Pullback F') = θ₀ x := fun _ => rfl
  have horb : orbitSpaceMap θ θ.map_smul = eX.symm := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
    rw [Homeomorph.eq_symm_apply]
    rfl
  have hstab : ∀ x, stabilizer G (θ x) ≤ stabilizer G x := by
    intro x
    rw [SubMulAction.stabilizer_of_subMul, hθ, Pullback.stabilizer_eq]
    have htype : orbitTypeOf G (f x) = orbitTypeOf G x := by
      have := hF' (Quotient.mk _ x) 0
      rwa [hF'0, orbitSpaceMap_mk, orbitStructure_mk, orbitStructure_mk] at this
    exact (stabilizer_eq_of_orbitTypeOf_eq f.map_smul htype).le
  obtain ⟨θh, hθh⟩ := exists_equivariantHomeomorph_of_stabilizer_le θ hstab
    (horb ▸ eX.symm.bijective) (horb ▸ eX.symm.isOpenMap)
  let Ξ := (θh.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)).trans φ.symm
  have hΞ : ∀ x t, Ξ (x, t) = φ.symm (θ x, t) := fun x t => by
    change φ.symm (θh x, t) = _
    rw [hθh]
  refine ⟨Ξ, fun g x t => ?_, fun x t => ?_, fun x => ?_⟩
  · rw [hΞ, hΞ, θ.map_smul, hφsymm]
  · have := hφe (φ.symm (θ x, t))
    rw [φ.apply_symm_apply] at this
    rw [hΞ, ← he, this]
    rfl
  · have : φ.symm (θ x, 0) = θ x := by rw [Homeomorph.symm_apply_eq, hφ0]
    rw [hΞ, this]
    rfl

/-- **The covering homotopy theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.7.3 (p. 97), existence). Let `G` be a compact Lie group, `X`, `Y` `G`-spaces with `X/G`
hereditarily paracompact, `f : X → Y` equivariant, and `F' : X/G × I → Y/G` a homotopy preserving
the orbit structure and starting at the map `f'` induced by `f`. Then there is an equivariant
homotopy `F : X × I → Y` covering `F'` and starting at `f`. -/
theorem exists_covering_homotopy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : HereditarilyParacompact (orbitRel.Quotient G X)) (f : EquivariantMap G X Y)
    (F' : C(orbitRel.Quotient G X × unitInterval, orbitRel.Quotient G Y))
    (hF' : ∀ q t, orbitStructure G (F' (q, t)) = orbitStructure G q)
    (hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap f f.map_smul q) :
    ∃ F : C(X × unitInterval, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ x t, Quotient.mk (orbitRel G Y) (F (x, t)) = F' (Quotient.mk _ x, t)) ∧
      ∀ x, F (x, 0) = f x := by
  obtain ⟨Ξ, hΞG, hΞfst, hΞ0⟩ := exists_homeomorph_pullback hG hX f F' hF' hF'0
  refine ⟨(Pullback.snd F').comp ⟨Ξ, Ξ.continuous⟩, fun g x t => ?_, fun x t => ?_, hΞ0⟩
  · change Pullback.snd F' (Ξ (g • x, t)) = g • Pullback.snd F' (Ξ (x, t))
    rw [hΞG, Pullback.snd_smul]
  · change Quotient.mk _ (Pullback.snd F' (Ξ (x, t))) = _
    rw [← Pullback.apply_fst, hΞfst]

/-- **Uniqueness in the covering homotopy theorem** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.7.3 (p. 97), last sentence). Any two equivariant homotopies
`F₁, F₂ : X × I → Y` covering `F'` and starting at `f` differ by a self-equivalence `ψ` of `X × I`
(equivariant for `G` acting on `X`) covering the identity of `X/G × I` and equal to the identity
on `X × {0}`: `F₂ = F₁ ∘ ψ`. -/
theorem exists_homeomorph_of_covering_homotopy (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : HereditarilyParacompact (orbitRel.Quotient G X)) (f : EquivariantMap G X Y)
    (F' : C(orbitRel.Quotient G X × unitInterval, orbitRel.Quotient G Y))
    (hF' : ∀ q t, orbitStructure G (F' (q, t)) = orbitStructure G q)
    (hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap f f.map_smul q) (F₁ F₂ : C(X × unitInterval, Y))
    (h₁G : ∀ (g : G) x t, F₁ (g • x, t) = g • F₁ (x, t))
    (h₁c : ∀ x t, Quotient.mk (orbitRel G Y) (F₁ (x, t)) = F' (Quotient.mk _ x, t))
    (h₁0 : ∀ x, F₁ (x, 0) = f x) (h₂G : ∀ (g : G) x t, F₂ (g • x, t) = g • F₂ (x, t))
    (h₂c : ∀ x t, Quotient.mk (orbitRel G Y) (F₂ (x, t)) = F' (Quotient.mk _ x, t))
    (h₂0 : ∀ x, F₂ (x, 0) = f x) :
    ∃ ψ : X × unitInterval ≃ₜ X × unitInterval,
      (∀ (g : G) x t, ψ (g • x, t) = (g • (ψ (x, t)).1, (ψ (x, t)).2)) ∧
      (∀ x t, Quotient.mk (orbitRel G X) (ψ (x, t)).1 = Quotient.mk _ x ∧ (ψ (x, t)).2 = t) ∧
      (∀ x, ψ (x, 0) = (x, 0)) ∧ ∀ p, F₂ p = F₁ (ψ p) := by
  have := hG.isTopologicalGroup
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  obtain ⟨Ξ, hΞG, hΞfst, -⟩ := exists_homeomorph_pullback hG hX f F' hF' hF'0
  have hΞsymm : ∀ (g : G) w, Ξ.symm (g • w) = (g • (Ξ.symm w).1, (Ξ.symm w).2) := fun g w => by
    rw [Homeomorph.symm_apply_eq, hΞG, Prod.mk.eta, Ξ.apply_symm_apply]
  -- every lift `F` is `snd ∘ Γ` for an equivalence `Γ : X × I ≅ F'*Y` (Exercise I.11)
  have hΓ : ∀ F : C(X × unitInterval, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) →
      (∀ x t, Quotient.mk (orbitRel G Y) (F (x, t)) = F' (Quotient.mk _ x, t)) →
      ∃ Γ : X × unitInterval ≃ₜ Pullback F',
        (∀ p, Pullback.fst F' (Γ p) = (Quotient.mk _ p.1, p.2)) ∧
        (∀ p, Pullback.snd F' (Γ p) = F p) ∧ ∀ (g : G) x t, Γ (g • x, t) = g • Γ (x, t) := by
    intro F hFG hFc
    let Γ₀ : X × unitInterval → Pullback F' := fun p =>
      Pullback.mk (Quotient.mk _ p.1, p.2) (F p) (hFc p.1 p.2).symm
    have hΓ₀G : ∀ (g : G) x t, Γ₀ (g • x, t) = g • Γ₀ (x, t) := fun g x t =>
      Pullback.ext (by
        rw [Pullback.fst_smul]
        exact Prod.ext (quotient_mk_orbitRel_smul g x) rfl) (by
        rw [Pullback.snd_smul]
        exact hFG g x t)
    have hΓ₀c : Continuous Γ₀ := Continuous.subtype_mk
      (((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd).prodMk
        F.continuous) _
    let Δ : EquivariantMap G (Pullback F') (Pullback F') :=
      ⟨⟨fun w => Γ₀ (Ξ.symm w), hΓ₀c.comp Ξ.symm.continuous⟩, fun g w => by
        change Γ₀ (Ξ.symm (g • w)) = g • Γ₀ (Ξ.symm w)
        rw [hΞsymm]
        exact hΓ₀G g _ _⟩
    have hΔ : ∀ w, Quotient.mk (orbitRel G (Pullback F')) (Δ w) = Quotient.mk _ w := by
      intro w
      refine Quotient.sound (Pullback.orbitRel_iff.2 ?_)
      change ((Quotient.mk _ (Ξ.symm w).1, (Ξ.symm w).2) : orbitRel.Quotient G X × unitInterval) =
        Pullback.fst F' w
      rw [← hΞfst, Prod.mk.eta, Ξ.apply_symm_apply]
    obtain ⟨Δh, hΔh⟩ := exists_equivariantHomeomorph_of_orbitRel_mk_eq Δ hΔ
    have hval : ∀ p, (Ξ.trans Δh.toHomeomorph) p = Γ₀ p := fun p => by
      change Δh (Ξ p) = Γ₀ p
      rw [hΔh]
      change Γ₀ (Ξ.symm (Ξ p)) = Γ₀ p
      rw [Ξ.symm_apply_apply]
    refine ⟨Ξ.trans Δh.toHomeomorph, fun p => by rw [hval]; rfl, fun p => by rw [hval]; rfl,
      fun g x t => by rw [hval, hval, hΓ₀G]⟩
  obtain ⟨Γ₁, hΓ₁fst, hΓ₁snd, hΓ₁G⟩ := hΓ F₁ h₁G h₁c
  obtain ⟨Γ₂, hΓ₂fst, hΓ₂snd, hΓ₂G⟩ := hΓ F₂ h₂G h₂c
  have hΓ₁symm : ∀ (g : G) w, Γ₁.symm (g • w) = (g • (Γ₁.symm w).1, (Γ₁.symm w).2) :=
    fun g w => by rw [Homeomorph.symm_apply_eq, hΓ₁G, Prod.mk.eta, Γ₁.apply_symm_apply]
  refine ⟨Γ₂.trans Γ₁.symm, fun g x t => ?_, fun x t => ?_, fun x => ?_, fun p => ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [hΓ₂G, hΓ₁symm]
  · have h := hΓ₁fst (Γ₁.symm (Γ₂ (x, t)))
    rw [Γ₁.apply_symm_apply, hΓ₂fst] at h
    simp only [Homeomorph.trans_apply]
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · simp only [Homeomorph.trans_apply]
    rw [Homeomorph.symm_apply_eq]
    refine Pullback.ext (by rw [hΓ₁fst, hΓ₂fst]) (by rw [hΓ₁snd, hΓ₂snd, h₁0, h₂0])
  · rw [← hΓ₁snd, ← hΓ₂snd]
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

/-- **Pull-backs along homotopic maps** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.7.4 (p. 98)). Let `G` be a compact Lie group, `Y` a `G`-space, and `B` a
Hausdorff hereditarily paracompact space with an orbit structure `τ : B → 𝒪_G`. If `f₀, f₁ : B →
Y/G` are homotopic through a homotopy preserving the orbit structure, then the pull-backs `f₀*Y`
and `f₁*Y` are equivalent over `B`. -/
theorem exists_equivariantHomeomorph_pullback_of_homotopy
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {B : Type*} [TopologicalSpace B]
    [T2Space B] (hB : HereditarilyParacompact B) (τ : B → OrbitType G)
    {f₀ f₁ : C(B, orbitRel.Quotient G Y)} (H : ContinuousMap.Homotopy f₀ f₁)
    (hH : ∀ t b, orbitStructure G (H (t, b)) = τ b) :
    ∃ Θ : EquivariantHomeomorph G (Pullback f₀) (Pullback f₁),
      ∀ p, Pullback.fst f₁ (Θ p) = Pullback.fst f₀ p := by
  have := hG.isTopologicalGroup
  let H' : C(B × unitInterval, orbitRel.Quotient G Y) :=
    H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  set e := Pullback.orbitHomeomorph H'
  have he : ∀ w, e (Quotient.mk _ w) = Pullback.fst H' w := fun _ => rfl
  have key : ∀ w : Pullback H', orbitTypeOf G w = τ (productBase e w) := by
    intro w
    rw [← orbitStructure_mk, Pullback.orbitStructure_eq, Pullback.orbitHomeomorph_mk]
    exact hH _ _
  obtain ⟨φ, hφG, hφe, -⟩ := exists_homeomorph_levelZero_prod hG hB e
    fun w w' h => by rw [key, key, h]
  have hφsymm : ∀ (g : G) a t, φ.symm (g • a, t) = g • φ.symm (a, t) := fun g a t => by
    rw [Homeomorph.symm_apply_eq, hφG, φ.apply_symm_apply]
  -- `f₀*Y` as the part of `H'*Y` over `B × {0}`, carried to `B × {1}` along the product
  let ι : Pullback f₀ → Pullback H' := fun p =>
    Pullback.mk (Pullback.fst f₀ p, 0) (Pullback.snd f₀ p) (by
      change H (0, Pullback.fst f₀ p) = _
      rw [H.apply_zero, Pullback.apply_fst])
  have hιc : Continuous ι := Continuous.subtype_mk
    (((Pullback.fst f₀).continuous.prodMk continuous_const).prodMk (Pullback.snd f₀).continuous) _
  have hιG : ∀ (g : G) p, ι (g • p) = g • ι p := fun g p =>
    Pullback.ext (by rw [Pullback.fst_smul]; rfl) (by rw [Pullback.snd_smul]; rfl)
  let β : EquivariantMap G (Pullback f₀) Y :=
    ⟨⟨fun p => Pullback.snd H' (φ.symm ((φ (ι p)).1, 1)), (Pullback.snd H').continuous.comp
      (φ.symm.continuous.comp (((continuous_fst.comp φ.continuous).comp hιc).prodMk
        continuous_const))⟩, fun g p => by
      change Pullback.snd H' (φ.symm ((φ (ι (g • p))).1, 1)) = _
      rw [hιG, hφG, hφsymm, Pullback.snd_smul]
      rfl⟩
  have hfst : ∀ p, Pullback.fst H' (φ.symm ((φ (ι p)).1, 1)) = (Pullback.fst f₀ p, 1) := by
    intro p
    have h1 := hφe (φ.symm ((φ (ι p)).1, 1))
    have h2 := congrArg Prod.fst (hφe (ι p))
    rw [φ.apply_symm_apply] at h1
    rw [← he, h1]
    exact Prod.ext h2.symm rfl
  have hαβ : ∀ p, f₁ (Pullback.orbitHomeomorph f₀ (Quotient.mk _ p)) =
      Quotient.mk (orbitRel G Y) (β p) := by
    intro p
    change f₁ (Pullback.fst f₀ p) = Quotient.mk _ (Pullback.snd H' (φ.symm ((φ (ι p)).1, 1)))
    rw [← Pullback.apply_fst, hfst]
    exact (H.apply_one _).symm
  have hstab : ∀ p, stabilizer G (β p) ≤ stabilizer G p := by
    intro p
    refine le_of_eq ?_
    change stabilizer G (Pullback.snd H' (φ.symm ((φ (ι p)).1, 1))) = _
    rw [← Pullback.stabilizer_eq, stabilizer_eq_stabilizer_fst φ.injective hφG,
      φ.apply_symm_apply, ← stabilizer_eq_stabilizer_fst φ.injective hφG, Pullback.stabilizer_eq,
      Pullback.stabilizer_eq]
    rfl
  obtain ⟨Θ, hΘ⟩ := Pullback.exists_equivariantHomeomorph_lift (Pullback.orbitHomeomorph f₀) β
    hαβ hstab
  exact ⟨Θ, fun p => (hΘ p).1⟩

end CoveringHomotopy

end TopComb
