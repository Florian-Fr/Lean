module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.RetractSpans

/-!
# Ordinary morphisms, transfers and the duality of the induction category

Let `G` be a compact Lie group and `Ω(G)` its induction category (`TopComb.RetractSpans G`). The
morphisms `G/H → G/K` are the elements of `U(G; G/H × G/K)`, so a diagram `G/H ← X → G/K` with a
compact `G`-ENR `X` defines a morphism.

* `TopComb.RetractSpans.homOf_comp_eq`: the composite of two diagrams is the diagram of each space
  which has the properties of the pullback.
* `TopComb.RetractSpans.span α β`: the morphism `G/H → G/K` of a diagram `G/H ← G/L → G/K` with the
  maps `α` and `β`; it depends only on the `G`-homotopy classes (`span_congr`).
* `TopComb.RetractSpans.ordinary β`, `TopComb.RetractSpans.transfer α`: the ordinary morphism of `β`
  and the transfer morphism `α^!`; `span_eq_transfer_comp_ordinary`: the morphism of the diagram is
  `α^!` followed by `β`.
* `TopComb.RetractSpans.dual`, `TopComb.RetractSpans.dualFunctor`: the duality `Ω(G) ≅ Ω(G)ᵒᵖ`, the
  exchange of the factors of `G/H × G/K`.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.4)–(8.8), pp. 273–274.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace RetractSpans

open RetractClassGroupOver

omit [CompactSpace G] [T2Space G] hG in
/-- The `G`-space `G/H` of an object of the induction category. -/
abbrev orbit (H : RetractSpans G) : GSpaceCat.{0} G := cosetSpace H.subgroup.toSubgroup

/-- The morphism `G/H → G/K` which is represented by a compact `G`-ENR over `G/H × G/K`. -/
def homOf {H K : RetractSpans G}
    (Z : CompactGENROver (orbitProduct H.subgroup.toSubgroup K.orbit)) : H ⟶ K := of Z

/-- Every morphism is represented by a compact `G`-ENR over `G/H × G/K`. -/
theorem homOf_surjective {H K : RetractSpans G} (a : H ⟶ K) : ∃ Z, homOf Z = a := of_surjective a

/-- **The composite of two diagrams**: if `P` has the properties of the pullback of `Z → G/K` and
`W → G/K`, then the composite of the morphisms of `G/H ← Z → G/K` and `G/K ← W → G/J` is the
morphism of `G/H ← P → G/J`. -/
theorem homOf_comp_eq {H K J : RetractSpans G}
    {Z : CompactGENROver (orbitProduct H.subgroup.toSubgroup K.orbit)}
    {W : CompactGENROver (orbitProduct K.subgroup.toSubgroup J.orbit)}
    {P : CompactGENROver (orbitProduct H.subgroup.toSubgroup J.orbit)}
    (p : P.space ⟶ Z.space) (q : P.space ⟶ W.space)
    (h : ∀ x, (Z.map.toFun (p.toFun x)).2 = (W.map.toFun (q.toFun x)).1)
    (hi : ∀ x y, p.toFun x = p.toFun y → q.toFun x = q.toFun y → x = y)
    (hs : ∀ z w, (Z.map.toFun z).2 = (W.map.toFun w).1 → ∃ x, p.toFun x = z ∧ q.toFun x = w)
    (hP : ∀ x, P.map.toFun x = ((Z.map.toFun (p.toFun x)).1, (W.map.toFun (q.toFun x)).2)) :
    homOf Z ≫ homOf W = homOf P := by
  refine (spanComp_of K.subgroup.isClosed_toSubgroup Z W).trans (Eq.symm ?_)
  let e : P.space ⟶ (Z.spanPullback K.subgroup.isClosed_toSubgroup W).space :=
    ⟨⟨fun x ↦ ⟨(p.toFun x, q.toFun x), h x⟩,
      (p.toFun.continuous.prodMk q.toFun.continuous).subtype_mk _⟩,
        fun g x ↦ Subtype.ext (Prod.ext (p.map_smul g x) (q.map_smul g x))⟩
  refine of_eq_of_bijective (W := Z.spanPullback K.subgroup.isClosed_toSubgroup W) e
    ⟨fun x y hxy ↦ ?_, fun a ↦ ?_⟩ fun x ↦ (hP x).symm
  · have h1 : (p.toFun x, q.toFun x) = (p.toFun y, q.toFun y) := congrArg Subtype.val hxy
    exact hi x y (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  · obtain ⟨x, h1, h2⟩ := hs a.1.1 a.1.2 a.2
    exact ⟨x, Subtype.ext (Prod.ext h1 h2)⟩

/-! ### The morphisms of diagrams of orbits -/

omit [T2Space G] in
/-- The orbit `G/L` as a compact `G`-ENR over `G/H × Y` by the maps `α` and `β`. -/
def orbitOver {L H : RetractSpans G} {Y : GSpaceCat.{0} G}
    (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ Y) :
    CompactGENROver (orbitProduct H.subgroup.toSubgroup Y) where
  space := L.orbit
  map := orbitProduct.lift α β
  isGENR := (CompactGENR.orbit hG.out _ L.subgroup.isClosed_toSubgroup).isGENR

/-- **The morphism of a diagram** `G/H ← G/L → G/K` with the maps `α` and `β`. -/
def span {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit) : H ⟶ K :=
  homOf (orbitOver α β)

/-- **The ordinary morphism** `G/L → G/K` of a `G`-map `β`, the diagram `G/L = G/L → G/K` (tom
Dieck, *Transformation Groups*, IV.(8.6), p. 273). -/
def ordinary {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) : L ⟶ K := span (𝟙 _) β

/-- **The transfer morphism** `α^! : G/H → G/L` of a `G`-map `α : G/L → G/H`, the diagram
`G/H ← G/L = G/L` (tom Dieck, *Transformation Groups*, IV.(8.5), (8.7), pp. 273–274). -/
def transfer {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit) : H ⟶ L := span α (𝟙 _)

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] hG in
/-- A `G`-homotopy of maps to `G/H × Y` is given by `G`-homotopies of the components. -/
theorem gHomotopic_lift [IsTopologicalGroup G] {Z : GSpaceCat.{0} G} {H : Subgroup G}
    {Y : GSpaceCat.{0} G} {p p' : Z ⟶ cosetSpace H} {r r' : Z ⟶ Y} (h : GSpaceCat.GHomotopic p p')
    (h' : GSpaceCat.GHomotopic r r') :
    GSpaceCat.GHomotopic (orbitProduct.lift p r) (orbitProduct.lift p' r') := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF'⟩ := h'
  exact ⟨⟨⟨fun x ↦ (F x, F' x), F.continuous.prodMk F'.continuous⟩,
    fun z ↦ Prod.ext (F.map_zero_left z) (F'.map_zero_left z),
    fun z ↦ Prod.ext (F.map_one_left z) (F'.map_one_left z)⟩,
    fun t a z ↦ Prod.ext (hF t a z) (hF' t a z)⟩

/-- **Equivalent diagrams define the same morphism**: if `σ : G/L → G/L'` is a `G`-homotopy
equivalence with `α' σ ≃ α` and `β' σ ≃ β`, then the diagrams `(α, β)` and `(α', β')` define the
same morphism. -/
theorem span_eq_of_isGHomotopyEquiv {L L' H K : RetractSpans G} {α : L.orbit ⟶ H.orbit}
    {β : L.orbit ⟶ K.orbit} {α' : L'.orbit ⟶ H.orbit} {β' : L'.orbit ⟶ K.orbit}
    (σ : L.orbit ⟶ L'.orbit) (hσ : GSpaceCat.IsGHomotopyEquiv σ)
    (hα : GSpaceCat.GHomotopic (σ ≫ α') α) (hβ : GSpaceCat.GHomotopic (σ ≫ β') β) :
    span α β = span α' β' :=
  of_eq_of_iff.2 fun γ ↦ (orbitOver α β).isGENR.fiberEulerChar_eq_of_isGHomotopyEquiv hG.out
    (orbitOver α' β').isGENR γ (f := (orbitOver α β).map) (g := (orbitOver α' β').map) hσ
      (gHomotopic_lift hα hβ)

/-- The morphism of a diagram depends only on the `G`-homotopy classes of the maps. -/
theorem span_congr {L H K : RetractSpans G} {α α' : L.orbit ⟶ H.orbit} {β β' : L.orbit ⟶ K.orbit}
    (hα : GSpaceCat.GHomotopic α' α) (hβ : GSpaceCat.GHomotopic β' β) : span α β = span α' β' :=
  span_eq_of_isGHomotopyEquiv (𝟙 _) (GSpaceCat.isGHomotopyEquiv_id _)
    (by rwa [Category.id_comp]) (by rwa [Category.id_comp])

/-- The composite of the diagram `(α, β)` with an ordinary morphism. -/
theorem span_comp_ordinary {L H K J : RetractSpans G} (α : L.orbit ⟶ H.orbit)
    (β : L.orbit ⟶ K.orbit) (γ : K.orbit ⟶ J.orbit) :
    span α β ≫ ordinary γ = span α (β ≫ γ) :=
  homOf_comp_eq (P := orbitOver α (β ≫ γ)) (𝟙 _) β (fun _ ↦ rfl) (fun _ _ h _ ↦ h)
    (fun z _ h ↦ ⟨z, rfl, h⟩) fun _ ↦ rfl

/-- The composite of a transfer morphism with the diagram `(α, β)`. -/
theorem transfer_comp_span {L H K J : RetractSpans G} (γ : H.orbit ⟶ J.orbit)
    (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit) :
    transfer γ ≫ span α β = span (α ≫ γ) β :=
  homOf_comp_eq (P := orbitOver (α ≫ γ) β) α (𝟙 _) (fun _ ↦ rfl) (fun _ _ _ h ↦ h)
    (fun _ w h ↦ ⟨w, h.symm, rfl⟩) fun _ ↦ rfl

/-- **Each diagram is a composite of two special types of morphisms** (tom Dieck, *Transformation
Groups*, IV, p. 273): the morphism of `G/H ← G/L → G/K` is the transfer `α^!` followed by the
ordinary morphism of `β`. -/
theorem span_eq_transfer_comp_ordinary {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit)
    (β : L.orbit ⟶ K.orbit) : span α β = transfer α ≫ ordinary β := by
  rw [ordinary, transfer_comp_span, Category.id_comp]

/-- The ordinary morphism of the identity is the identity morphism. -/
theorem ordinary_id (H : RetractSpans G) : ordinary (𝟙 H.orbit) = 𝟙 H := by
  refine of_eq_of_bijective (Z := orbitOver (𝟙 H.orbit) (𝟙 H.orbit)) (W := .orbit hG.out
    H.subgroup.isClosed_toSubgroup (diagonal_mem_fixedSet H.subgroup.toSubgroup)) (𝟙 _)
      Function.bijective_id fun q ↦ ?_
  exact orbit_diagonal_map H.subgroup.isClosed_toSubgroup q

/-- The transfer morphism of the identity is the identity morphism. -/
theorem transfer_id (H : RetractSpans G) : transfer (𝟙 H.orbit) = 𝟙 H := ordinary_id H

/-- The ordinary morphisms are covariant: `γ β` has the ordinary morphism `β` followed by `γ`. -/
theorem ordinary_comp {L K J : RetractSpans G} (β : L.orbit ⟶ K.orbit) (γ : K.orbit ⟶ J.orbit) :
    ordinary (β ≫ γ) = ordinary β ≫ ordinary γ := (span_comp_ordinary _ β γ).symm

/-- The transfer morphisms are contravariant: `(γ α)^!` is `γ^!` followed by `α^!`. -/
theorem transfer_comp {L K J : RetractSpans G} (α : L.orbit ⟶ K.orbit) (γ : K.orbit ⟶ J.orbit) :
    transfer (α ≫ γ) = transfer γ ≫ transfer α := (transfer_comp_span γ α _).symm

/-- `G`-homotopic maps have the same ordinary morphism. -/
theorem ordinary_congr {L K : RetractSpans G} {β β' : L.orbit ⟶ K.orbit}
    (h : GSpaceCat.GHomotopic β' β) : ordinary β = ordinary β' :=
  span_congr (GSpaceCat.gHomotopic_refl _) h

/-- `G`-homotopic maps have the same transfer morphism. -/
theorem transfer_congr {L K : RetractSpans G} {α α' : L.orbit ⟶ K.orbit}
    (h : GSpaceCat.GHomotopic α' α) : transfer α = transfer α' :=
  span_congr h (GSpaceCat.gHomotopic_refl _)

/-! ### Duality -/

/-- **The dual morphism**: the exchange `U(G; G/H × G/K) → U(G; G/K × G/H)` of the factors. -/
def dual {H K : RetractSpans G} (a : H ⟶ K) : K ⟶ H :=
  RetractClassGroupOver.map (orbitProduct.swap H.subgroup.toSubgroup K.subgroup.toSubgroup) a

/-- The dual of the morphism of `G/H ← Z → G/K` is the morphism of `G/K ← Z → G/H`. -/
theorem dual_homOf {H K : RetractSpans G}
    (Z : CompactGENROver (orbitProduct H.subgroup.toSubgroup K.orbit)) :
    dual (homOf Z) =
      homOf (Z.comp (orbitProduct.swap H.subgroup.toSubgroup K.subgroup.toSubgroup)) :=
  map_of _ _

/-- The duality is an involution. -/
theorem dual_dual {H K : RetractSpans G} (a : H ⟶ K) : dual (dual a) = a := by
  obtain ⟨Z, rfl⟩ := homOf_surjective a
  rw [dual_homOf, dual_homOf]
  rfl

/-- The duality is additive. -/
theorem dual_add {H K : RetractSpans G} (a b : H ⟶ K) : dual (a + b) = dual a + dual b :=
  map_add (RetractClassGroupOver.map _) a b

/-- The duality reverses the composition. -/
theorem dual_comp {H K J : RetractSpans G} (a : H ⟶ K) (b : K ⟶ J) :
    dual (a ≫ b) = dual b ≫ dual a := by
  obtain ⟨Z, rfl⟩ := homOf_surjective a
  obtain ⟨W, rfl⟩ := homOf_surjective b
  let P := Z.spanPullback K.subgroup.isClosed_toSubgroup W
  have h : homOf Z ≫ homOf W = homOf P := spanComp_of K.subgroup.isClosed_toSubgroup Z W
  rw [h, dual_homOf, dual_homOf, dual_homOf]
  have hc : Continuous fun p : P.space ↦ (p.1 : Z.space × W.space) := continuous_subtype_val
  exact (homOf_comp_eq
    (P := P.comp (orbitProduct.swap H.subgroup.toSubgroup J.subgroup.toSubgroup))
    ⟨⟨fun p : P.space ↦ p.1.2, continuous_snd.comp hc⟩, fun _ _ ↦ rfl⟩
    ⟨⟨fun p : P.space ↦ p.1.1, continuous_fst.comp hc⟩, fun _ _ ↦ rfl⟩ (fun p ↦ p.2.symm)
    (fun _ _ h h' ↦ Subtype.ext (Prod.ext h' h)) (fun (w : W.space) (z : Z.space) h ↦
      ⟨(⟨(z, w), Eq.symm h⟩ : P.space), rfl, rfl⟩) fun _ ↦ rfl).symm

/-- The dual of the morphism of the diagram `(α, β)` is the morphism of the diagram `(β, α)`. -/
theorem dual_span {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit) :
    dual (span α β) = span β α := dual_homOf _

/-- The dual of the ordinary morphism of `β` is the transfer morphism `β^!`. -/
theorem dual_ordinary {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) :
    dual (ordinary β) = transfer β := dual_span _ _

/-- The dual of the transfer morphism `α^!` is the ordinary morphism of `α`. -/
theorem dual_transfer {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit) :
    dual (transfer α) = ordinary α := dual_span _ _

/-- The identity morphisms are self-dual. -/
theorem dual_id (H : RetractSpans G) : dual (𝟙 H) = 𝟙 H := by
  rw [← ordinary_id, dual_ordinary, transfer_id, ordinary_id]

variable (G) in
/-- **The duality functor** `Ω(G) ⥤ Ω(G)ᵒᵖ`, the identity on objects (tom Dieck, *Transformation
Groups*, IV.(8.8), p. 274). -/
def dualFunctor : RetractSpans G ⥤ (RetractSpans G)ᵒᵖ where
  obj H := .op H
  map a := (dual a).op
  map_id H := congrArg Quiver.Hom.op (dual_id H)
  map_comp a b := congrArg Quiver.Hom.op (dual_comp a b)

instance : (dualFunctor G).Additive where
  map_add {_ _ a b} := congrArg Quiver.Hom.op (dual_add a b)

/-- The duality functor is its own inverse. -/
theorem dualFunctor_comp_leftOp : dualFunctor G ⋙ (dualFunctor G).leftOp = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ a ↦ heq_of_eq (dual_dual a)

/-- The duality functor is its own inverse. -/
theorem leftOp_comp_dualFunctor : (dualFunctor G).leftOp ⋙ dualFunctor G = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ a ↦
    heq_of_eq (congrArg Quiver.Hom.op (dual_dual a.unop))

variable (G) in
/-- **The duality** `Ω(G) ≌ Ω(G)ᵒᵖ` as an equivalence of categories. -/
def dualEquivalence : RetractSpans G ≌ (RetractSpans G)ᵒᵖ where
  functor := dualFunctor G
  inverse := (dualFunctor G).leftOp
  unitIso := eqToIso dualFunctor_comp_leftOp.symm
  counitIso := eqToIso leftOp_comp_dualFunctor
  functor_unitIso_comp H := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

end RetractSpans

end TopComb
