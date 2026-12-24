module

public import TopComb.Mackey.StableOrbits.BisetSections

/-!
# The representation ring on the global induction category

Let `Ω` be the global induction category of finite groups, `TopComb.GlobalMackey.GlobalGroup`. The
morphisms `G → H` are the elements of `U(G, H)`, the Grothendieck group of the finite `(G, H)`-sets
with free right action of `H`. The representation ring over a field `k` is a contravariant additive
functor

`TopComb.BisetSections.globalRepresentationRing k : Ωᵒᵖ ⥤ Ab`, `G ↦ R(G)`,

where the class of `E` acts by `[V] ↦ [Γ(E ×_H V)]`, the space of sections of the bundle
`E ×_H V → E/H`; see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 7,
p. 279.

The restriction morphism of a homomorphism `φ : G → H` acts by restriction of representations along
`φ` (`map_restrictionHom`), and the induction morphism of a subgroup `K` acts by induction from `K`
to `G` (`map_inductionHom`). For the bundle `G ×_K H` over `G/K` which belongs to `φ : K → H` one
obtains the restriction along `φ` followed by the induction from `K` to `G` (`map_bundleHom`). -/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TauCeti

namespace TopComb.BisetSections

open GlobalMackey BurnsideRing

universe u

variable {G H K : Type} [Group G] [Group H] [Group K] [Finite G] [Finite H] [Finite K]

/-- Two homomorphisms on `U(G, H)` are equal if they agree on the classes of the finite
`(G, H)`-sets with free right action. -/
theorem rightFreePart_hom_ext {A : Type*} [AddCommGroup A] {f f' : rightFreePart G H →+ A}
    (h : ∀ (X : Type) [MulAction (G × H) X] [Finite X] (hX : RightFree G H X),
      f ⟨classOf X, classOf_mem_rightFreePart hX⟩ = f' ⟨classOf X, classOf_mem_rightFreePart hX⟩) :
    f = f' := by
  refine (existsUnique_additive (fun X _ _ hX ↦ f' ⟨classOf X, classOf_mem_rightFreePart hX⟩)
    (fun X Y _ _ _ _ hX hY e ↦ ?_) fun X Y _ _ _ _ hX hY hXY ↦ ?_).unique
      (fun X _ _ hX ↦ h X hX) fun X _ _ hX ↦ rfl
  · exact congrArg f' (Subtype.ext (classOf_congr e))
  · rw [← map_add]
    exact congrArg f' (Subtype.ext (classOf_sum _ _))

variable (k : Type u) [Field k]

theorem existsUnique_repHom : ∃! f : rightFreePart G H →+ (repRing k H →+ repRing k G),
    ∀ (X : Type) [MulAction (G × H) X] [Finite X] (hX : RightFree G H X),
      f ⟨classOf X, classOf_mem_rightFreePart hX⟩ = sectionsHom X k :=
  existsUnique_additive (fun X _ _ _ ↦ sectionsHom X k)
    (fun _ _ _ _ _ _ _ _ e ↦ sectionsHom_congr e)
    fun X Y _ _ _ _ _ _ _ ↦ sectionsHom_sum X Y

/-- **The homomorphism** `U(G, H) → Hom(R(H), R(G))`, `[E] ↦ ([V] ↦ [Γ(E ×_H V)])`. -/
def repHom : rightFreePart G H →+ (repRing k H →+ repRing k G) := (existsUnique_repHom k).choose

theorem repHom_classOf (E : Type) [MulAction (G × H) E] [Finite E] (hE : RightFree G H E) :
    repHom k ⟨classOf E, classOf_mem_rightFreePart hE⟩ = sectionsHom E k :=
  (existsUnique_repHom k).choose_spec.1 E hE

theorem repHom_comp (x : rightFreePart G H) (y : rightFreePart H K) :
    repHom k ⟨bisetComp x.1 y.1, bisetComp_mem_rightFreePart x.2 y.2⟩ =
      (repHom k x).comp (repHom k y) := by
  let F : rightFreePart G H →+ rightFreePart H K →+ (repRing k K →+ repRing k G) :=
    AddMonoidHom.mk' (fun x ↦ (repHom k).comp (AddMonoidHom.mk'
      (fun y ↦ ⟨bisetComp x.1 y.1, bisetComp_mem_rightFreePart x.2 y.2⟩) fun y y' ↦
        Subtype.ext (map_add (bisetComp x.1) y.1 y'.1))) fun x x' ↦ AddMonoidHom.ext fun y ↦ by
          refine Eq.trans (congrArg (repHom k) (Subtype.ext ?_)) (map_add _ _ _)
          exact DFunLike.congr_fun (map_add bisetComp x.1 x'.1) y.1
  let F' : rightFreePart G H →+ rightFreePart H K →+ (repRing k K →+ repRing k G) :=
    AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ (repHom k x).comp (repHom k y))
      fun y y' ↦ by rw [map_add, AddMonoidHom.comp_add]) fun x x' ↦ AddMonoidHom.ext fun y ↦ by
          change (repHom k (x + x')).comp _ = _
          rw [map_add, AddMonoidHom.add_comp]
          rfl
  have h : F = F' := rightFreePart_hom_ext fun X _ _ hX ↦ rightFreePart_hom_ext fun Y _ _ hY ↦ by
    change repHom k ⟨bisetComp (classOf X) (classOf Y), _⟩ = (repHom k _).comp (repHom k _)
    rw [repHom_classOf k X hX, repHom_classOf k Y hY, ← sectionsHom_balanced,
      ← repHom_classOf k (Balanced (G := G) (K := K) H X Y)
      (hX.balanced hY)]
    exact congrArg (repHom k) (Subtype.ext (bisetComp_classOf X Y))
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- **The representation ring as a functor on the global induction category** (T. tom Dieck,
*Transformation Groups*, IV.(8.14), Exercise 7, p. 279): the contravariant additive functor
`G ↦ R(G)`, for which the class of a `(G, H)`-set `E` with free right action acts by
`[V] ↦ [Γ(E ×_H V)]`. -/
def globalRepresentationRing : GlobalGroup.{0}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj G := AddCommGrpCat.of (repRing k G.unop.carrier)
  map f := AddCommGrpCat.ofHom (repHom k f.unop)
  map_id G := AddCommGrpCat.hom_ext <| by
    refine (repHom_classOf k (Translation G.unop.carrier) rightFree_translation).trans ?_
    exact sectionsHom_translation
  map_comp f g := AddCommGrpCat.hom_ext (repHom_comp k g.unop f.unop)

instance : (globalRepresentationRing k).Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext (map_add (repHom k) f.unop g.unop)

/-! ### Restriction and induction -/

section Bundles

variable {k}

/-- For the bundle `G ×_K H` over `G/K` of a homomorphism `φ : K → H`, the sections with values in
`V` are the elements of the representation of `G` which is coinduced from the restriction of `V`
along `φ`. -/
def sectionsGraph (S : Subgroup G) (φ : S →* H) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) :
    sections (G := G) ((G × H) ⧸ graphSubgroup S φ) ρ ≃ₗ[k]
      Representation.coindV S.subtype (ρ.comp φ) where
  toFun f := ⟨fun g ↦ f.1 (((g⁻¹, 1) : G × H) : (G × H) ⧸ graphSubgroup S φ), fun s g ↦ by
    refine Eq.trans (congrArg f.1 ?_) (f.2 (φ s) _)
    refine mk_graph_eq_iff.2 ⟨s, Prod.ext ?_ ?_⟩
    · change 1 * g⁻¹ = ((s : G) * g)⁻¹ * s
      group
    · exact (mul_one _).trans (one_mul _).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨Quotient.lift (fun p : G × H ↦ ρ p.2 (a.1 p.1⁻¹)) fun p q h ↦ by
      obtain ⟨s, rfl⟩ := mk_graph_eq_iff.1 (Quotient.sound h)
      change ρ p.2 (a.1 p.1⁻¹) = ρ (p.2 * φ s) (a.1 (p.1 * s)⁻¹)
      rw [map_mul, mul_apply_eq_comp]
      refine congrArg _ (Eq.trans (congrArg a.1 ?_) (a.2 s _))
      change p.1⁻¹ = (s : G) * (p.1 * s)⁻¹
      group, fun h e ↦ by
      induction e using QuotientGroup.induction_on with
      | H p =>
        change ρ (h * p.2) (a.1 (1 * p.1)⁻¹) = ρ h (ρ p.2 (a.1 p.1⁻¹))
        rw [map_mul, mul_apply_eq_comp, one_mul]⟩
  left_inv f := Subtype.ext <| funext fun e ↦ by
    induction e using QuotientGroup.induction_on with
    | H p =>
      refine (f.2 p.2 _).symm.trans (congrArg (fun q : G × H ↦ f.1 (q : _ ⧸ _)) (Prod.ext ?_ ?_))
      · change 1 * p.1⁻¹⁻¹ = p.1
        group
      · exact mul_one p.2
  right_inv a := Subtype.ext <| funext fun g ↦ by
    change ρ 1 (a.1 g⁻¹⁻¹) = a.1 g
    rw [map_one, inv_inv]
    rfl

omit [Finite G] [Finite H] in
theorem sectionsGraph_rep (S : Subgroup G) (φ : S →* H) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (g : G)
    (f : sections (G := G) ((G × H) ⧸ graphSubgroup S φ) ρ) :
    sectionsGraph S φ ρ (sectionsRep _ ρ g f) =
      Representation.coind S.subtype (ρ.comp φ) g (sectionsGraph S φ ρ f) :=
  Subtype.ext <| funext fun x ↦ congrArg
    (fun q : G × H ↦ f.1 (q : (G × H) ⧸ graphSubgroup S φ)) <|
      show (g⁻¹ * x⁻¹, (1 : H) * 1) = ((x * g)⁻¹, 1) from
        Prod.ext (mul_inv_rev x g).symm (one_mul 1)

/-- **The bundle** `G ×_K H` **over** `G/K` **of a homomorphism** `φ : K → H` **acts by the
restriction along** `φ` **followed by the induction from** `K` **to** `G`. -/
theorem sectionsHom_graph (S : Subgroup G) (φ : S →* H) :
    sectionsHom ((G × H) ⧸ graphSubgroup S φ) k =
      (repRingInd k S).comp (repRingRes k φ).toAddMonoidHom :=
  SplitK0.hom_ext fun V ↦ by
    classical
    let A : FDRep k S := (Action.res (FGModuleCat.{u} k) φ).obj V
    have h1 : ((repRingInd k S).comp (repRingRes k φ).toAddMonoidHom) (SplitK0.of V) =
        SplitK0.of (indFDRep (G := G) A) :=
      (congrArg (repRingInd k S) (repRingRes_of φ V)).trans (repRingInd_of A)
    rw [sectionsHom_of, h1]
    let B : Rep k S := (forget₂ (FDRep k S) (Rep k S)).obj A
    let e := (Representation.equivOfIso (Rep.indCoindIso B)).symm.trans
      (indFDRepForgetEquiv (G := G) A).symm
    refine SplitK0.of_congr (((sectionsGraph S φ V.ρ).trans e.toLinearEquiv).toFDRepIso
      fun g f ↦ ?_)
    refine (congrArg e.toLinearEquiv (sectionsGraph_rep S φ V.ρ g f)).trans ?_
    exact LinearMap.congr_fun (e.isIntertwining' g) (sectionsGraph S φ V.ρ f)

/-- For the bundle of a homomorphism `φ : G → H` over a point the sections with values in `V` are
the elements of `V`: the section `f` corresponds to `f(1)`. -/
def sectionsFullGraph (φ : G →* H) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) : sections (G := G) ((G × H) ⧸ φ.graph) ρ ≃ₗ[k] V where
  toFun f := f.1 ((1 : G × H) : (G × H) ⧸ φ.graph)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Quotient.lift (fun p : G × H ↦ ρ (p.2 * (φ p.1)⁻¹) v) fun p q h ↦ by
      have h1 : φ (p.1⁻¹ * q.1) = p.2⁻¹ * q.2 :=
        MonoidHom.mem_graph.1 (QuotientGroup.leftRel_apply.1 h)
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at h1
      change ρ (p.2 * (φ p.1)⁻¹) v = ρ (q.2 * (φ q.1)⁻¹) v
      rw [h1]
      congr 2
      group, fun h e ↦ by
      induction e using QuotientGroup.induction_on with
      | H p =>
        change ρ (h * p.2 * (φ (1 * p.1))⁻¹) v = ρ h (ρ (p.2 * (φ p.1)⁻¹) v)
        rw [← mul_apply_eq_comp, ← map_mul, one_mul, mul_assoc]⟩
  left_inv f := Subtype.ext <| funext fun e ↦ by
    induction e using QuotientGroup.induction_on with
    | H p =>
      refine (f.2 _ _).symm.trans (congrArg f.1 (QuotientGroup.eq.2 (MonoidHom.mem_graph.2 ?_)))
      change φ ((1 * 1)⁻¹ * p.1) = (p.2 * (φ p.1)⁻¹ * 1)⁻¹ * p.2
      rw [map_mul, one_mul, inv_one, map_one]
      group
  right_inv v := by
    change ρ (1 * (φ 1)⁻¹) v = v
    rw [map_one, inv_one, one_mul, map_one]
    rfl

omit [Finite G] [Finite H] in
theorem sectionsFullGraph_rep (φ : G →* H) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (g : G) (f : sections (G := G) ((G × H) ⧸ φ.graph) ρ) :
    sectionsFullGraph φ ρ (sectionsRep _ ρ g f) = ρ (φ g) (sectionsFullGraph φ ρ f) := by
  refine Eq.trans (congrArg f.1 (QuotientGroup.eq.2 (MonoidHom.mem_graph.2 ?_)))
    (f.2 (φ g) ((1 : G × H) : (G × H) ⧸ φ.graph))
  change φ ((g⁻¹ * 1)⁻¹ * (1 * 1)) = (1 * 1)⁻¹ * (φ g * 1)
  simp

/-- The class of the bundle `G ×_K H` over `G/K` acts by the restriction along `φ : K → H` followed
by the induction from `K` to `G`. -/
theorem map_bundleHom {G H : GlobalGroup.{0}} (S : Subgroup G.carrier) (φ : S →* H.carrier)
    (x : repRing k H.carrier) : (globalRepresentationRing k).map (bundleHom S φ).op x =
      repRingInd k S (repRingRes k φ x) :=
  DFunLike.congr_fun ((repHom_classOf k _ (rightFree_quotient_iff.2 ⟨S, φ, rfl⟩)).trans
    (sectionsHom_graph S φ)) x

/-- The induction morphism of a subgroup `K` of `G` acts by the induction from `K` to `G`. -/
theorem map_inductionHom (G : GlobalGroup.{0}) (S : Subgroup G.carrier) (x : repRing k S) :
    (globalRepresentationRing k).map (inductionHom G S).op x = repRingInd k S x := by
  refine (map_bundleHom (H := ⟨S⟩) S (MonoidHom.id S) x).trans ?_
  rw [repRingRes_id]
  rfl

/-- The restriction morphism of a homomorphism `φ : G → H` acts by the restriction of
representations along `φ`. -/
theorem map_restrictionHom {G H : GlobalGroup.{0}} (φ : G.carrier →* H.carrier)
    (x : repRing k H.carrier) :
    (globalRepresentationRing k).map (restrictionHom φ).op x = repRingRes k φ x := by
  refine DFunLike.congr_fun ((repHom_classOf k _ (rightFree_quotient_iff.2
    ⟨_, _, graph_eq_graphSubgroup φ⟩)).trans (?_ : _ = (repRingRes k φ).toAddMonoidHom)) x
  refine SplitK0.hom_ext fun V ↦ ?_
  rw [sectionsHom_of]
  refine Eq.trans ?_ (repRingRes_of φ V).symm
  exact SplitK0.of_congr ((sectionsFullGraph φ V.ρ).toFDRepIso fun g f ↦
    sectionsFullGraph_rep φ V.ρ g f)

end Bundles

end TopComb.BisetSections
