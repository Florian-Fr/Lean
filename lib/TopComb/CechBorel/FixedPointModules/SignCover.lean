module

public import TopComb.CechBorel.FixedPointModules.BorelDoubleCover
public import TopComb.CechBorel.FixedPointModules.CentralCover
public import TopComb.CechBorel.FixedPointModules.PairDoubleCover
public import TopComb.CechBorel.FixedPointModules.PairLocalization
public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopComb.Cohomology.DoubleCover.Naturality

/-!
# The double cover of a Borel pair defined by a character of order two

Let `χ : G → {1, -1}` be a homomorphism, and let `(X, A)` be a pair of `G`-spaces. On the product
`{1, -1} × X` let `G` act by `g (ε, x) = (χ(g) ε, g x)`. The projection to `X` is an equivariant
double cover, whose involution commutes with the action, and the pairs

`(EG ×_G ({1, -1} × X), EG ×_G ({1, -1} × A)) → (EG ×_G X, EG ×_G A)`

form a double cover of pairs (`TopComb.FixedPointModules.signPairCover`). A label of the vertices is
pulled back from the case in which `X` is a point (`TopComb.FixedPointModules.signDoubleLabel`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology Opposite Simplicial SSet

namespace TopComb.FixedPointModules

open Height.DoubleCover (chosenLabel parity parity_lift source_map target_map vertexAt
  vertexAt_face)
open Height (Sing)

variable {G : Type} [Group G] (χ : G →* ℤˣ)

/-- **The product** `{1, -1} × X` with the action `g (ε, x) = (χ(g) ε, g x)`. -/
def SignProduct (_χ : G →* ℤˣ) (X : Type) : Type := ℤˣ × X

section Space

variable (X : Type) [TopologicalSpace X] [MulAction G X]

instance : TopologicalSpace (SignProduct χ X) := inferInstanceAs (TopologicalSpace (ℤˣ × X))

instance : MulAction G (SignProduct χ X) where
  smul g z := (χ g * z.1, g • z.2)
  one_smul z := Prod.ext ((congrArg (· * z.1) (map_one χ)).trans (one_mul _)) (one_smul G z.2)
  mul_smul g h z := Prod.ext ((congrArg (· * z.1) (map_mul χ g h)).trans (mul_assoc _ _ _))
    (mul_smul g h z.2)

instance : MulAction ℤˣ (SignProduct χ X) where
  smul ε z := (ε * z.1, z.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

instance [ContinuousConstSMul G X] : ContinuousConstSMul G (SignProduct χ X) :=
  ⟨fun g ↦ (continuous_of_discreteTopology (f := fun ε : ℤˣ ↦ χ g * ε)).prodMap
    (continuous_const_smul g)⟩

instance : ContinuousConstSMul ℤˣ (SignProduct χ X) :=
  ⟨fun δ ↦ (continuous_of_discreteTopology (f := fun ε : ℤˣ ↦ δ * ε)).prodMap continuous_id⟩

omit [TopologicalSpace X] in
/-- The involution commutes with the action. -/
theorem smul_units_comm (g : G) (δ : ℤˣ) (z : SignProduct χ X) : g • δ • z = δ • g • z :=
  Prod.ext (mul_left_comm (χ g) δ z.1) rfl

/-- The projection `{1, -1} × X → X`. -/
def signProj : EquivariantMap G (SignProduct χ X) X where
  toFun z := z.2
  continuous_toFun := continuous_snd
  map_smul' _ _ := rfl

/-- The projection `{1, -1} × X → X` is a principal double cover. -/
theorem isQuotientCoveringMap_signProj : IsQuotientCoveringMap (signProj χ X) ℤˣ := by
  have h : IsOpenQuotientMap (signProj χ X) :=
    ⟨fun x ↦ ⟨(1, x), rfl⟩, (signProj χ X).toContinuousMap.continuous, isOpenMap_snd⟩
  refine { h.isQuotientMap, (inferInstance : ContinuousConstSMul ℤˣ (SignProduct χ X)) with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · rintro ⟨ε, x⟩ ⟨δ, y⟩
    constructor
    · intro h
      obtain rfl : x = y := h
      exact ⟨ε * δ⁻¹, Prod.ext (inv_mul_cancel_right ε δ) rfl⟩
    · rintro ⟨γ, h⟩
      exact (congrArg Prod.snd h).symm
  · rintro ⟨ε, x⟩
    refine ⟨{ε} ×ˢ univ, prod_mem_nhds (by simp) Filter.univ_mem, fun δ hδ ↦ ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hδ
    have h₁ : z.1 = ε := hz.1
    have h₂ : δ * z.1 = ε := hz'.1
    rw [h₁] at h₂
    exact mul_eq_right.1 h₂

/-- The involution as an equivariant map. -/
def signMove (δ : ℤˣ) : EquivariantMap G (SignProduct χ X) (SignProduct χ X) where
  toFun z := δ • z
  continuous_toFun := continuous_const_smul δ
  map_smul' g z := (smul_units_comm χ X g δ z).symm

variable {X}

/-- The invariant subspace `{1, -1} × A`. -/
def signPart (A : SubMulAction G X) : SubMulAction G (SignProduct χ X) where
  carrier := {z | z.2 ∈ A}
  smul_mem' g _ h := A.smul_mem g h

/-- The equivariant map of the products of an equivariant map. -/
def signMap {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G X Y) :
    EquivariantMap G (SignProduct χ X) (SignProduct χ Y) where
  toFun z := (z.1, f z.2)
  continuous_toFun := continuous_id.prodMap f.continuous
  map_smul' g z := Prod.ext rfl (f.map_smul' g z.2)

end Space

/-! ### The cover of simplicial pairs -/

section Cover

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

/-- The projection of Borel pairs. -/
abbrev signPairProj : borelPair (signPart χ A) ⟶ borelPair A :=
  inducedPairMap (signProj χ X) fun _ h ↦ h

/-- The involution on the Borel pair. -/
abbrev signPairMove (δ : ℤˣ) : borelPair (signPart χ A) ⟶ borelPair (signPart χ A) :=
  inducedPairMap (signMove χ X δ) fun _ h ↦ h

/-- The projection of the singular simplices of the Borel constructions is surjective. -/
theorem signPairProj_surjective (n : ℕ) : Function.Surjective
    ((TopCat.toSSet.map (TopPair.Hom.fst (signPairProj χ A))).app (op ⦋n⦌)) :=
  let := borelInvolutionAction (smul_units_comm χ X)
  IsQuotientCoveringMap.toSSet_map_app_surjective
    (E := TopCat.of (BorelTotalSpace G (SignProduct χ X)))
    (p := TopCat.ofHom (X := BorelTotalSpace G (SignProduct χ X)) (borelMap (signProj χ X)))
    (isQuotientCoveringMap_borelMap (smul_units_comm χ X) (isQuotientCoveringMap_signProj χ X)) _

/-- Two simplices with the same projection differ by the involution. -/
theorem exists_signPairMove {n : ℕ}
    (σ σ' : (TopCat.toSSet.obj (borelPair (signPart χ A)).fst) _⦋n⦌)
    (h : (TopCat.toSSet.map (TopPair.Hom.fst (signPairProj χ A))).app (op ⦋n⦌) σ =
      (TopCat.toSSet.map (TopPair.Hom.fst (signPairProj χ A))).app (op ⦋n⦌) σ') :
    ∃ δ, (TopCat.toSSet.map (TopPair.Hom.fst (signPairMove χ A δ))).app (op ⦋n⦌) σ = σ' := by
  let := borelInvolutionAction (smul_units_comm χ X)
  have hq := isQuotientCoveringMap_borelMap (smul_units_comm χ X)
    (isQuotientCoveringMap_signProj χ X)
  have := hq.toContinuousConstSMul
  obtain ⟨δ, hδ⟩ := (IsQuotientCoveringMap.toSSet_map_app_eq_iff
    (E := TopCat.of (BorelTotalSpace G (SignProduct χ X)))
    (p := TopCat.ofHom (X := BorelTotalSpace G (SignProduct χ X)) (borelMap (signProj χ X)))
    hq σ' σ).1 h.symm
  exact ⟨δ, hδ⟩

/-- A simplex that is fixed by the element `δ` exists only for `δ = 1`. -/
theorem eq_one_of_signPairMove {n : ℕ} (δ : ℤˣ)
    (σ : (TopCat.toSSet.obj (borelPair (signPart χ A)).fst) _⦋n⦌)
    (h : (TopCat.toSSet.map (TopPair.Hom.fst (signPairMove χ A δ))).app (op ⦋n⦌) σ = σ) :
    δ = 1 := by
  let := borelInvolutionAction (smul_units_comm χ X)
  have hq := isQuotientCoveringMap_borelMap (smul_units_comm χ X)
    (isQuotientCoveringMap_signProj χ X)
  have := hq.isCancelSMul
  let v (τ : (TopCat.toSSet.obj (borelPair (signPart χ A)).fst) _⦋n⦌) :
      BorelTotalSpace G (SignProduct χ X) :=
    TauCeti.TopCat.simplexMap τ (SimplexCategory.toTopInitialVertex _)
  have h₁ : δ • v σ = v σ := congrArg v h
  exact IsCancelSMul.right_cancel δ 1 (v σ) (h₁.trans (one_smul ℤˣ (v σ)).symm)

/-- **The double cover of Borel pairs** defined by a character `χ : G → {1, -1}`, on singular
simplices. -/
def signPairCover : PairCover ℤˣ ⊥ (TopPair.toSSetPair.obj (borelPair (signPart χ A)))
    (TopPair.toSSetPair.obj (borelPair A)) where
  act δ := TopPair.toSSetPair.map (signPairMove χ A δ)
  act_one := by
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_id _)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    exact (borelMap_mk (signMove χ X 1) e x).trans (congrArg (borelMk G e) (one_smul ℤˣ x))
  act_mul δ γ := by
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_comp _ _)
    exact (inducedPairMap_comp (signMove χ X δ) (fun _ h ↦ h) (signMove χ X γ) (fun _ h ↦ h)
      (signMove χ X (δ * γ)) fun z ↦ mul_smul δ γ z).symm
  proj := TopPair.toSSetPair.map (signPairProj χ A)
  act_proj δ := by
    refine (TopPair.toSSetPair.map_comp _ _).symm.trans (congrArg (TopPair.toSSetPair.map ·) ?_)
    exact inducedPairMap_comp (signProj χ X) (fun _ h ↦ h) (signMove χ X δ) (fun _ h ↦ h)
      (signProj χ X) fun _ ↦ rfl
  surjective n := signPairProj_surjective χ A n
  exists_act n σ σ' h := exists_signPairMove χ A σ σ' h
  mem_sub n σ h := by
    obtain ⟨ρ, hρ⟩ := mem_pairSub.1 h
    let := borelInvolutionAction (smul_units_comm χ A)
    obtain ⟨τ, rfl⟩ := IsQuotientCoveringMap.toSSet_map_app_surjective
      (E := TopCat.of (BorelTotalSpace G (SignProduct χ A)))
      (p := TopCat.ofHom (X := BorelTotalSpace G (SignProduct χ A)) (borelMap (signProj χ A)))
      (isQuotientCoveringMap_borelMap (smul_units_comm χ A) (isQuotientCoveringMap_signProj χ A))
      _ ρ
    let j : EquivariantMap G (SignProduct χ A) (signPart χ A) :=
      { toFun := fun z ↦ ⟨(z.1, z.2.1), z.2.2⟩
        continuous_toFun := (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        map_smul' := fun _ _ ↦ rfl }
    let σ₁ := (TopCat.toSSet.map (TopCat.ofHom (borelMap j))).app (op ⦋n⦌) τ
    have e : TopCat.ofHom (borelMap (signProj χ A)) ≫ (borelPair A).map =
        TopCat.ofHom (borelMap j) ≫ (borelPair (signPart χ A)).map ≫
          TopPair.Hom.fst (signPairProj χ A) := TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      refine (congrArg (borelPair A).map (borelMap_mk (signProj χ A) e x)).trans ?_
      refine (borelMap_mk (Volovikov.subMulActionIncl A) e _).trans ?_
      refine Eq.trans ?_ (congrArg (fun w ↦ TopPair.Hom.fst (signPairProj χ A)
        ((borelPair (signPart χ A)).map w)) (borelMap_mk j e x)).symm
      refine Eq.trans ?_ (congrArg (TopPair.Hom.fst (signPairProj χ A))
        (borelMap_mk (Volovikov.subMulActionIncl (signPart χ A)) e (j x))).symm
      exact (borelMap_mk (signProj χ X) e ((Volovikov.subMulActionIncl (signPart χ A)) (j x))).symm
    have he := congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋n⦌) τ) e
    obtain ⟨δ, hδ⟩ := exists_signPairMove χ A
      ((TopCat.toSSet.map (borelPair (signPart χ A)).map).app (op ⦋n⦌) σ₁) σ (he.symm.trans hρ)
    refine mem_pairSub.2 ⟨(TopCat.toSSet.map
      (TopPair.Hom.snd (signPairMove χ A δ))).app (op ⦋n⦌) σ₁, Eq.trans ?_ hδ⟩
    exact congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋n⦌) σ₁)
      (TopPair.Hom.w (signPairMove χ A δ))
  act_eq_id := by
    rintro _ rfl
    refine Eq.trans (congrArg (TopPair.toSSetPair.map ·) ?_) (TopPair.toSSetPair.map_id _)
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_)
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    exact (borelMap_mk (signMove χ X 1) e x).trans (congrArg (borelMk G e) (one_smul ℤˣ x))
  mem_of_fixed n δ σ h := Subgroup.mem_bot.2 (eq_one_of_signPairMove χ A δ σ h)

/-! ### The label -/

/-- The space with one point, with the trivial action. -/
def OnePoint (_G : Type) : Type := PUnit.{1}

instance : TopologicalSpace (OnePoint G) := inferInstanceAs (TopologicalSpace PUnit.{1})

instance : MulAction G (OnePoint G) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul G (OnePoint G) := ⟨fun _ ↦ continuous_id⟩

/-- The map to a point. -/
def toOnePoint (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] :
    EquivariantMap G X (OnePoint G) where
  toFun _ := PUnit.unit
  continuous_toFun := continuous_const
  map_smul' _ _ := rfl

/-- The double cover `EG ×_G {1, -1} → EG ×_G pt`. -/
theorem isQuotientCoveringMap_pointCover :
    letI := borelInvolutionAction (smul_units_comm χ (OnePoint G))
    IsQuotientCoveringMap (E := BorelTotalSpace G (SignProduct χ (OnePoint G)))
      (⟨borelMap (signProj χ (OnePoint G)), (borelMap (signProj χ (OnePoint G))).continuous⟩ :
        C(BorelTotalSpace G (SignProduct χ (OnePoint G)), borelSpace G (OnePoint G))) ℤˣ :=
  isQuotientCoveringMap_borelMap (smul_units_comm χ (OnePoint G))
    (isQuotientCoveringMap_signProj χ (OnePoint G))

/-- The sum of the labels of the end points of a lift of a `1`-simplex of `EG ×_G pt` to
`EG ×_G {1, -1}`. -/
def pointEdge : (Sing (borelSpace G (OnePoint G))) _⦋1⦌ → ZMod 2 :=
  let := borelInvolutionAction (smul_units_comm χ (OnePoint G))
  parity (isQuotientCoveringMap_pointCover χ) (chosenLabel (isQuotientCoveringMap_pointCover χ))

/-- The map of the Borel constructions defined by `X → pt`, for the products with `{1, -1}`. -/
def toPointCover (X : Type) [TopologicalSpace X] [MulAction G X] :
    C(borelSpace G (SignProduct χ X), BorelTotalSpace G (SignProduct χ (OnePoint G))) :=
  borelMap (signMap χ (toOnePoint G X))

omit [ContinuousConstSMul G X] in
/-- The map to the cover of the point commutes with the projections. -/
theorem borelMap_toPointCover (z : borelSpace G (SignProduct χ X)) :
    borelMap (signProj χ (OnePoint G)) (toPointCover χ X z) =
      borelMap (toOnePoint G X) (borelMap (signProj χ X) z) := by
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (borelMap (signProj χ (OnePoint G)))
    (borelMap_mk (signMap χ (toOnePoint G X)) e x)).trans ?_
  refine (borelMap_mk (signProj χ (OnePoint G)) e _).trans ?_
  refine Eq.trans ?_ (congrArg (borelMap (toOnePoint G X)) (borelMap_mk (signProj χ X) e x)).symm
  exact (borelMap_mk (toOnePoint G X) e _).symm

omit [ContinuousConstSMul G X] in
/-- The map to the cover of the point commutes with the involutions. -/
theorem toPointCover_move (δ : ℤˣ) (z : borelSpace G (SignProduct χ X)) :
    toPointCover χ X (borelMap (signMove χ X δ) z) =
      borelInvolution (smul_units_comm χ (OnePoint G)) δ (toPointCover χ X z) := by
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (toPointCover χ X) (borelMap_mk (signMove χ X δ) e x)).trans ?_
  refine (borelMap_mk (signMap χ (toOnePoint G X)) e _).trans ?_
  refine Eq.trans ?_ (congrArg (borelInvolution (smul_units_comm χ (OnePoint G)) δ)
    (borelMap_mk (signMap χ (toOnePoint G X)) e x)).symm
  exact (borelInvolution_mk (smul_units_comm χ (OnePoint G)) δ e
    (signMap χ (toOnePoint G X) x)).symm

/-- **The labelled double cover of Borel pairs** defined by a character `χ : G → {1, -1}`. The label
is pulled back along `X → pt`. -/
def signDoubleLabel : DoubleLabel (TopPair.toSSetPair.obj (borelPair (signPart χ A)))
    (TopPair.toSSetPair.obj (borelPair A)) :=
  let := borelInvolutionAction (smul_units_comm χ (OnePoint G))
  let l := chosenLabel (isQuotientCoveringMap_pointCover χ)
  { cover := signPairCover χ A
    label := fun v ↦ l.value (toPointCover χ X (vertexAt v 0))
    label_move := fun v ↦ by
      refine Eq.trans (congrArg l.value ?_) (l.flip (toPointCover χ X (vertexAt v 0)))
      refine Eq.trans (congrArg (toPointCover χ X) ?_) (toPointCover_move χ (-1) (vertexAt v 0))
      exact DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
        (TopPair.Hom.fst (signPairMove χ A (-1))) v) _
    edge := pointEdge χ ∘ (TopCat.toSSet.map
      (TopCat.ofHom (borelMap (toOnePoint G X)))).app (op ⦋1⦌)
    edge_proj := fun τ ↦ by
      let τ₁ : (Sing (BorelTotalSpace G (SignProduct χ (OnePoint G)))) _⦋1⦌ :=
        (TopCat.toSSet.map (TopCat.ofHom (toPointCover χ X))).app (op ⦋1⦌) τ
      have h₀ : TopPair.Hom.fst (signPairProj χ A) ≫ TopCat.ofHom (borelMap (toOnePoint G X)) =
          TopCat.ofHom (toPointCover χ X) ≫ TopCat.ofHom (⟨borelMap (signProj χ (OnePoint G)),
            (borelMap (signProj χ (OnePoint G))).continuous⟩ :
            C(BorelTotalSpace G (SignProduct χ (OnePoint G)), borelSpace G (OnePoint G))) :=
        TopCat.ext fun z ↦ (borelMap_toPointCover χ z).symm
      have h₁ : (TopCat.toSSet.map (TopCat.ofHom (borelMap (toOnePoint G X)))).app (op ⦋1⦌)
          ((TopCat.toSSet.map (TopPair.Hom.fst (signPairProj χ A))).app (op ⦋1⦌) τ) =
          (Height.DoubleCover.singMap (⟨borelMap (signProj χ (OnePoint G)),
            (borelMap (signProj χ (OnePoint G))).continuous⟩ :
            C(BorelTotalSpace G (SignProduct χ (OnePoint G)), borelSpace G (OnePoint G)))).app
              (op ⦋1⦌) τ₁ :=
        congrArg (fun f ↦ (TopCat.toSSet.map f).app (op ⦋1⦌) τ) h₀
      refine (congrArg (pointEdge χ) h₁).trans ?_
      refine (parity_lift (isQuotientCoveringMap_pointCover χ) l τ₁).trans ?_
      rw [CharTwo.sub_eq_add]
      refine congrArg₂ (· + ·) (congrArg l.value ?_) (congrArg l.value ?_)
      · refine (target_map (toPointCover χ X) τ).trans (congrArg (toPointCover χ X) ?_)
        exact (vertexAt_face τ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0).symm
      · refine (source_map (toPointCover χ X) τ).trans (congrArg (toPointCover χ X) ?_)
        exact (vertexAt_face τ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) 0).symm }

end Cover

end TopComb.FixedPointModules
