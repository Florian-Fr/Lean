module

public import TopComb.SerreGeneralGroups.BorelCharts
public import TopComb.BorelGeneralGroups.Maps

/-!
# Charts of a Borel construction over the Borel construction of a second space

Let `G` be a topological group, `F` and `X` two `G`-spaces, `A ⊆ F` an invariant subset and
`B = A × X`. The projection `(F × X)_G → X_G`, `[e, (y, x)] ↦ [e, x]`, has the pair `(F, A)` as
fibre. For a singular simplex `e = (e₁, e₂) : Δᵖ → EG × X` the map `(t, y) ↦ [e₁(t), (y, e₂(t))]` is
a chart over the simplex of `X_G` below `e` (`TopComb.JoinBorel.baseChart`).

Let `X₀` be a path component of `X` whose translates `g X₀` cover `X`. The charts for the simplices
of `EG × X₀` are a chart system (`TopComb.JoinBorel.baseChartSystem`): `EG × X₀` is path connected,
every simplex of `X_G` lifts to `EG × X₀`, and two lifts differ by a continuous function
`γ : Δᵖ → G` with values in the group of the elements `g` with `g X₀ = X₀`. For a point `X` these
are the charts of `F_G → BG`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology MulAction

namespace TopComb

/-- Translation by a group element preserves the relation of being joined by a path. -/
theorem joined_smul {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (g : G) {x y : X} (h : Joined x y) : Joined (g • x) (g • y) :=
  h.map (continuous_const_smul g)

/-- Two vertices of the singular complex of a path connected space are joined by an edge. -/
theorem exists_singular_edge {Z : TopCat.{0}} [PathConnectedSpace Z]
    (a b : (TopCat.toSSet.obj Z) _⦋0⦌) : ∃ e : (TopCat.toSSet.obj Z) _⦋1⦌,
      (TopCat.toSSet.obj Z).δ 0 e = b ∧ (TopCat.toSSet.obj Z).δ 1 e = a := by
  let δ : Path (singularSimplex a default) (singularSimplex b default) :=
    (PathConnectedSpace.joined _ _).somePath
  have h₁ (j : Fin 2) (t : TopSimplex 0) :
      (StdSimplex.map j.succAbove t : TopSimplex 1) = StdSimplex.single (j.succAbove 0) := by
    rw [Subsingleton.elim t (StdSimplex.single 0), StdSimplex.map_single]
  refine ⟨singularSimplex.symm (δ.toContinuousMap.comp
    ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩), ?_, ?_⟩
  · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
    refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 0 t)).trans ?_
    refine (congrArg δ StdSimplex.homeomorphI_single_one).trans (δ.target.trans ?_)
    exact congrArg (singularSimplex b) (Subsingleton.elim _ _)
  · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
    refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 1 t)).trans ?_
    refine (congrArg δ StdSimplex.homeomorphI_single_zero).trans (δ.source.trans ?_)
    exact congrArg (singularSimplex a) (Subsingleton.elim _ _)

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F X : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

variable (G F X) in
/-- The projection `F × X → X` as an equivariant map. -/
def sndProj : EquivariantMap G (F × X) X := ⟨ContinuousMap.snd, fun _ _ ↦ rfl⟩

variable (G F X) in
/-- The projection `(F × X)_G → X_G`. -/
abbrev baseProjHom : TopCat.of (Space G (F × X)) ⟶ TopCat.of (Space G X) :=
  TopCat.ofHom (induced (sndProj G F X))

/-- The invariant subset `A × X` of `F × X`. -/
def prodSub (A : SubMulAction G F) (X : Type) [MulAction G X] : SubMulAction G (F × X) where
  carrier := {z | z.1 ∈ A}
  smul_mem' g _ hz := A.smul_mem g hz

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F] [ContinuousSMul G F]
  [TopologicalSpace X] [ContinuousSMul G X] in
/-- The points of `A × X`. -/
theorem mem_prodSub {A : SubMulAction G F} {z : F × X} : z ∈ prodSub A X ↔ z.1 ∈ A := Iff.rfl

variable (A : SubMulAction G F)

/-- The map `(t, y) ↦ [e₁(t), (y, e₂(t))]`. -/
def baseBorelMap {K : Type} [TopologicalSpace K] (e : C(K, MilnorJoin G × X)) :
    C(K × F, Space G (F × X)) :=
  ⟨fun z ↦ Quotient.mk _ ((e z.1).1, (z.2, (e z.1).2)), continuous_quotient_mk'.comp (by fun_prop)⟩

/-- The map `(t, y) ↦ [e₁(t), (y, e₂(t))]` sends the points with `y ∈ A` to `(A × X)_G`. -/
theorem baseBorelMap_mem {K : Type} [TopologicalSpace K] (e : C(K, MilnorJoin G × X)) (s : K)
    {y : F} (hy : y ∈ A) : baseBorelMap e (s, y) ∈ Set.range (pair (prodSub A X)).map :=
  (mk_mem_range_incl (prodSub A X) ((e s).1, (y, (e s).2))).2 hy

variable (G X) in
/-- The map `EG × X → X_G`. -/
def quotientHom : TopCat.of (MilnorJoin G × X) ⟶ TopCat.of (Space G X) :=
  TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- **The chart** `(t, y) ↦ [e₁(t), (y, e₂(t))]` over a singular simplex of `X_G`. -/
def baseChart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G × X))) _⦋p⦌) :
    SimplexChart (P := singularPair (prodSub A X)) (singularFibre A)
      (TopCat.toSSet.map (baseProjHom G F X))
      ((TopCat.toSSet.map (quotientHom G X)).app _ e) :=
  singularChart (R := TopPair.ofSubset (X := TopCat.of F) (A : Set F)) (S := pair (prodSub A X))
    (baseProjHom G F X) (baseBorelMap (F := F) (singularSimplex e)) (fun _ _ ↦ rfl)
    fun s a ↦ baseBorelMap_mem A _ s a.2

/-- The chart identifies the simplices of `Δᵖ × F` with those of the pulled back space. -/
theorem isPullback_baseChart {p : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G × X))) _⦋p⦌) : (baseChart A e).IsPullback where
  mem_iff n z hz := mem_pairSub_toSSetPair.2 fun t ↦
    ⟨⟨_, (mk_mem_range_incl (prodSub A X) ((singularSimplex e (affineMap z.1 t)).1,
      (singularSimplex (X := TopCat.of F) z.2 t, (singularSimplex e (affineMap z.1 t)).2))).1
        (mem_pairSub_toSSetPair.1 hz t)⟩, rfl⟩
  injective n α f f' h := singularSimplex.injective (ContinuousMap.ext fun t ↦
    congrArg Prod.fst (eq_of_mk_eq (F := F × X) (singularSimplex e (affineMap α t)).1
      (DFunLike.congr_fun (congrArg singularSimplex h) t)))
  surjective n α ρ h := by
    let e' : C(TopSimplex n, MilnorJoin G × X) := (singularSimplex e).comp (affineMap α)
    let ρ' : C(TopSimplex n, Space G (F × X)) := singularSimplex ρ
    have h' (t : TopSimplex n) : induced (sndProj G F X) (ρ' t) = Quotient.mk _ (e' t) :=
      DFunLike.congr_fun (congrArg singularSimplex h) t
    have h₁ (z : Space G (F × X)) : proj G X (induced (sndProj G F X) z) = proj G (F × X) z :=
      Quotient.inductionOn z fun _ ↦ rfl
    obtain ⟨f, hf⟩ := exists_continuous_mk_eq (F := F × X) (ContinuousMap.fst.comp e') ρ'
      fun t ↦ (h₁ (ρ' t)).symm.trans (congrArg (proj G X) (h' t))
    refine ⟨singularSimplex.symm (ContinuousMap.fst.comp f), singularSimplex.injective
      (ContinuousMap.ext fun t ↦ (Eq.trans ?_ (hf t)))⟩
    have h₂ : (e' t).2 = (f t).2 := eq_of_mk_eq (F := X) (e' t).1
      ((h' t).symm.trans (congrArg (induced (sndProj G F X)) (hf t).symm))
    exact congrArg (fun x ↦ (Quotient.mk _ ((e' t).1, ((f t).1, x)) : Space G (F × X))) h₂

variable {k : Type} [CommRing k]

/-- **Change of the lift.** The classes for two lifts of a simplex of `X_G` to `EG × X` differ by
the operation of an element of `G`, which can be chosen as a translation of one vertex to the
other. -/
theorem exists_valueClass_baseChart_eq {p : ℕ}
    (e e' : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G × X))) _⦋p⦌)
    (h : (TopCat.toSSet.map (quotientHom G X)).app _ e =
      (TopCat.toSSet.map (quotientHom G X)).app _ e') :
    ∃ (g : G) (v : TopSimplex p), g • (singularSimplex e' v).2 = (singularSimplex e v).2 ∧
      ∀ {q n : ℕ} (hn : p + q = n) (x : filteredCochains (P := singularPair (prodSub A X)) k
        (TopCat.toSSet.map (baseProjHom G F X)) 1 p n),
        (baseChart A e').valueClass hn x =
          relPullback k (singularSmul A g) q ((baseChart A e).valueClass hn x) := by
  let a := singularSimplex e
  let a' := singularSimplex e'
  have hq (t : TopSimplex p) : (Quotient.mk _ (a t) : Space G X) = Quotient.mk _ (a' t) :=
    DFunLike.congr_fun (congrArg singularSimplex h) t
  obtain ⟨γ, hγ⟩ := exists_continuous_smul_eq (ContinuousMap.fst.comp a) (ContinuousMap.fst.comp a')
    fun t ↦ congrArg (proj G X) (hq t)
  have hγ' (t : TopSimplex p) : γ t • a t = a' t := by
    refine Prod.ext (hγ t) (eq_of_mk_eq (F := X) (a' t).1 ?_)
    refine Eq.trans ?_ (hq t)
    exact Quotient.sound ⟨γ t, Prod.ext (hγ t) rfl⟩
  have hγ'' (t : TopSimplex p) : γ t • (a t).2 = (a' t).2 := congrArg Prod.snd (hγ' t)
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic (TopSimplex p)).1 inferInstance
  refine ⟨(γ v)⁻¹, v, inv_smul_eq_iff.2 (hγ'' v).symm, fun {q n} hn x ↦ ?_⟩
  let H₁ : C(TopSimplex p × F, Space G (F × X)) :=
    (baseBorelMap a).comp ⟨fun z ↦ (z.1, (γ v)⁻¹ • z.2), by fun_prop⟩
  have h₁ := valueClass_singularChart_comp (S := pair (prodSub A X)) (g := baseProjHom G F X)
    (smulPairMap A (γ v)⁻¹) (H := baseBorelMap (F := F) a)
    (σ := (TopCat.toSSet.map (quotientHom G X)).app _ e) (fun _ _ ↦ rfl)
    (fun s a ↦ baseBorelMap_mem A _ s a.2) (H' := H₁) (fun _ _ ↦ rfl)
    (fun s a ↦ baseBorelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ congrArg
      (fun y ↦ baseBorelMap a (s, y)) (smulPairMap_fst_apply A _ y).symm) hn x
  refine Eq.trans ?_ h₁
  let K : C(TopSimplex p × (unitInterval × F), Space G (F × X)) :=
    (baseBorelMap a).comp ⟨fun z ↦ (z.1, (γ (H (z.2.1, z.1)))⁻¹ • z.2.2), by fun_prop⟩
  have h₂ (s : TopSimplex p) (y : F) : baseBorelMap a' (s, y) = K (s, 0, y) := by
    refine Quotient.sound ⟨γ s, Prod.ext (hγ s) (Prod.ext ?_ (hγ'' s))⟩
    change γ s • (γ (H (0, s)))⁻¹ • y = y
    rw [H.apply_zero, ContinuousMap.id_apply, smul_inv_smul]
  have h₃ (s : TopSimplex p) (y : F) : H₁ (s, y) = K (s, 1, y) :=
    congrArg (fun v ↦ baseBorelMap a (s, (γ v)⁻¹ • y)) (H.apply_one s).symm
  have h₄ := valueClass_singularChart_eq_of_homotopy (S := pair (prodSub A X))
    (g := baseProjHom G F X) (R := TopPair.ofSubset (X := TopCat.of F) (A : Set F))
    (H₀ := baseBorelMap (F := F) a')
    (σ := (TopCat.toSSet.map (quotientHom G X)).app _ e) (H₁ := H₁)
    (fun s _ ↦ (hq s).symm) (fun s a ↦ baseBorelMap_mem A _ s a.2) (fun _ _ ↦ rfl)
    (fun s a ↦ baseBorelMap_mem A _ s (A.smul_mem _ a.2)) K (fun _ _ ↦ rfl)
    (fun s _ a ↦ baseBorelMap_mem A _ s (A.smul_mem _ a.2)) (fun s y ↦ (h₂ s y).symm)
    (fun s y ↦ (h₃ s y).symm) hn x
  exact (SimplexChart.valueClass_congr rfl hn x).trans h₄

/-! ### The chart system over a path component -/

section Component

variable (x₀ : X)

/-- The elements `g` of `G` with `g X₀ = X₀` for the path component `X₀` of `x₀`. -/
def ComponentStabilizer (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
    (x₀ : X) : Type := {g : G // Joined x₀ (g • x₀)}

/-- The singular complex of `EG × X₀` for the path component `X₀` of `x₀`. -/
abbrev componentTotal (G : Type) [TopologicalSpace G] {X : Type} [TopologicalSpace X]
    (x₀ : X) : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (MilnorJoin G × pathComponent x₀))

/-- The inclusion of `EG × X₀` into `EG × X`. -/
def componentIncl (G : Type) [TopologicalSpace G] {X : Type} [TopologicalSpace X]
    (x₀ : X) : componentTotal G x₀ ⟶ TopCat.toSSet.obj (TopCat.of (MilnorJoin G × X)) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨fun z ↦ (z.1, z.2.1), by fun_prop⟩)

variable (k) in
/-- **The chart system over `X_G`**, for a `G`-space `X` covered by the translates of the path
component of `x₀`. -/
def baseChartSystem (hX : ∀ x : X, ∃ g : G, Joined x₀ (g • x)) :
    ChartSystem (P := singularPair (prodSub A X)) k (TopCat.toSSet.map (baseProjHom G F X))
      fun g : ComponentStabilizer G x₀ ↦ singularSmul A g.1 where
  total := componentTotal G x₀
  proj := componentIncl G x₀ ≫ TopCat.toSSet.map (quotientHom G X)
  surjective {p} σ := by
    obtain ⟨e, he⟩ := exists_lift ((proj G X).comp (singularSimplex σ))
    obtain ⟨f, hf⟩ := exists_continuous_mk_eq (F := X) e (singularSimplex σ) fun t ↦ (he t).symm
    obtain ⟨g, hg⟩ := hX (f default)
    have hmem (t : TopSimplex p) : g • f t ∈ pathComponent x₀ :=
      hg.trans (joined_smul g ((PathConnectedSpace.joined default t).map f.continuous))
    refine ⟨singularSimplex.symm ⟨fun t ↦ (g • e t, ⟨g • f t, hmem t⟩), by fun_prop⟩,
      singularSimplex.injective (ContinuousMap.ext fun t ↦ Eq.trans ?_ (hf t))⟩
    exact Quotient.sound ⟨g, rfl⟩
  chart e := baseChart A ((componentIncl G x₀).app _ e)
  isPullback e := isPullback_baseChart A _
  chart_map f e := by
    ext n z
    refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ ?_)
    have h := StdSimplex.map_map t (show n.unop ⟶ ⦋_⦌ from stdSimplex.objEquiv z.1) f
    exact congrArg (fun s ↦ (Quotient.mk _ ((singularSimplex e s).1,
      (TopCat.toSSetObjEquiv (TopCat.of F) n z.2 t, (singularSimplex e s).2.1)) :
        Space G (F × X))) h
  change e e' h := by
    obtain ⟨g, v, hv, hg⟩ := exists_valueClass_baseChart_eq (k := k) A _ _ h
    refine ⟨⟨g, ?_⟩, hg⟩
    have h₁ : Joined x₀ (singularSimplex e' v).2.1 := (singularSimplex e' v).2.2
    have h₂ : Joined x₀ (singularSimplex e v).2.1 := (singularSimplex e v).2.2
    refine h₂.trans (Joined.symm ?_)
    have h₃ := joined_smul g h₁
    rwa [show g • (singularSimplex e' v).2.1 = (singularSimplex e v).2.1 from hv] at h₃
  translate g e := by
    let z := singularSimplex e default
    have hz : Joined x₀ (g.1⁻¹ • z.2.1) := by
      have h₁ := joined_smul g.1⁻¹ (g.2.symm.trans z.2.2)
      rwa [inv_smul_smul] at h₁
    refine ⟨singularSimplex.symm (.const _ (g.1⁻¹ • z.1, ⟨g.1⁻¹ • z.2.1, hz⟩)), fun n f ↦
      singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)⟩
    have hs (s : TopSimplex 0) : singularSimplex e s = z :=
      congrArg (singularSimplex e) (Subsingleton.elim s default)
    have h₁ : (Quotient.mk _ (g.1⁻¹ • z.1, (singularSimplex (X := TopCat.of F) f t,
        g.1⁻¹ • z.2.1)) : Space G (F × X)) =
          Quotient.mk _ (z.1, (g.1 • singularSimplex (X := TopCat.of F) f t, z.2.1)) :=
      Quotient.sound ⟨g.1⁻¹, Prod.ext rfl (Prod.ext (inv_smul_smul _ _) rfl)⟩
    refine Eq.trans h₁ ?_
    exact congrArg₂ (fun (z : MilnorJoin G × pathComponent x₀) (y : F) ↦ (Quotient.mk _
      (z.1, (y, z.2.1)) : Space G (F × X))) (hs _).symm (smulPairMap_fst_apply A g.1 _).symm
  edge a b := by
    have := Lashof.contractible G
    have : PathConnectedSpace (pathComponent x₀) :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
    have : PathConnectedSpace (TopCat.of (MilnorJoin G × pathComponent x₀)) :=
      inferInstanceAs (PathConnectedSpace (MilnorJoin G × pathComponent x₀))
    exact exists_singular_edge a b

/-- The inclusion `y ↦ [e, (y, x)]` of the pair `(F, A)` as the fibre of `(F × X)_G → X_G`. -/
def baseFiberAt (e : MilnorJoin G) (x : X) :
    TopPair.ofSubset (X := TopCat.of F) (A : Set F) ⟶ pair (prodSub A X) :=
  TopPair.ofHom (Y := pair (prodSub A X))
    (TopCat.ofHom ⟨fun y ↦ Quotient.mk _ (e, (y, x)), continuous_quotient_mk'.comp (by fun_prop)⟩)
    (TopCat.ofHom ⟨fun y : A ↦ Quotient.mk _ (e, ⟨(y.1, x), y.2⟩),
      continuous_quotient_mk'.comp (by fun_prop)⟩) rfl

/-- The inclusion `y ↦ [e, (y, x)]` is the one of a chart. -/
theorem exists_isFibre_baseFiberAt (hX : ∀ x : X, ∃ g : G, Joined x₀ (g • x)) (e : MilnorJoin G) :
    ∃ e₀, (baseChartSystem A k x₀ hX).IsFibre e₀
      (TopPair.toSSetPair.map (baseFiberAt A e x₀)) := by
  let e₀ : (componentTotal G x₀) _⦋0⦌ :=
    singularSimplex.symm (.const _ (e, ⟨x₀, Joined.refl x₀⟩))
  exact ⟨e₀, fun _ _ ↦ singularSimplex.injective (ContinuousMap.ext fun _ ↦ rfl)⟩

end Component

end TopComb.JoinBorel
