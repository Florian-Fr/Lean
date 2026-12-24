module

public import TopComb.Cohomology.BorelLerayHirsch
public import TopComb.Cohomology.BorelVectorBundle
public import TopComb.RelativeLerayHirsch.LocalProduct

/-!
# The Leray–Hirsch theorem for pairs over the Borel construction

Let `G` be a discrete group, `F` and `X` two `G`-spaces, `A ⊆ F` an invariant subset and `k` a
field. The projection `(F × X)_G → X_G` is a fibre bundle with fibre pair `(F, A)`: over an open
subset of the domain of a local section `b ↦ (e(b), x(b))` of the covering `EG × X → X_G` it is the
product `(b, f) ↦ [e(b), (f, x(b))]` (`TopComb.borelPairChart`). The relative Leray–Hirsch theorem
for local products therefore gives `TopComb.bijective_pairLerayHirsch_borel`: classes
`c p i ∈ Hᵖ_G(F × X, A × X; k)` that restrict to a basis of `Hᵖ(F, A; k)` along all fibre inclusions
`f ↦ [e, (f, x)]` induce an isomorphism `∏_{p + q = m} ∏_i H^q_G(X; k) ≅ Hᵐ_G(F × X, A × X; k)`,
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.(1.14), p. 181, for pairs and over
`X_G` in place of `BG`. The case of the bundle `(F_G, A_G) → BG` is
`TopComb.bijective_pairLerayHirsch_borelBaseProj`.

For a complex representation `V` the class `t` of a Thom class of `EG ×_G (V × X) → X_G` restricts
to a generator of `H^{2d}(V, V ∖ 0; k)` on every fibre, and the other groups `Hᵖ(V, V ∖ 0; k)`
vanish. So one class satisfies the hypothesis, and the theorem is the Thom isomorphism
`H^q_G(X; k) ≅ H^{q+2d}_G(V × X, V₀ × X; k)`, III.(1.10)
(`TopComb.bijective_borelThom_of_lerayHirsch`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Module TauCeti AlgebraicTopology TopCat

namespace TopComb

/-- The Leray–Hirsch map of a pair `P` is bijective if that of the pair of its ambient space and the
range of its embedding is. -/
theorem bijective_pairLerayHirsch_of_ofSubsetRange {k : Type} [Field k] {ι : ℕ → Type}
    [∀ p, Fintype (ι p)] (P : TopPair.{0}) {Y : TopCat.{0}} (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (h : Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (TopPair.ofSubset (range P.map)) g
      (fun p i ↦ TopPair.singularCohomologyMap (TopPair.isoOfSubsetRange P).inv p (c p i)) m)) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) P g c m) := by
  have hcc : (fun p i ↦ TopPair.singularCohomologyMap (TopPair.isoOfSubsetRange P).hom p
      (TopPair.singularCohomologyMap (TopPair.isoOfSubsetRange P).inv p (c p i))) = c :=
    funext fun p ↦ funext fun i ↦ by
      rw [← TopPair.singularCohomologyMap_comp_apply, Iso.hom_inv_id,
        TopPair.singularCohomologyMap_id]
      rfl
  have h₂ := (bijective_pairLerayHirsch_iff_of_isIso (M := ModuleCat.of k k)
    (TopPair.isoOfSubsetRange P).hom (g := g) (g' := g) (𝟙 Y) (by
      rw [TopPair.isoOfSubsetRange_hom_fst]
      exact (Category.id_comp g).trans (Category.comp_id g).symm) _ m).2 h
  rwa [hcc] at h₂

section General

variable {G F X : Type} [Group G] [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

variable (G F X) in
/-- The projection `F × X → X`, a `G`-map. -/
def borelSndProj : EquivariantMap G (F × X) X where
  toFun := Prod.snd
  continuous_toFun := continuous_snd
  map_smul' _ _ := rfl

/-- The fibre inclusion `f ↦ [e, (f, x)]` of `(F × X)_G → X_G` over `[e, x]`. -/
def borelFiberAt (e : universalGSpace G) (x : X) : C(F, borelSpace G (F × X)) :=
  ⟨fun f ↦ borelMk G e (f, x), continuous_quotient_mk'.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩

section Chart

local notation "hq" => isQuotientCoveringMap_borelMk G X

/-- The local section `b ↦ (e(b), x(b))` of the covering `EG × X → X_G` through `i`. -/
abbrev borelSection (i : universalGSpace G × X) :
    OpenPartialHomeomorph (borelSpace G X) (universalGSpace G × X) :=
  (hq).isLocalHomeomorph.localInverseAt i

variable (F) in
/-- The product chart `(b, f) ↦ [e(b), (f, x(b))]` for the local section `b ↦ (e(b), x(b))` of the
covering `EG × X → X_G` through `i`. -/
def borelPairChartFun (i : universalGSpace G × X) {T : Set (borelSpace G X)}
    (hT : T ⊆ (borelSection i).source) (z : T × F) :
    ↥(borelMap (borelSndProj G F X) ⁻¹' T) :=
  ⟨borelMk G (borelSection i z.1).1
    (z.2, (borelSection i z.1).2), by
    have h := (hq).isLocalHomeomorph.apply_localInverseAt_of_mem (hT z.1.2)
    rw [mem_preimage, borelMap_mk]
    exact h.symm ▸ z.1.2⟩

variable (i : universalGSpace G × X) {T : Set (borelSpace G X)}

omit [MulAction G F] [ContinuousConstSMul G F] in
theorem isOpenEmbedding_borelPairChartFun_lift (hT : T ⊆ (borelSection i).source) (hTo : IsOpen T) :
    IsOpenEmbedding fun z : T × F ↦ ((borelSection i z.1).1,
      (z.2, (borelSection i z.1).2)) := by
  have h₁ : IsOpenEmbedding (fun b : T ↦ borelSection i b) :=
    (borelSection i).isOpenEmbedding_restrict.comp (f := inclusion hT)
      (IsOpenEmbedding.inclusion hT (hTo.preimage continuous_subtype_val))
  let e : (universalGSpace G × X) × F ≃ₜ universalGSpace G × (F × X) :=
    (Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm X F))
  exact e.isOpenEmbedding.comp (h₁.prodMap IsOpenEmbedding.id)

omit [ContinuousConstSMul G F] in
theorem bijective_borelPairChartFun (hT : T ⊆ (borelSection i).source) :
    Function.Bijective (borelPairChartFun F i hT) := by
  refine ⟨fun z z' hz ↦ ?_, fun y ↦ ?_⟩
  · have hb : z.1 = z'.1 := by
      have h := congrArg (fun y ↦ borelMap (borelSndProj G F X) (Subtype.val y)) hz
      have h₁ := (hq).isLocalHomeomorph.apply_localInverseAt_of_mem (hT z.1.2)
      have h₂ := (hq).isLocalHomeomorph.apply_localInverseAt_of_mem (hT z'.1.2)
      simp only [borelPairChartFun, borelMap_mk] at h
      exact Subtype.ext (h₁.symm.trans (Eq.trans h h₂))
    obtain ⟨b, f⟩ := z
    obtain ⟨b', f'⟩ := z'
    obtain rfl : b = b' := hb
    obtain ⟨g, hg₁, hg₂⟩ := borelMk_eq_borelMk_iff.1 (congrArg Subtype.val hz)
    have hg₃ : g • (borelSection i b).2 =
        (borelSection i b).2 := congrArg Prod.snd hg₂
    have hg : g = 1 := by
      have h₁ := (hq).deckChange_self_smul (borelSection i b) g
      have h₂ := (hq).deckChange_self_smul (borelSection i b) 1
      have h₃ : g • (borelSection i b) =
        borelSection i b := Prod.ext hg₁ hg₃
      rw [h₃] at h₁
      rw [one_smul] at h₂
      exact h₁.symm.trans h₂
    have hf : g • f' = f := congrArg Prod.fst hg₂
    rw [hg, one_smul] at hf
    rw [hf]
  · obtain ⟨y, hy⟩ := y
    obtain ⟨⟨e, f, x⟩, rfl⟩ := borelMk_surjective y
    have hy' : borelMk G e x ∈ T := by rwa [mem_preimage, borelMap_mk] at hy
    have h := (hq).isLocalHomeomorph.apply_localInverseAt_of_mem (hT hy')
    obtain ⟨g, hg₁, hg₂⟩ := borelMk_eq_borelMk_iff.1 h
    refine ⟨(⟨_, hy'⟩, g • f), Subtype.ext ?_⟩
    refine borelMk_eq_borelMk_iff.2 ⟨g, hg₁, Prod.ext rfl hg₂⟩

/-- The product chart as a homeomorphism. -/
def borelPairChartHomeomorph (hT : T ⊆ (borelSection i).source) (hTo : IsOpen T) :
    T × F ≃ₜ ↥(borelMap (borelSndProj G F X) ⁻¹' T) :=
  (Equiv.ofBijective _ (bijective_borelPairChartFun (F := F) i hT)).toHomeomorphOfContinuousOpen
    (((isOpenQuotientMap_borelMk (G := G) (Y := F × X)).continuous.comp
      (isOpenEmbedding_borelPairChartFun_lift (F := F) i hT hTo).continuous).subtype_mk _)
    (((isOpenQuotientMap_borelMk (G := G) (Y := F × X)).isOpenMap.comp
      (isOpenEmbedding_borelPairChartFun_lift (F := F) i hT hTo).isOpenMap).codRestrict _)

variable {A : Set F} (B : SubMulAction G (F × X)) (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A)

omit [ContinuousConstSMul G F] [ContinuousConstSMul G X] in
include hB in
theorem borelMk_mem_range_iff (e : universalGSpace G) (f : F) (x : X) :
    borelMk G e (f, x) ∈ range (borelMap (Volovikov.subMulActionIncl B)) ↔ f ∈ A := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨e', y⟩, rfl⟩ := borelMk_surjective z
    rw [borelMap_mk] at hz
    obtain ⟨g, -, hg⟩ := borelMk_eq_borelMk_iff.1 hz
    have h : g⁻¹ • (g • (f, x)) ∈ B := B.smul_mem g⁻¹ (by
      rw [show g • (f, x) = (y : F × X) from hg]
      exact y.2)
    rw [inv_smul_smul] at h
    exact (hB f x).1 h
  · exact fun hf ↦ ⟨borelMk G e ⟨(f, x), (hB f x).2 hf⟩, by rw [borelMap_mk]; rfl⟩

/-- **The product charts of the pair `((F × X)_G, (A × X)_G)` over `X_G`.** -/
def borelPairChart (hT : T ⊆ (borelSection i).source) (hTo : IsOpen T) :
    PairChart (F := TopCat.of F) A (E := TopCat.of (borelSpace G (F × X)))
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X)))
      (range (borelMap (Volovikov.subMulActionIncl B))) T where
  base := TopCat.of T
  total := borelPairChartHomeomorph i hT hTo
  baseHomeo := Homeomorph.refl T
  mem_iff z := borelMk_mem_range_iff B hB (borelSection i z.1).1 z.2
    (borelSection i z.1).2
  proj z := (borelMap_mk (borelSndProj G F X) (borelSection i z.1).1
    (z.2, (borelSection i z.1).2)).trans
    ((hq).isLocalHomeomorph.apply_localInverseAt_of_mem (hT z.1.2))

end Chart

section Main

variable {A : Set F} (B : SubMulAction G (F × X)) (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A)

/-- The fibre inclusion `(F, A) → ((F × X)_G, (A × X)_G)`, `f ↦ [e, (f, x)]`, over `[e, x]`. The
invariant subset `A × X` of `F × X` is denoted by `B`. -/
def borelPairFiber (e : universalGSpace G) (x : X) :
    TopPair.ofSubset (X := TopCat.of F) A ⟶ borelPair B :=
  TopPair.ofHom (ofHom (borelFiberAt e x))
    (ofHom ⟨fun f ↦ borelMk G e (⟨(f.1, x), (hB f.1 x).2 f.2⟩ : B),
      (isOpenQuotientMap_borelMk (G := G) (Y := B)).continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))⟩)
    (TopCat.ext fun _ ↦ borelMap_mk _ _ _)

variable {k : Type} [Field k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **The Leray–Hirsch theorem for a pair `(F, A)` over the Borel construction `X_G`.** Let `G` be a
discrete group, `F` and `X` two `G`-spaces, `A ⊆ F` invariant, `B = A × X`, and `k` a field. Let
`c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely many classes in every degree whose restrictions along
every fibre inclusion `f ↦ [e, (f, x)]` form a basis of `Hᵖ(F, A; k)`. Then
`∏_{p + q = m} ∏_i H^q_G(X; k) → Hᵐ_G(F × X, A × X; k)`, `(a_{p,q,i}) ↦ ∑ pr^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree `m`. -/
theorem bijective_pairLerayHirsch_borel
    (c : ∀ p, ι p → (borelPair B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (e : universalGSpace G) (x : X) (p : ℕ),
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair B)
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) c m) := by
  let Z : Set (TopCat.of (borelSpace G (F × X))) := range (borelMap (Volovikov.subMulActionIncl B))
  let φ : borelPair B ≅ TopPair.ofSubset Z := TopPair.isoOfSubsetRange (borelPair B)
  let c' : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap φ.inv p (c p i)
  refine bijective_pairLerayHirsch_of_ofSubsetRange (borelPair B) _ c m ?_
  exact bijective_pairLerayHirsch_of_localProduct (F := TopCat.of F) (A := A)
    (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) Z c'
    (V := fun i : universalGSpace G × X ↦ (borelSection i).source)
    (fun i ↦ OpenPartialHomeomorph.open_source _)
    (eq_univ_of_forall fun b ↦ mem_iUnion.2 ⟨borelIdx b, mem_source_borelIdx b⟩)
    (fun T hTo ⟨i, hT⟩ ↦ ⟨borelPairChart i B hB hT hTo, fun x p ↦ by
      have hx : (borelPairChart i B hB hT hTo).fiber x ≫ φ.inv =
          borelPairFiber B hB (borelSection i x.1).1 (borelSection i x.1).2 :=
        TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
          rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
          exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
            (TopPair.ofSubsetMap_fst_apply _ _ f))
      have h₁ : (fun j ↦ TopPair.singularCohomologyMap
          ((borelPairChart i B hB hT hTo).fiber x) p (c' p j)) = _ := funext fun j ↦ by
        rw [← TopPair.singularCohomologyMap_comp_apply, hx]
      rw [h₁]
      exact hc _ _ p⟩) m

/-- Two fibre inclusions over points of `X` joined by a path induce the same map in cohomology. -/
theorem singularCohomologyMap_borelPairFiber_eq (e e' : universalGSpace G) {x x' : X}
    (γ : Path x x') (p : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (borelPairFiber B hB e x) p =
      TopPair.singularCohomologyMap (borelPairFiber B hB e' x') p := by
  have hpc : PathConnectedSpace (universalGSpace G) := inferInstance
  let δ : Path e e' := (PathConnectedSpace.joined _ _).somePath
  have hq (Y : Type) [TopologicalSpace Y] [MulAction G Y] :
      Continuous fun p : universalGSpace G × Y ↦ borelMk G p.1 p.2 := continuous_quotient_mk'
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (borelPairFiber B hB e x))
      (TopPair.Hom.fst (borelPairFiber B hB e' x')) :=
    { toFun := fun z : unitInterval × F ↦ borelMk G (δ z.1) (z.2, γ z.1)
      continuous_toFun := (hq (F × X)).comp
        (f := fun z : unitInterval × F ↦ (δ z.1, (z.2, γ z.1))) (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (borelPairFiber B hB e x))
      (TopPair.Hom.snd (borelPairFiber B hB e' x')) :=
    { toFun := fun z : unitInterval × A ↦
        borelMk G (δ z.1) (⟨(z.2.1, γ z.1), (hB _ _).2 z.2.2⟩ : B)
      continuous_toFun := (hq B).comp (f := fun z : unitInterval × A ↦
        (δ z.1, (⟨(z.2.1, γ z.1), (hB _ _).2 z.2.2⟩ : B))) (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  have hw (t : unitInterval) (a : A) : H₁ (t, a.1) = borelMap (Volovikov.subMulActionIncl B)
      (H₂ (t, a)) :=
    (borelMap_mk (Volovikov.subMulActionIncl B) (δ t) ⟨(a.1, γ t), (hB _ _).2 a.2⟩).symm
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun z ↦ by
    let z' : A × TopCat.I := z
    exact hw (I.homeomorph z'.2) z'.1⟩ _ _ _ p

/-- **The Leray–Hirsch theorem for a pair over `X_G`, `X` path connected**: it suffices that the
classes restrict to a basis of `H^*(F, A; k)` on one fibre. For a point `X` this is the statement
for the bundle `F_G → BG`. -/
theorem bijective_pairLerayHirsch_borel_of_pathConnectedSpace [PathConnectedSpace X]
    (c : ∀ p, ι p → (borelPair B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G) (x : X)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair B)
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) c m) :=
  bijective_pairLerayHirsch_borel B hB c (fun e' x' p ↦ by
    rw [singularCohomologyMap_borelPairFiber_eq B hB e' e (PathConnectedSpace.somePath x' x) p]
    exact hc p) m

end Main

/-! ### Pairs over the classifying space -/

section Classifying

variable (A : SubMulAction G F) {k : Type} [Field k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- The fibre inclusion `(F, A) → (F_G, A_G)`, `f ↦ [e, f]`. -/
def borelPairFiberInclAt (e : universalGSpace G) :
    TopPair.ofSubset (X := TopCat.of F) (A : Set F) ⟶ borelPair A :=
  TopPair.ofHom (ofHom (borelFiberInclAt e)) (ofHom (borelFiberInclAt (X := A) e))
    (TopCat.ext fun _ ↦ borelMap_mk _ _ _)

/-- All fibre inclusions of `(F_G, A_G) → BG` induce the same map in cohomology. -/
theorem singularCohomologyMap_borelPairFiberInclAt_eq (e e' : universalGSpace G) (p : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (borelPairFiberInclAt A e) p =
      TopPair.singularCohomologyMap (borelPairFiberInclAt A e') p := by
  have hpc : PathConnectedSpace (universalGSpace G) := inferInstance
  let δ : Path e e' := (PathConnectedSpace.joined _ _).somePath
  have hq (Y : Type) [TopologicalSpace Y] [MulAction G Y] :
      Continuous fun p : universalGSpace G × Y ↦ borelMk G p.1 p.2 := continuous_quotient_mk'
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (borelPairFiberInclAt A e))
      (TopPair.Hom.fst (borelPairFiberInclAt A e')) :=
    { toFun := fun z : unitInterval × F ↦ borelMk G (δ z.1) z.2
      continuous_toFun := (hq F).comp
        (f := fun z : unitInterval × F ↦ (δ z.1, z.2)) (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (borelPairFiberInclAt A e))
      (TopPair.Hom.snd (borelPairFiberInclAt A e')) :=
    { toFun := fun z : unitInterval × A ↦ borelMk G (δ z.1) z.2
      continuous_toFun := (hq A).comp
        (f := fun z : unitInterval × A ↦ (δ z.1, z.2)) (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  have hw (t : unitInterval) (a : A) : H₁ (t, a.1) = borelMap (Volovikov.subMulActionIncl A)
      (H₂ (t, a)) := (borelMap_mk (Volovikov.subMulActionIncl A) (δ t) a).symm
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun z ↦ by
    let z' : A × TopCat.I := z
    exact hw (I.homeomorph z'.2) z'.1⟩ _ _ _ p

omit [ContinuousConstSMul G F] in
theorem borelMk_mem_range_subMulActionIncl_iff (e : universalGSpace G) (f : F) :
    borelMk G e f ∈ range (borelMap (Volovikov.subMulActionIncl A)) ↔ f ∈ A := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨e', y⟩, rfl⟩ := borelMk_surjective z
    rw [borelMap_mk] at hz
    obtain ⟨g, -, hg⟩ := borelMk_eq_borelMk_iff.1 hz
    have h : g⁻¹ • (g • f) ∈ A := A.smul_mem g⁻¹ (by
      rw [show g • f = (y : F) from hg]
      exact y.2)
    rwa [inv_smul_smul] at h
  · exact fun hf ↦ ⟨borelMk G e ⟨f, hf⟩, by rw [borelMap_mk]; rfl⟩

/-- **The Leray–Hirsch theorem for a pair `(F, A)` over `BG`, field coefficients.** Let `G` be a
discrete group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a field, and let
`c p i ∈ Hᵖ_G(F, A; k)` be finitely many classes in every degree whose restrictions to the fibre
pair `(F, A)`, `f ↦ [e, f]`, form a basis of `Hᵖ(F, A; k)`. Then
`∏_{p + q = m} ∏_i H^q(BG; k) → Hᵐ_G(F, A; k)`, `(a_{p,q,i}) ↦ ∑ p_F^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree `m`. -/
theorem bijective_pairLerayHirsch_borelBaseProj
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F)) c m) := by
  choose W hWo hWe hWd using exists_isOpen_sheet (G := G)
  let Z : Set (TopCat.of (borelSpace G F)) := range (borelMap (Volovikov.subMulActionIncl A))
  let φ : borelPair A ≅ TopPair.ofSubset Z := TopPair.isoOfSubsetRange (borelPair A)
  let c' : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap φ.inv p (c p i)
  refine bijective_pairLerayHirsch_of_ofSubsetRange (borelPair A) _ c m ?_
  refine bijective_pairLerayHirsch_of_localProduct (F := TopCat.of F) (A := (A : Set F))
    (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F))
    Z c'
    (V := fun e ↦ classifyingSpaceProj G '' W e) (fun e ↦
      (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap _ (hWo e))
    (eq_univ_of_forall fun b ↦ ?_) (fun S hSo hSV ↦ ?_) m
  · obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b
    exact mem_iUnion.2 ⟨e, e, hWe e, rfl⟩
  · obtain ⟨e₁, hS⟩ := hSV
    let C : PairChart (F := TopCat.of F) (A : Set F) (E := TopCat.of (borelSpace G F))
        (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F))
        Z S :=
      { base := TopCat.of ↥(W e₁ ∩ classifyingSpaceProj G ⁻¹' S)
        total := borelChartHomeomorph (hWd e₁) (hWo e₁) hSo hS
        baseHomeo := borelChartBaseHomeomorph (hWd e₁) (hWo e₁) hSo hS
        mem_iff := fun z ↦ borelMk_mem_range_subMulActionIncl_iff A z.1.1 z.2
        proj := fun z ↦ borelBaseProj_mk z.1.1 z.2 }
    refine ⟨C, fun x p ↦ ?_⟩
    have hx : C.fiber x ≫ φ.inv =
        borelPairFiberInclAt A x.1 :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
        rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
        exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
          (TopPair.ofSubsetMap_fst_apply _ _ f))
    have h₁ : (fun j ↦ TopPair.singularCohomologyMap (C.fiber x) p (c' p j)) = _ :=
      funext fun j ↦ by rw [← TopPair.singularCohomologyMap_comp_apply, hx,
        singularCohomologyMap_borelPairFiberInclAt_eq A x.1 e p]
    exact h₁ ▸ hc p

end Classifying

end General

/-! ### One class -/

section OneClass

variable {k : Type} [Field k] {r : ℕ}

/-- The family of classes that consists of one class in degree `r`. -/
def oneClass {P : TopPair.{0}} (t : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)
    (p : ℕ) (h : PLift (p = r)) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
  h.down.symm ▸ t

theorem singularCohomologyMap_oneClass {P Q : TopPair.{0}} (φ : P ⟶ Q)
    (t : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r) (p : ℕ)
    (h : PLift (p = r)) :
    TopPair.singularCohomologyMap φ p (oneClass t p h) =
      oneClass (TopPair.singularCohomologyMap φ r t) p h := by
  obtain ⟨rfl⟩ := h
  rfl

/-- If the Leray–Hirsch map of the single class `t ∈ Hʳ(P; k)` is bijective in degree `m`, then so
is `H^q(Y; k) → Hᵐ(P; k)`, `a ↦ g^*a ⌣ t`, for `q + r = m`. -/
theorem bijective_pullbackCup_of_oneClass {P : TopPair.{0}} {Y : TopCat.{0}} (g : P.fst ⟶ Y)
    (t : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r) (q m : ℕ) (h : q + r = m)
    (hb : Function.Bijective (pairLerayHirsch (ModuleCat.of k k) P g (oneClass t) m)) :
    Function.Bijective (P.pullbackCup (ModuleCat.of k k) g r q m h t) := by
  let j₀ : LHIndex (fun p ↦ PLift (p = r)) m := ⟨⟨(r, q), by rw [add_comm]; exact h⟩, ⟨rfl⟩⟩
  have hj (j : LHIndex (fun p ↦ PLift (p = r)) m) : j = j₀ := by
    obtain ⟨⟨⟨p, q'⟩, h'⟩, ⟨h''⟩⟩ := j
    obtain rfl : p = r := h''
    obtain rfl : q' = q := by simp only at h'; omega
    rfl
  let u : Unique (LHIndex (fun p ↦ PLift (p = r)) m) := ⟨⟨j₀⟩, hj⟩
  have hs : Function.Bijective fun a : LHSource (ModuleCat.of k k)
      (ι := fun p ↦ PLift (p = r)) Y m ↦ a j₀ :=
    (Equiv.piUnique fun j : LHIndex (fun p ↦ PLift (p = r)) m ↦
      Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j.1.1.2).bijective
  refine (Function.Bijective.of_comp_iff _ hs).1 ?_
  convert hb using 1
  funext a
  rw [pairLerayHirsch_apply, Fintype.sum_unique]
  rfl

/-- A generator of `Hʳ(V, V ∖ 0; k)`, `r = dim V`, is a basis of `H^*(V, V ∖ 0; k)`. -/
theorem basis_oneClass_complZero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (u : (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V)) (hu : Submodule.span k {u} = ⊤) (p : ℕ) :
    LinearIndependent k (oneClass u p) ∧ ⊤ ≤ Submodule.span k (range (oneClass u p)) := by
  rcases eq_or_ne p (finrank ℝ V) with rfl | hp
  · let e := singularCohomologyComplSingletonFinrankEquivSelf (k := k) (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V))
    have hne : u ≠ 0 := fun h ↦ by
      rw [h, Submodule.span_zero_singleton] at hu
      have h₁ : e.symm (1 : k) ∈ (⊥ : Submodule k _) := hu ▸ Submodule.mem_top
      rw [Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h₁
      exact one_ne_zero h₁
    refine ⟨LinearIndependent.of_subsingleton ⟨rfl⟩ hne, ?_⟩
    rw [← hu]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨⟨rfl⟩, rfl⟩
  · have hZ := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_complSingleton_of_ne (k := k) (ModuleCat.of k k)
        (ModuleCat.of k k) (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl hp)
    have : IsEmpty (PLift (p = finrank ℝ V)) := ⟨fun h ↦ hp h.down⟩
    refine ⟨linearIndependent_empty_type, fun y _ ↦ ?_⟩
    rw [hZ.elim y 0]
    exact zero_mem _

end OneClass

/-! ### The Thom isomorphism -/

section Thom

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul borelCoreReal

omit [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] in
theorem ofSubsetIso_hom_fst_apply {X Y : TopCat.{0}} {B : Set X} {B' : Set Y} (e : X ≃ₜ Y)
    (h : ∀ x, x ∈ B ↔ e x ∈ B') (x : X) :
    TopPair.Hom.fst (TopPair.ofSubsetIso e h).hom x = e x := by
  rw [TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply _ _ x

/-- The inclusion of the fibre pair `(V, V ∖ 0)` of `(V × X)_G → X_G` over `[e, x]`, followed by the
isomorphism with the Thom pair, is a linear automorphism of `V` followed by the inclusion of the
fibre of the vector bundle. -/
theorem exists_iso_borelPairFiber (e : universalGSpace G) (x : X) :
    ∃ ψ : TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V) ≅
        TopPair.ofSubset (X := TopCat.of ((borelCore G X V).Fiber (borelMk G e x))) {0}ᶜ,
      borelPairFiber (A := ({0}ᶜ : Set V)) (borelNonzero G X V) (fun _ _ ↦ Iff.rfl) e x ≫
          (borelThomPairIso G X V).hom =
        ψ.hom ≫ fiberThomPairMap V (borelCore G X V).Fiber (borelMk G e x) := by
  let g : G := (isQuotientCoveringMap_borelMk G X).deckChange (e, x) (borelIdx (borelMk G e x))
    (borelMk G e x)
  have hg (v : V) : v ∈ ({0}ᶜ : Set V) ↔ g • v ∈ ({0}ᶜ : Set V) := (smul_ne_zero_iff_ne g).symm
  refine ⟨TopPair.ofSubsetIso (X := TopCat.of V)
    (Y := TopCat.of ((borelCore G X V).Fiber (borelMk G e x))) (Homeomorph.smul g) hg, ?_⟩
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact ((fiberThomPairMap_fst_apply V (borelCore G X V).Fiber (borelMk G e x) _).trans
    (congrArg (Bundle.TotalSpace.mk (borelMk G e x))
      (ofSubsetIso_hom_fst_apply (X := TopCat.of V)
        (Y := TopCat.of ((borelCore G X V).Fiber (borelMk G e x))) (Homeomorph.smul g) hg v))).symm

/-- The restriction `Hⁿ_G(V × X, V₀ × X; k) → Hⁿ(V, V₀; k)` along the fibre inclusion
`v ↦ [e, (v, x)]`. -/
def borelThomRestrict (k : Type) [Field k] (e : universalGSpace G) (x : X) (n : ℕ) :
    (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ⟶
      (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) n :=
  TopPair.singularCohomologyMap
    (borelPairFiber (A := ({0}ᶜ : Set V)) (borelNonzero G X V) (fun _ _ ↦ Iff.rfl) e x) n

/-- The class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, of a Thom class of the vector bundle
`EG ×_G (V × X) → X_G` restricts to a generator of `Hʳ(V, V₀; k)` on every fibre. -/
theorem span_borelPairFiber_thomClass (k : Type) [Field k]
    {u : (thomPair V (borelCore G X V).Fiber).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V)} (hu : IsThomClass V (borelCore G X V).Fiber u)
    (e : universalGSpace G) (x : X) :
    let t := TopPair.singularCohomologyMap (borelThomPairIso G X V).hom (finrank ℝ V) u
    Submodule.span k {borelThomRestrict k e x (finrank ℝ V) t} = ⊤ := by
  intro t
  obtain ⟨ψ, hψ⟩ := exists_iso_borelPairFiber (G := G) (X := X) (V := V) e x
  have h₁ := (isThomClass_iff.1 hu).2 (borelMk G e x)
  set v := TopPair.singularCohomologyMap
    (fiberThomPairMap V (borelCore G X V).Fiber (borelMk G e x)) (finrank ℝ V) u
  let ε : (TopPair.ofSubset (X := TopCat.of ((borelCore G X V).Fiber (borelMk G e x)))
      {0}ᶜ).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (finrank ℝ V) ≃ₗ[k]
      (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) (finrank ℝ V) :=
    ((TopPair.singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k k)
      (finrank ℝ V)).mapIso ψ.op).toLinearEquiv
  have h₂ := (Submodule.map_eq_top_iff (e := ε)).2 h₁
  rw [← Submodule.span_image_linearEquiv ε, image_singleton] at h₂
  simp only [t]
  rw [borelThomRestrict, ← TopPair.singularCohomologyMap_comp_apply, hψ,
    TopPair.singularCohomologyMap_comp_apply]
  exact h₂

/-- **The Thom isomorphism as a case of the Leray–Hirsch theorem for pairs.** Let `V` be a complex
representation of the discrete group `G`, `X` a `G`-space, `k` a field and
`t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, a class that restricts to a generator of `Hʳ(V, V₀; k)`
on every fibre. Since `Hᵖ(V, V₀; k) = 0` for `p ≠ r`, the class `t` alone restricts to a basis of
`H^*(V, V₀; k)`, and the Leray–Hirsch map is `H^q_G(X; k) → H^{q+r}_G(V × X, V₀ × X; k)`,
`a ↦ pr^*a ⌣ t`. So this map is bijective in every degree. -/
theorem bijective_borelThom_of_lerayHirsch (k : Type) [Field k]
    (t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V))
    (ht : ∀ (e : universalGSpace G) (x : X),
      Submodule.span k {borelThomRestrict k e x (finrank ℝ V) t} = ⊤) (q m : ℕ)
    (h : q + finrank ℝ V = m) :
    Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup (ModuleCat.of k k)
      (TopCat.ofHom (borelMap (borelVecProj G X V))) _ q m h t) := by
  refine bijective_pullbackCup_of_oneClass _ _ q m h ?_
  refine bijective_pairLerayHirsch_borel (A := ({0}ᶜ : Set V)) (borelNonzero G X V)
    (fun _ _ ↦ Iff.rfl) _ (fun e x p ↦ ?_) m
  have h₃ : (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber (A := ({0}ᶜ : Set V))
      (borelNonzero G X V) (fun _ _ ↦ Iff.rfl) e x) p (oneClass t p i)) =
      oneClass (borelThomRestrict k e x (finrank ℝ V) t) p :=
    funext fun i ↦ singularCohomologyMap_oneClass _ _ p i
  rw [h₃]
  exact basis_oneClass_complZero _ (ht e x) p

end Thom

end TopComb
