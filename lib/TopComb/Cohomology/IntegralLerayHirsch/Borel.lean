module

public import TopComb.Cohomology.IntegralLerayHirsch.LocalProduct
public import TopComb.Cohomology.IntegralLerayHirsch.Numeration

/-!
# The Leray–Hirsch theorem and the Thom isomorphism over the Borel construction, integral form

Let `k` be a principal ideal domain, `G` a discrete group, `F` a `G`-space and `A ⊆ F` an invariant
subset such that `H_*(F, A; k)` is finitely generated in every degree.

* `TopComb.IntegralLerayHirsch.bijective_borelBaseProj`: classes `c p i ∈ Hᵖ_G(F, A; k)` that
  restrict to a basis of `H^*(F, A; k)` on the fibre induce an isomorphism
  `∏_{p + q = m} ∏_i H^q(BG; k) ≅ Hᵐ_G(F, A; k)`.
* `TopComb.IntegralLerayHirsch.bijective_borel`: the same for `(F × X, A × X)_G → X_G`.
* `TopComb.IntegralLerayHirsch.bijective_borelThom`: the Thom isomorphism
  `H^q_G(X; k) ≅ H^{q+r}_G(V × X, V₀ × X; k)` of a complex representation `V` as the case of one
  class.

The function on `BG` from `TopComb.exists_classifyingSpace_numeration` passes from the local
products to the whole base; no finiteness of the cohomology of the base is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Set Module TauCeti AlgebraicTopology TopCat

namespace TopComb.IntegralLerayHirsch

open BorelDimension

section Transport

variable {k : Type} [CommRing k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- The Leray–Hirsch map of a pair `P` is bijective if that of the pair of its ambient space and the
range of its embedding is. -/
theorem bijective_of_ofSubsetRange (P : TopPair.{0}) {Y : TopCat.{0}} (g : P.fst ⟶ Y)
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

end Transport

variable {G F X : Type} [Group G] [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] {ι : ℕ → Type}
  [∀ p, Fintype (ι p)]

omit [IsDomain k] [IsPrincipalIdealRing k] in
/-- All fibre inclusions of `(F_G, A_G) → BG` induce the same map in cohomology. -/
theorem singularCohomologyMap_fiber_eq (A : SubMulAction G F) (e e' : universalGSpace G) (p : ℕ) :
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

/-- **The Leray–Hirsch theorem for a pair `(F, A)` over `BG`, coefficients in a principal ideal
domain.** Let `G` be a discrete group, `F` a `G`-space and `A ⊆ F` an invariant subset such that
`H_*(F, A; k)` is finitely generated in every degree. Let `c p i ∈ Hᵖ_G(F, A; k)` be finitely many
classes in every degree whose restrictions to the fibre pair `(F, A)`, `f ↦ [e, f]`, form a basis of
`Hᵖ(F, A; k)`. Then `∏_{p + q = m} ∏_i H^q(BG; k) → Hᵐ_G(F, A; k)`,
`(a_{p,q,i}) ↦ ∑ p_F^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem bijective_borelBaseProj (A : SubMulAction G F)
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F)) c m) := by
  obtain ⟨f, hf, hf₀, hfD⟩ := exists_classifyingSpace_numeration G
  let c' : ∀ p, ι p → (TopPair.ofSubset (borelRange A)).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap (borelRangeIso A).inv p (c p i)
  refine bijective_of_ofSubsetRange (borelPair A) _ c m ?_
  refine bijective_pairLerayHirsch_of_numerationCover (borelProjHom G F) (borelRange A) c' hf hf₀
    (isOpen_columnSet (G := G)) hfD (fun S hSo ⟨i, hS⟩ q ↦ ?_) m
  refine bijective_chart (F := TopCat.of F) (columnChart A i hS hSo) hA _ (fun x p ↦ ?_) q
  have hx : (columnChart A i hS hSo).fiber x ≫ (borelRangeIso A).inv = borelPairFiberInclAt A x.1 :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
        (TopPair.ofSubsetMap_fst_apply _ _ f))
  have h₁ : (fun j ↦ TopPair.singularCohomologyMap ((columnChart A i hS hSo).fiber x) p
      (c' p j)) = _ :=
    funext fun j ↦ by rw [← TopPair.singularCohomologyMap_comp_apply, hx,
      singularCohomologyMap_fiber_eq A x.1 e p]
  rw [h₁]
  exact hc p

/-! ### Pairs over the Borel construction -/

section Section

variable {T : Set (borelSpace G X)} {s : T → universalGSpace G × X} (hs : IsOpenEmbedding s)
  (hs' : ∀ b, borelMk G (s b).1 (s b).2 = b)

variable (F) in
include hs' in
/-- The map `(b, f) ↦ [e(b), (f, x(b))]` for a section `b ↦ (e(b), x(b))` of `EG × X → X_G`. -/
def sectionChartFun (z : T × F) : ↥(borelMap (borelSndProj G F X) ⁻¹' T) :=
  ⟨borelMk G (s z.1).1 (z.2, (s z.1).2), by
    rw [mem_preimage, borelMap_mk]
    exact (hs' z.1).symm ▸ z.1.2⟩

omit [MulAction G F] [ContinuousConstSMul G F] [ContinuousConstSMul G X] in
include hs in
theorem isOpenEmbedding_sectionChart_lift :
    IsOpenEmbedding fun z : T × F ↦ ((s z.1).1, (z.2, (s z.1).2)) := by
  let e : (universalGSpace G × X) × F ≃ₜ universalGSpace G × (F × X) :=
    (Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm X F))
  exact e.isOpenEmbedding.comp (hs.prodMap IsOpenEmbedding.id)

omit [ContinuousConstSMul G F] in
theorem bijective_sectionChartFun : Function.Bijective (sectionChartFun F hs') := by
  refine ⟨fun z z' hz ↦ ?_, fun y ↦ ?_⟩
  · have hb : z.1 = z'.1 := by
      have h := congrArg (fun y ↦ borelMap (borelSndProj G F X) (Subtype.val y)) hz
      simp only [sectionChartFun, borelMap_mk] at h
      exact Subtype.ext ((hs' z.1).symm.trans (Eq.trans h (hs' z'.1)))
    obtain ⟨b, f⟩ := z
    obtain ⟨b', f'⟩ := z'
    obtain rfl : b = b' := hb
    obtain ⟨g, hg₁, hg₂⟩ := borelMk_eq_borelMk_iff.1 (congrArg Subtype.val hz)
    have hg : g = 1 := by
      have h₁ := (isQuotientCoveringMap_borelMk G X).deckChange_self_smul (s b) g
      have h₂ := (isQuotientCoveringMap_borelMk G X).deckChange_self_smul (s b) 1
      have h₄ : g • (s b).2 = (s b).2 := congrArg Prod.snd hg₂
      have h₃ : g • s b = s b := Prod.ext hg₁ h₄
      rw [h₃] at h₁
      rw [one_smul] at h₂
      exact h₁.symm.trans h₂
    have hf : g • f' = f := congrArg Prod.fst hg₂
    rw [hg, one_smul] at hf
    rw [hf]
  · obtain ⟨y, hy⟩ := y
    obtain ⟨⟨e, f, x⟩, rfl⟩ := borelMk_surjective y
    have hy' : borelMk G e x ∈ T := by rwa [mem_preimage, borelMap_mk] at hy
    obtain ⟨g, hg₁, hg₂⟩ := borelMk_eq_borelMk_iff.1 (hs' ⟨_, hy'⟩)
    refine ⟨(⟨_, hy'⟩, g • f), Subtype.ext ?_⟩
    exact borelMk_eq_borelMk_iff.2 ⟨g, hg₁, Prod.ext rfl hg₂⟩

/-- **The product chart of `((F × X)_G, (A × X)_G)` over `X_G`** given by a section of
`EG × X → X_G` that is an open embedding. -/
def sectionChart {A : Set F} (B : SubMulAction G (F × X)) (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A) :
    PairChart (F := TopCat.of F) A (E := TopCat.of (borelSpace G (F × X)))
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X)))
      (range (borelMap (Volovikov.subMulActionIncl B))) T where
  base := TopCat.of T
  total := (Equiv.ofBijective _
      (bijective_sectionChartFun (F := F) hs')).toHomeomorphOfContinuousOpen
    (((isOpenQuotientMap_borelMk (G := G) (Y := F × X)).continuous.comp
      (isOpenEmbedding_sectionChart_lift (F := F) hs).continuous).subtype_mk _)
    (((isOpenQuotientMap_borelMk (G := G) (Y := F × X)).isOpenMap.comp
      (isOpenEmbedding_sectionChart_lift (F := F) hs).isOpenMap).codRestrict _)
  baseHomeo := Homeomorph.refl T
  mem_iff z := borelMk_mem_range_iff B hB (s z.1).1 z.2 (s z.1).2
  proj z := (borelMap_mk (borelSndProj G F X) (s z.1).1 (z.2, (s z.1).2)).trans (hs' z.1)

end Section

/-- Over the points of `X_G` that lie over the `i`-th open set of `BG`, the map `EG × X → X_G` has a
section which is an open embedding. -/
theorem exists_section_columnSet (i : ℕ) {T : Set (borelSpace G X)} (hTo : IsOpen T)
    (hT : T ⊆ borelBaseProj G X ⁻¹' columnSet G i) :
    ∃ s : T → universalGSpace G × X, IsOpenEmbedding s ∧
      ∀ b, borelMk G (s b).1 (s b).2 = b := by
  let h := borelChartHomeomorph (X := X) (columnSheet_disjoint (G := G) i) (isOpen_columnSheet i)
    (isOpen_columnSet i) subset_rfl
  have ho : IsOpen (columnSheet G i ∩ classifyingSpaceProj G ⁻¹' columnSet G i) :=
    (isOpen_columnSheet i).inter
      ((isOpen_columnSet i).preimage (continuous_classifyingSpaceProj G))
  refine ⟨fun b ↦ ((h.symm ⟨b, hT b.2⟩).1.1, (h.symm ⟨b, hT b.2⟩).2), ?_, fun b ↦
    congrArg Subtype.val (h.apply_symm_apply ⟨b, hT b.2⟩)⟩
  exact ((ho.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).comp
    h.symm.isOpenEmbedding).comp (f := inclusion hT)
      (IsOpenEmbedding.inclusion hT (hTo.preimage continuous_subtype_val))

/-- **The Leray–Hirsch theorem for a pair `(F, A)` over the Borel construction `X_G`, coefficients
in a principal ideal domain.** Let `A ⊆ F` be invariant with `H_*(F, A; k)` finitely generated in
every degree, `B = A × X`, and let `c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely many classes in every
degree whose restrictions along every fibre inclusion `f ↦ [e, (f, x)]` form a basis of
`Hᵖ(F, A; k)`. Then `∏_{p + q = m} ∏_i H^q_G(X; k) → Hᵐ_G(F × X, A × X; k)`,
`(a_{p,q,i}) ↦ ∑ pr^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem bijective_borel {A : Set F} (hA : HasFiniteHomology (F := TopCat.of F) k A)
    (B : SubMulAction G (F × X)) (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A)
    (c : ∀ p, ι p → (borelPair B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (e : universalGSpace G) (x : X) (p : ℕ),
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair B)
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) c m) := by
  obtain ⟨f, hf, hf₀, hfD⟩ := exists_classifyingSpace_numeration G
  have hp : Continuous (borelBaseProj G X) := (borelBaseProj G X).continuous
  let Z : Set (TopCat.of (borelSpace G (F × X))) := range (borelMap (Volovikov.subMulActionIncl B))
  let φ : borelPair B ≅ TopPair.ofSubset Z := TopPair.isoOfSubsetRange (borelPair B)
  let c' : ∀ p, ι p → (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) p := fun p i ↦ TopPair.singularCohomologyMap φ.inv p (c p i)
  refine bijective_of_ofSubsetRange (borelPair B) _ c m ?_
  refine bijective_pairLerayHirsch_of_numerationCover (Y := TopCat.of (borelSpace G X))
    (ofHom (borelMap (borelSndProj G F X))) Z c'
    (f := fun b ↦ f (borelBaseProj G X b)) (hf.comp hp) (fun _ ↦ hf₀ _)
    (D := fun i ↦ borelBaseProj G X ⁻¹' columnSet G i) (fun i ↦ (isOpen_columnSet i).preimage hp)
    (fun N y ↦ hfD N _) (fun S hSo ⟨i, hS⟩ q ↦ ?_) m
  obtain ⟨s, hs, hs'⟩ := exists_section_columnSet i hSo hS
  refine bijective_chart (F := TopCat.of F) (sectionChart hs hs' B hB) hA _ (fun x p ↦ ?_) q
  have hx : (sectionChart hs hs' B hB).fiber x ≫ φ.inv =
      borelPairFiber B hB (s x).1 (s x).2 :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      exact (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
        (TopPair.ofSubsetMap_fst_apply _ _ f))
  have h₁ : (fun j ↦ TopPair.singularCohomologyMap ((sectionChart hs hs' B hB).fiber x) p
      (c' p j)) = _ :=
    funext fun j ↦ by rw [← TopPair.singularCohomologyMap_comp_apply, hx]
  rw [h₁]
  exact hc _ _ p

/-! ### One class -/

section OneClass

variable {k : Type} [CommRing k] {r : ℕ}

/-- The family of classes that consists of one class in degree `r`. -/
def singleClass {P : TopPair.{0}}
    (t : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)
    (p : ℕ) (h : PLift (p = r)) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
  h.down.symm ▸ t

theorem singularCohomologyMap_singleClass {P Q : TopPair.{0}} (φ : P ⟶ Q)
    (t : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r) (p : ℕ)
    (h : PLift (p = r)) :
    TopPair.singularCohomologyMap φ p (singleClass t p h) =
      singleClass (TopPair.singularCohomologyMap φ r t) p h := by
  obtain ⟨rfl⟩ := h
  rfl

/-- If the Leray–Hirsch map of the single class `t ∈ Hʳ(P; k)` is bijective in degree `m`, then so
is `H^q(Y; k) → Hᵐ(P; k)`, `a ↦ g^*a ⌣ t`, for `q + r = m`. -/
theorem bijective_pullbackCup_of_singleClass {P : TopPair.{0}} {Y : TopCat.{0}} (g : P.fst ⟶ Y)
    (t : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r) (q m : ℕ) (h : q + r = m)
    (hb : Function.Bijective (pairLerayHirsch (ModuleCat.of k k) P g (singleClass t) m)) :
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
theorem basis_singleClass_complZero [IsDomain k] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (u : (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V)) (hu : Submodule.span k {u} = ⊤) (p : ℕ) :
    LinearIndependent k (singleClass u p) ∧ ⊤ ≤ Submodule.span k (range (singleClass u p)) := by
  rcases eq_or_ne p (finrank ℝ V) with rfl | hp
  · let e := singularCohomologyComplSingletonFinrankEquivSelf (k := k) (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V))
    have hne : u ≠ 0 := fun h ↦ by
      rw [h, Submodule.span_zero_singleton] at hu
      have h₁ : e.symm (1 : k) ∈ (⊥ : Submodule k _) := hu ▸ Submodule.mem_top
      rw [Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h₁
      exact one_ne_zero h₁
    have := Function.Injective.moduleIsTorsionFree e e.injective fun a y ↦ e.map_smul a y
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

/-- The homology `H_*(V, V ∖ 0; k)` of a finite-dimensional real vector space is finitely generated
in every degree. -/
theorem hasFiniteHomology_complZero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : HasFiniteHomology (F := TopCat.of V) k ({0}ᶜ : Set V) := fun p ↦ by
  rcases eq_or_ne p (finrank ℝ V) with rfl | hp
  · exact Module.Finite.equiv (singularHomologyComplSingletonFinrankIso (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl V) (mem_univ (0 : V))).symm.toLinearEquiv
  · have hZ := ModuleCat.subsingleton_of_isZero
      (isZero_singularHomology_complSingleton_of_ne (ModuleCat.of k k)
        (OpenPartialHomeomorph.refl V) (mem_univ (0 : V)) rfl hp)
    infer_instance

end OneClass

/-! ### The Thom isomorphism -/

section Thom

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul borelCoreReal

/-- The restriction `Hⁿ_G(V × X, V₀ × X; k) → Hⁿ(V, V₀; k)` along the fibre inclusion
`v ↦ [e, (v, x)]`. -/
def thomRestrict (k : Type) [CommRing k] (e : universalGSpace G) (x : X) (n : ℕ) :
    (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ⟶
      (TopPair.ofSubset (X := TopCat.of V) {0}ᶜ).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) n :=
  TopPair.singularCohomologyMap
    (borelPairFiber (A := ({0}ᶜ : Set V)) (borelNonzero G X V) (fun _ _ ↦ Iff.rfl) e x) n

/-- The class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, of a Thom class of the vector bundle
`EG ×_G (V × X) → X_G` restricts to a generator of `Hʳ(V, V₀; k)` on every fibre. -/
theorem span_thomRestrict_thomClass (k : Type) [CommRing k]
    {u : (thomPair V (borelCore G X V).Fiber).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V)} (hu : IsThomClass V (borelCore G X V).Fiber u)
    (e : universalGSpace G) (x : X) :
    let t := TopPair.singularCohomologyMap (borelThomPairIso G X V).hom (finrank ℝ V) u
    Submodule.span k {thomRestrict k e x (finrank ℝ V) t} = ⊤ := by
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
  rw [thomRestrict, ← TopPair.singularCohomologyMap_comp_apply, hψ,
    TopPair.singularCohomologyMap_comp_apply]
  exact h₂

/-- **The Thom isomorphism as a case of the Leray–Hirsch theorem for pairs.** Let `V` be a complex
representation of the discrete group `G`, `X` a `G`-space, `k` a principal ideal domain and
`t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V`, a class that restricts to a generator of `Hʳ(V, V₀; k)`
on every fibre. Since `Hᵖ(V, V₀; k) = 0` for `p ≠ r`, the class `t` alone restricts to a basis of
`H^*(V, V₀; k)`, and the Leray–Hirsch map is `H^q_G(X; k) → H^{q+r}_G(V × X, V₀ × X; k)`,
`a ↦ pr^*a ⌣ t`. So this map is bijective in every degree. -/
theorem bijective_borelThom (k : Type) [CommRing k] [IsDomain k]
    [IsPrincipalIdealRing k]
    (t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) (finrank ℝ V))
    (ht : ∀ (e : universalGSpace G) (x : X),
      Submodule.span k {thomRestrict k e x (finrank ℝ V) t} = ⊤) (q m : ℕ)
    (h : q + finrank ℝ V = m) :
    Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup (ModuleCat.of k k)
      (TopCat.ofHom (borelMap (borelVecProj G X V))) _ q m h t) := by
  refine bijective_pullbackCup_of_singleClass _ _ q m h ?_
  refine bijective_borel (A := ({0}ᶜ : Set V)) (hasFiniteHomology_complZero V) (borelNonzero G X V)
    (fun _ _ ↦ Iff.rfl) _ (fun e x p ↦ ?_) m
  have h₃ : (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber (A := ({0}ᶜ : Set V))
      (borelNonzero G X V) (fun _ _ ↦ Iff.rfl) e x) p (singleClass t p i)) =
      singleClass (thomRestrict k e x (finrank ℝ V) t) p :=
    funext fun i ↦ singularCohomologyMap_singleClass _ _ p i
  rw [h₃]
  exact basis_singleClass_complZero _ (ht e x) p

end Thom

end TopComb.IntegralLerayHirsch
