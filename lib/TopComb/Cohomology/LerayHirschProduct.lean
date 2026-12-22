module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiberwiseBasis
public import TopComb.Cohomology.LerayHirschCover

/-!
# The Leray–Hirsch theorem for local products, absolute classes

The absolute form of the Leray–Hirsch map (`TopComb.absLerayHirsch`): for a map `g : E ⟶ Y` and
classes `c p i ∈ Hᵖ(E; k)`, `(a_{p,q,i}) ↦ ∑ g^*a_{p,q,i} ⌣ c p i`. It is the Leray–Hirsch map of
the pair `(E, ∅)` followed by the isomorphism `Hᵐ(E, ∅) ≅ Hᵐ(E)`
(`TopComb.singularCohomologyπ_pairLerayHirsch`). For a product `S' × F → S'` whose classes restrict
to a basis of the cohomology of every fibre it is bijective by TauCeti's
`TopCat.lerayHirschProdOfClasses_bijective`. Hence:

* `TopComb.bijective_absLerayHirsch_of_localProduct`: **the Leray–Hirsch theorem for a map which
  is a product over the members of an open cover**, field coefficients and an arbitrary base: if
  over every open set `S` inside a member of the cover `π⁻¹ S` is a product `S' × F` over `S ≅ S'`,
  `F` has finite-dimensional cohomology in each degree, and the classes restrict to a basis of the
  cohomology of each fibre `{x} × F`, then the Leray–Hirsch map is bijective in every degree
  (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.14), p. 181).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set TopCat

universe w

namespace TopComb

variable {k : Type w} [Field k] (N : ModuleCat.{w} k) {ι : ℕ → Type w} [∀ p, Fintype (ι p)]

/-- **The absolute Leray–Hirsch map** of a map `g : E ⟶ Y` and classes `c p i ∈ Hᵖ(E; k)` in
degree `m`: `(a_{p,q,i}) ↦ ∑ g^*a_{p,q,i} ⌣ c p i`. -/
def absLerayHirsch (E : TopCat.{w}) {Y : TopCat.{w}} (g : E ⟶ Y)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ) :
    LHSource N (ι := ι) Y m →ₗ[k] E.singularCohomology (ModuleCat.of k k) k N m :=
  ∑ j : LHIndex ι m, (E.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ N).hom j.1.1.2
      j.1.1.1 m j.add_eq).flip (c j.1.1.1 j.2) ∘ₗ
    (TopCat.singularCohomologyMap g j.1.1.2).hom ∘ₗ LinearMap.proj j

theorem absLerayHirsch_apply (E : TopCat.{w}) {Y : TopCat.{w}} (g : E ⟶ Y)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) :
    absLerayHirsch N E g c m a = ∑ j : LHIndex ι m, E.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
      (ρ_ N).hom j.1.1.2 j.1.1.1 m j.add_eq (TopCat.singularCohomologyMap g j.1.1.2 (a j))
      (c j.1.1.1 j.2) := by
  simp [absLerayHirsch]

theorem absLerayHirsch_single {m : ℕ} [DecidableEq (LHIndex ι m)]
    (E : TopCat.{w}) {Y : TopCat.{w}} (g : E ⟶ Y)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (j : LHIndex ι m) (x : Y.singularCohomology (ModuleCat.of k k) k N j.1.1.2) :
    absLerayHirsch N E g c m (Pi.single j x) = E.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
      (ρ_ N).hom j.1.1.2 j.1.1.1 m j.add_eq (TopCat.singularCohomologyMap g j.1.1.2 x)
      (c j.1.1.1 j.2) := by
  rw [absLerayHirsch_apply, Finset.sum_eq_single j (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, map_zero, map_zero, LinearMap.zero_apply]) (by simp),
    Pi.single_eq_same]

variable {N}

/-- The Leray–Hirsch map of a pair followed by the map to absolute cohomology is the absolute
Leray–Hirsch map of the images of the classes. -/
theorem singularCohomologyπ_pairLerayHirsch (P : TopPair.{w}) {Y : TopCat.{w}} (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) :
    P.singularCohomologyπ (ModuleCat.of k k) k N m (pairLerayHirsch N P g c m a) =
      absLerayHirsch N P.fst g
        (fun p i ↦ P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p (c p i)) m
        a := by
  rw [pairLerayHirsch_apply, map_sum, absLerayHirsch_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TopPair.pullbackCup_apply, TopPair.singularCohomologyπ_singularCup]
  -- The coefficient objects `𝟙_ (ModuleCat k)` and `ModuleCat.of k k` agree after unfolding.
  rfl

/-- For a pair with empty subspace, the Leray–Hirsch map is bijective exactly when the absolute
one of the images of the classes is. -/
theorem bijective_pairLerayHirsch_iff_abs (P : TopPair.{w}) [IsEmpty P.snd] {Y : TopCat.{w}}
    (g : P.fst ⟶ Y)
    (c : ∀ p, ι p → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ) :
    Function.Bijective (pairLerayHirsch N P g c m) ↔
      Function.Bijective (absLerayHirsch N P.fst g
        (fun p i ↦ P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p (c p i)) m) := by
  have he : Function.Bijective (P.singularCohomologyπ (ModuleCat.of k k) k N m) :=
    (asIso (P.singularCohomologyπ (ModuleCat.of k k) k N m)).toLinearEquiv.bijective
  have hc : ⇑(absLerayHirsch N P.fst g
      (fun p i ↦ P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p (c p i)) m) =
      P.singularCohomologyπ (ModuleCat.of k k) k N m ∘ pairLerayHirsch N P g c m :=
    funext fun a ↦ (singularCohomologyπ_pairLerayHirsch P g c m a).symm
  rw [hc]
  exact (Function.Bijective.of_comp_iff' he _).symm

/-- **Naturality of the absolute Leray–Hirsch map.** -/
theorem absLerayHirsch_naturality {E E' Y Y' : TopCat.{w}} (φ : E' ⟶ E) (g : E ⟶ Y)
    (g' : E' ⟶ Y') (f : Y' ⟶ Y) (hg : φ ≫ g = g' ≫ f)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ)
    (a : LHSource N (ι := ι) Y m) :
    absLerayHirsch N E' g' (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i)) m
        (lhSourceMap N f m a) =
      TopCat.singularCohomologyMap φ m (absLerayHirsch N E g c m a) := by
  rw [absLerayHirsch_apply, absLerayHirsch_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TopCat.singularCup_naturality, lhSourceMap_apply, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← hg, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]
  rfl

/-- Bijectivity of the absolute Leray–Hirsch map is invariant under homeomorphisms over
homeomorphisms of the bases. -/
theorem bijective_absLerayHirsch_iff_of_isIso {E E' Y Y' : TopCat.{w}} (φ : E' ⟶ E) [IsIso φ]
    (g : E ⟶ Y) (g' : E' ⟶ Y') (f : Y' ⟶ Y) [IsIso f] (hg : φ ≫ g = g' ≫ f)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (m : ℕ) :
    Function.Bijective (absLerayHirsch N E' g' (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i))
      m) ↔ Function.Bijective (absLerayHirsch N E g c m) := by
  have hf : Function.Bijective (lhSourceMap N (ι := ι) f m) := by
    have hf' (q : ℕ) : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
        (k := k) (M := N) f q) :=
      ((TauCeti.singularCohomologyFunctor _ k _ q).mapIso (asIso f).op).toLinearEquiv.bijective
    refine ⟨fun a b hab ↦ funext fun j ↦ (hf' _).1 (congrFun hab j), fun b ↦ ?_⟩
    choose a ha using fun j : LHIndex ι m ↦ (hf' j.1.1.2).2 (b j)
    exact ⟨a, funext ha⟩
  have hφ : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := N) φ m) :=
    ((TauCeti.singularCohomologyFunctor _ k _ m).mapIso (asIso φ).op).toLinearEquiv.bijective
  have hc : ⇑(absLerayHirsch N E' g' (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i)) m) ∘
      lhSourceMap N f m = TopCat.singularCohomologyMap φ m ∘ absLerayHirsch N E g c m :=
    funext fun a ↦ absLerayHirsch_naturality φ g g' f hg c m a
  constructor
  · intro h'
    have := h'.comp hf
    rw [hc] at this
    exact (Function.Bijective.of_comp_iff' hφ _).1 this
  · intro h'
    have := hφ.comp h'
    rw [← hc] at this
    exact (Function.Bijective.of_comp_iff _ hf).1 this

/-- Over a field, a space whose cohomology is finite-dimensional in degree `p` has
finite-dimensional homology in degree `p`: `Hᵖ(F; k)` is the dual of `Hₚ(F; k)`. -/
theorem finite_singularHomology_of_finite_singularCohomology (F : TopCat.{w}) (p : ℕ)
    (h : Module.Finite k (F.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)) :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (ModuleCat.of k k)).obj F) := by
  have hK := F.singularKronecker_bijective_of_projective_homology_lt (R := ModuleCat.of k k)
    (ModuleCat.of k k) p fun _ _ ↦ projective_moduleCat_of_field _
  let e := (LinearEquiv.ofBijective _ hK).trans (ModuleCat.homLinearEquiv (S := k))
  have : Module.Finite k (Module.Dual k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) p).obj (ModuleCat.of k k)).obj F)) := Module.Finite.equiv e
  exact (Module.finite_dual_iff k).1 this

/-- **The Leray–Hirsch theorem for a product with fibrewise basis classes**, absolute form, field
coefficients: TauCeti's `TopCat.lerayHirschProdOfClasses_bijective` for the map
`absLerayHirsch` of the projection `S' × F → S'`. -/
theorem bijective_absLerayHirsch_prod (S' F : TopCat.{w})
    (c : ∀ p, ι p → (S' ⊗ F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hF : ∀ p, Module.Finite k (F.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p))
    (hc : ∀ (x : S') (p : ℕ),
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (prodFiberInclusion S' F x) p
        (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (prodFiberInclusion S' F x) p (c p i))) (m : ℕ) :
    Function.Bijective (absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m) := by
  classical
  have hT := TopCat.lerayHirschProdOfClasses_bijective S' m c (fun _ _ ↦ inferInstance)
    (fun p _ ↦ finite_singularHomology_of_finite_singularCohomology F p (hF p)) hc
  have heq : ⇑(absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m) =
      ⇑(TopCat.lerayHirschProdOfClasses S' F m c) ∘
        (DirectSum.linearEquivFunOnFintype k (LHIndex ι m) fun j ↦
          S'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j.1.1.2).symm := by
    suffices h : ∀ (j : LHIndex ι m) (x : S'.singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) j.1.1.2), absLerayHirsch (ModuleCat.of k k) (S' ⊗ F) (fst S' F) c m
          (Pi.single j x) = TopCat.lerayHirschProdOfClasses S' F m c
            ((DirectSum.linearEquivFunOnFintype k (LHIndex ι m) fun j ↦
              S'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j.1.1.2).symm
              (Pi.single j x)) by
      funext a
      rw [← Finset.univ_sum_single a, map_sum, Function.comp_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ h j (a j)
    intro j x
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
    refine Eq.trans ?_ (TopCat.lerayHirschProdOfClasses_lof S' F m c p q hpq i x).symm
    rw [absLerayHirsch_apply, Finset.sum_eq_single ⟨⟨(p, q), hpq⟩, i⟩
      (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, map_zero, map_zero, LinearMap.zero_apply])
      (by simp), Pi.single_eq_same, unitors_equal]
    rfl
  rw [heq]
  exact hT.comp (LinearEquiv.bijective _)

omit [∀ p, Fintype (ι p)] in
theorem isEmpty_ofSubset_empty_snd (E : TopCat.{w}) :
    IsEmpty (TopPair.ofSubset (∅ : Set E)).snd :=
  ⟨fun x ↦ x.2⟩

attribute [local instance] isEmpty_ofSubset_empty_snd

/-- The class of the pair `(E, ∅)` corresponding to an absolute class of `E`. -/
def liftEmpty (E : TopCat.{w}) (p : ℕ) :
    E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p →ₗ[k]
      (TopPair.ofSubset (∅ : Set E)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p :=
  (asIso ((TopPair.ofSubset (∅ : Set E)).singularCohomologyπ (ModuleCat.of k k) k
    (ModuleCat.of k k) p)).toLinearEquiv.symm.toLinearMap

omit [∀ p, Fintype (ι p)] in
@[simp]
theorem singularCohomologyπ_liftEmpty (E : TopCat.{w}) (p : ℕ)
    (x : E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) :
    (TopPair.ofSubset (∅ : Set E)).singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p
      (liftEmpty E p x) = x :=
  (asIso ((TopPair.ofSubset (∅ : Set E)).singularCohomologyπ (ModuleCat.of k k) k
    (ModuleCat.of k k) p)).toLinearEquiv.apply_symm_apply x

/-- **The Leray–Hirsch map over a product chart.** If over `S` the map `π` is a product
`S' × F → S'` (a homeomorphism `h : S' × F ≅ π⁻¹ S` over a homeomorphism `f : S' ≅ S`), `F` has
finite-dimensional cohomology in each degree, and the classes `c` restrict to a basis of the
cohomology of each fibre `{x} × F`, then the Leray–Hirsch map over `S` is bijective. -/
theorem bijective_lerayHirschRestrict_of_prod {E Y : TopCat.{w}} (π : E ⟶ Y) (S : Set Y)
    (S' F : TopCat.{w}) (h : S' ⊗ F ⟶ of ↥(π ⁻¹' S)) [IsIso h] (f : S' ⟶ of ↥S) [IsIso f]
    (hcomm : h ≫ ofHom (π.hom.restrictPreimage S) = fst S' F ≫ f)
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hF : ∀ p, Module.Finite k (F.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p))
    (hc : ∀ (x : S') (p : ℕ),
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (prodFiberInclusion S' F x ≫ h ≫ ofHom (ContinuousMap.subtypeVal _)) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap
        (prodFiberInclusion S' F x ≫ h ≫ ofHom (ContinuousMap.subtypeVal _)) p (c p i)))
    (m : ℕ) :
    Function.Bijective (lerayHirschRestrict (ModuleCat.of k k) π ∅ S
      (fun p i ↦ liftEmpty E p (c p i)) m) := by
  have : IsEmpty (TopPair.ofInclusion (inter_subset_left : π ⁻¹' S ∩ ∅ ⊆ π ⁻¹' S)).snd :=
    ⟨fun x ↦ x.2.2⟩
  dsimp only [lerayHirschRestrict]
  rw [bijective_pairLerayHirsch_iff_abs]
  beta_reduce
  have hcls : (fun p i ↦ (TopPair.ofInclusion (inter_subset_left :
      π ⁻¹' S ∩ ∅ ⊆ π ⁻¹' S)).singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p
      (TopPair.singularCohomologyMap (restrictPreimagePairMap π ∅ S) p (liftEmpty E p (c p i)))) =
      fun p i ↦ TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (π ⁻¹' S))) p
        (c p i) := by
    funext p i
    have := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (restrictPreimagePairMap π ∅ S) p)
      (liftEmpty E p (c p i))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      singularCohomologyπ_liftEmpty, restrictPreimagePairMap_fst] at this
    exact this.symm
  rw [hcls]
  refine (bijective_absLerayHirsch_iff_of_isIso h (restrictPreimageHom π ∅ S) (fst S' F) f hcomm
    (fun p i ↦ TopCat.singularCohomologyMap (ofHom (ContinuousMap.subtypeVal (π ⁻¹' S))) p (c p i))
    m).1 ?_
  refine bijective_absLerayHirsch_prod S' F _ hF (fun x p ↦ ?_) m
  have := hc x p
  simp only [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] at this
  exact this

/-- **The Leray–Hirsch theorem for a local product, field coefficients, arbitrary base.** Let
`π : E ⟶ Y` be a map, `F` a space with finite-dimensional cohomology `Hᵖ(F; k)` in each degree
(`k` a field), `c p i ∈ Hᵖ(E; k)` finitely many classes in each degree, and `V` an open cover of
`Y` such that over every open set `S` inside a member of `V`, `π` is a product `S' × F → S'` on
whose fibres `{x} × F` the classes restrict to a basis of the cohomology of `F`. Then the
Leray–Hirsch map `∏_{p + q = m} ∏_{i : ι p} H^q(Y; k) ⟶ Hᵐ(E; k)`,
`(a_{p,q,i}) ↦ ∑ π^*a_{p,q,i} ⌣ c p i`, is bijective in every degree. -/
theorem bijective_absLerayHirsch_of_localProduct {E Y : TopCat.{w}} (π : E ⟶ Y) (F : TopCat.{w})
    (c : ∀ p, ι p → E.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hF : ∀ p, Module.Finite k (F.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p))
    {κ : Type w} {V : κ → Set Y} (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
    (hloc : ∀ S, IsOpen S → (∃ i, S ⊆ V i) → ∃ (S' : TopCat.{w}) (h : S' ⊗ F ⟶ of ↥(π ⁻¹' S))
      (f : S' ⟶ of ↥S), IsIso h ∧ IsIso f ∧
        h ≫ ofHom (π.hom.restrictPreimage S) = fst S' F ≫ f ∧ ∀ (x : S') (p : ℕ),
        LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
          (prodFiberInclusion S' F x ≫ h ≫ ofHom (ContinuousMap.subtypeVal _)) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap
          (prodFiberInclusion S' F x ≫ h ≫ ofHom (ContinuousMap.subtypeVal _)) p (c p i)))
    (m : ℕ) : Function.Bijective (absLerayHirsch (ModuleCat.of k k) E π c m) := by
  have hpair := bijective_pairLerayHirsch_of_isOpenCover_field (ModuleCat.of k k) π ∅ hVo hV
    (fun p i ↦ liftEmpty E p (c p i)) (fun S hS hSV q ↦ by
      obtain ⟨S', h, f, hh, hf, hcomm, hc⟩ := hloc S hS hSV
      exact bijective_lerayHirschRestrict_of_prod π S S' F h f hcomm c hF hc q) m
  replace hpair := (bijective_pairLerayHirsch_iff_abs (TopPair.ofSubset (∅ : Set E)) π _ m).1 hpair
  have hcls : (fun p i ↦ (TopPair.ofSubset (∅ : Set E)).singularCohomologyπ (ModuleCat.of k k) k
      (ModuleCat.of k k) p ((fun p i ↦ liftEmpty E p (c p i)) p i)) = c :=
    funext fun p ↦ funext fun i ↦ singularCohomologyπ_liftEmpty E p (c p i)
  rw [hcls] at hpair
  exact hpair

end TopComb
