module

public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TopComb.ClassifyingSpaces.OrbitDimension.AcyclicOrbits
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitPairs

/-!
# The cohomology of `(E × X)/Γ` relative to `(E × A)/Γ` and the orbit space

Let `(X, A)` be a relative `Γ`-complex of finite dimension and `E` a `Γ`-space such that the orbit
spaces `E/H` have the homology of a point, with coefficients in `K`, for the isotropy groups `H` of
the cells. Then the projection induces isomorphisms

`Hⁿ(X/Γ, A/Γ; M) ≅ Hⁿ(E ×_Γ X, E ×_Γ A; M)`

for all `K`-modules `M` (`TopComb.OrbitDimension.bijective_orbitProj`). For `A = X^G` and a
universal space `E` this is the last step of the proof of (6.5) in T. tom Dieck, *Transformation
Groups* (de Gruyter 1987), III.6, p. 219.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Topology Set

namespace TopComb.OrbitDimension

open GSpacePair PairLocalization RelativeDouble TopPair

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- A quasi-isomorphism of singular chain complexes induces isomorphisms in cohomology. -/
theorem bijective_cohomology_of_quasiIso {P Q : TopPair.{0}} (f : P ⟶ Q)
    (h : QuasiIso (singularChainComplexMap f (ModuleCat.of K K))) (n : ℕ) :
    Function.Bijective (rel M f n) := by
  have h₁ : QuasiIso (singularCochainComplexMap (R := ModuleCat.of K K) (k := K) (M := M) f) :=
    ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ K M
  exact (ConcreteCategory.isIso_iff_bijective _).1
    ((quasiIsoAt_iff_isIso_homologyMap _ n).1 (h₁.quasiIsoAt n))

section Pairs

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X)

/-- The pair of `G`-spaces of an invariant subset. -/
def subPair : GSpacePair G where
  carrier := X
  sub := A
  smul_mem g _ hx := A.smul_mem g hx

omit [ContinuousConstSMul G X] in
/-- A pair with subspace `S` is the pair of the subset `S`. -/
theorem exists_iso_ofSubset (P : TopPair.{0}) (S : Set P.fst) (h : range P.map = S) :
    ∃ e : P ≅ ofSubset S, TopPair.Hom.fst e.hom = 𝟙 P.fst := by
  subst h
  exact ⟨isoOfSubsetRange P, isoOfSubsetRange_hom_fst P⟩

/-- The two descriptions of the pair of orbit spaces agree. -/
theorem exists_orbitPairIso :
    ∃ e : (orbitPair G).obj (subPair A) ≅ pair (orbitSet A),
      ∀ x, TopPair.Hom.fst e.hom x = x := by
  obtain ⟨e, he⟩ := exists_iso_ofSubset ((orbitPair G).obj (subPair A)) (orbitSet A) (by
    ext z
    induction z using Quotient.inductionOn with | _ x
    exact (mem_range_orbitPair_map (P := subPair A) x).trans (mk_mem_orbitSet A).symm)
  exact ⟨e, fun x ↦ ConcreteCategory.congr_hom he x⟩

omit [ContinuousConstSMul G X] in
/-- Isomorphisms of pairs induce bijections in cohomology. -/
theorem bijective_rel_iso {P Q : TopPair.{0}} (e : P ≅ Q) (n : ℕ) :
    Function.Bijective (rel M e.hom n) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstance : IsIso ((singularCohomologyFunctor (R := ModuleCat.of K K) (k := K)
      (M := M) n).map e.hom.op))

end Pairs

/-! ### The comparison -/

section Comparison

variable {Γ X : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace X]
  [MulAction Γ X] [ContinuousSMul Γ X] (E : Type) [TopologicalSpace E] [MulAction Γ E]
  [ContinuousSMul Γ E] {A : SubMulAction Γ X}

/-- The projection of pairs `(E × X, E × A)/Γ → (X, A)/Γ`. -/
abbrev orbitProj (A : SubMulAction Γ X) : OrbitPairs.balanced E A ⟶ pair (orbitSet A) :=
  OrbitPairs.orbitPairMap (C := OrbitPairs.prodRight E A) (B := A) ContinuousMap.snd
    (fun _ _ ↦ rfl) fun _ h ↦ h

/-- The projection of a relative complex as a map of chain complexes. -/
theorem quasiIso_timesProj_complex (L : RelGCWComplex Γ (univ : Set X) (A : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ)
    (h : ∀ n < d, ∀ j, HasPointHomology K (orbitRel.Quotient (L.isotropy n j) E)) :
    QuasiIso ((orbitChains K Γ).map ((timesProj E).app (subPair A))) := by
  have h𝒬 := excisiveClass_timesProj K (G := Γ) E
  have h₁ := h𝒬.skeletonLT (MonoidHom.id Γ) (fun _ _ ↦ rfl) L d
    (fun g x hx ↦ L.smul_mem_skeletonLT g hx) (fun g x hx ↦ A.smul_mem g hx)
    fun n hn ↦ quasiIso_timesProj_labels E (L.cells n) (h n hn)
  refine (h𝒬.iff_of_iso ?_).1 h₁
  exact
    { hom := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl, fun hx ↦ hx⟩
      inv := ⟨⟨fun x ↦ ⟨x, hd.symm ▸ mem_univ x⟩, continuous_id.subtype_mk _⟩, fun _ _ ↦ rfl,
        fun hx ↦ hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- **The comparison theorem**: for a relative `Γ`-complex `(X, A)` of finite dimension such that
the spaces `E/H`, `H` an isotropy group of a cell, have the homology of a point, the projection
induces isomorphisms `Hⁿ(X/Γ, A/Γ; M) ≅ Hⁿ(E ×_Γ X, E ×_Γ A; M)`. -/
theorem bijective_orbitProj (L : RelGCWComplex Γ (univ : Set X) (A : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ)
    (h : ∀ n < d, ∀ j, HasPointHomology K (orbitRel.Quotient (L.isotropy n j) E)) (n : ℕ) :
    Function.Bijective (rel M (orbitProj E A) n) := by
  have h₁ := bijective_cohomology_of_quasiIso M
    ((orbitPair Γ).map ((timesProj E).app (subPair A))) (quasiIso_timesProj_complex E L hd h) n
  obtain ⟨e, he⟩ := exists_orbitPairIso (OrbitPairs.prodRight E A)
  obtain ⟨e', he'⟩ := exists_orbitPairIso A
  let p : (orbitPair Γ).obj (subPair (OrbitPairs.prodRight E A)) ⟶
    (orbitPair Γ).obj (subPair A) := (orbitPair Γ).map ((timesProj E).app (subPair A))
  have h₂ : e.hom ≫ orbitProj E A = p ≫ e'.hom := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
    refine (congrArg (TopPair.Hom.fst (orbitProj E A)) (he x)).trans ?_
    refine Eq.trans ?_ (he' (TopPair.Hom.fst p x)).symm
    refine (ConcreteCategory.congr_hom (TopPair.ofSubsetMap_fst _ _) x).trans ?_
    induction x using Quotient.inductionOn with | _ x
    rfl
  have h₃ (x) : rel M e.hom n (rel M (orbitProj E A) n x) = rel M p n (rel M e'.hom n x) :=
    (rel_rel _ _ n x).trans ((congrArg (fun φ ↦ rel M φ n x) h₂).trans (rel_rel _ _ n x).symm)
  have h₄ : Function.Bijective (rel M e.hom n ∘ rel M (orbitProj E A) n) := by
    rw [show rel M e.hom n ∘ rel M (orbitProj E A) n = rel M p n ∘ rel M e'.hom n from funext h₃]
    exact Function.Bijective.comp h₁ (bijective_rel_iso M e' n)
  exact (Function.Bijective.of_comp_iff' (bijective_rel_iso M e n) _).1 h₄

end Comparison

/-! ### The vanishing above the dimension -/

section Vanishing

variable {F : Type} [Field F] (M : ModuleCat.{0} F) {G X : Type} [Group G] [TopologicalSpace G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X] {A : SubMulAction G X}

/-- **The cohomology of the orbit pair of a relative complex** vanishes in the degrees above the
dimension: if `(X, A)` has only cells of dimension `< d`, then `Hⁿ(X/G, A/G; M) = 0` for
`n ≥ d`. -/
theorem subsingleton_cohomology_orbitSet (L : RelGCWComplex G (univ : Set X) (A : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ) {n : ℕ} (hn : d ≤ n) :
    Subsingleton (R M (pair (orbitSet A)) n) := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  let q := toOrbit G (X := X)
  obtain ⟨C, hC⟩ := L.exists_orbitRelCW
  have hu : q '' univ = univ := image_univ_of_surjective Quotient.mk_surjective
  have he : IsEmpty (RelCWComplex.cell (q '' (univ : Set X)) n) := ⟨fun j ↦ by
    have h₁ := RelCWComplex.disjoint_skeletonLT_openCell (C := q '' (univ : Set X)) (n := (d : ℕ∞))
      (j := j) (by exact_mod_cast hn)
    have h₂ := (hC d).trans ((congrArg (q '' ·) hd).trans hu)
    obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty (C := q '' (univ : Set X)) n j
    exact h₁.le_bot ⟨h₂ ▸ mem_univ x, hx⟩⟩
  have h₁ := TauCeti.isZero_singularHomology_complexBasePair_of_isEmpty_cell
    (q '' (univ : Set X)) (ModuleCat.of F F) n
  have h₀ : (RelCWComplex.skeletonLT (q '' (univ : Set X)) 0 : Set _) = orbitSet A := by
    refine (hC 0).trans ?_
    rw [L.skeletonLT_zero]
    rfl
  let f : TauCeti.complexBasePair (q '' (univ : Set X)) ⟶ pair (orbitSet A) :=
    TopPair.ofHom (Y := pair (orbitSet A)) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h₀ ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
  let e : (q '' (univ : Set X)) ≃ₜ orbitRel.Quotient G X :=
    (Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)
  have hf₁ : IsIso (TopPair.Hom.fst f) :=
    (TopCat.isoOfHomeo (X := TopCat.of (q '' (univ : Set X)))
      (Y := TopCat.of (orbitRel.Quotient G X)) e).isIso_hom
  have hf : IsIso f := TopPair.isIso_of_isIso_fst_of_surjective_snd _
    fun x ↦ ⟨⟨x.1, h₀.symm ▸ x.2⟩, rfl⟩
  have := Module.injective_of_isSemisimpleRing F M
  have : Injective M := Module.injective_object_of_injective_module F M
  let P := TauCeti.complexBasePair (q '' (univ : Set X))
  have h₂ : Subsingleton (R M P n) :=
    (TauCeti.ChainComplex.kroneckerEquiv F (P.singularChainComplex (ModuleCat.of F F)) M
      n).toEquiv.subsingleton_congr.2 ⟨h₁.eq_of_src⟩
  exact (bijective_rel_iso M (asIso f) n).1.subsingleton

end Vanishing

end TopComb.OrbitDimension
