module

public import TopComb.Cech.ClosedSubspace
public import TopComb.CechBorel.TrivialGroup

/-!
# Čech–Borel cohomology of the trivial group and connecting maps

For a trivial group the Čech–Borel cohomology of a pair is its Čech cohomology
(`TopComb.CechBorel.subsingletonIso`). This module compares the connecting maps.

* `TopComb.CechBorel.tripleCompare`: for a triple of complexes the map from the tuple cochains to
  the cochains on ordered chains is a morphism of short exact sequences;
* `TopComb.CechBorel.inComparison`: the induced map from the Čech–Borel cohomology of sets
  `B ⊆ A ⊆ X`, for a trivial group, to the Čech cohomology `Ȟⁿ_X(A, B; M)`;
* `TopComb.CechBorel.inComparison_connecting`: it commutes with the connecting maps to
  `Ȟⁿ⁺¹(X, A; M)`;
* `TopComb.CechBorel.trivialGroupIso_closedConnecting`: for a closed subset `S` of a Hausdorff
  space, `TopComb.CechBorel.trivialGroupIso` commutes with the connecting map
  `Ȟⁿ(S; M) → Ȟⁿ⁺¹(X, S; M)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AbstractSimplicialComplex TauCeti TopComb.Smith TopComb.Cech
  TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Diagram

/-- **A morphism of short exact sequences** is determined by its first two components. -/
def homOfShortExact {C : Type*} [Category* C] [Abelian C] {S T : ShortComplex C}
    (hS : S.ShortExact) (τ₁ : S.X₁ ⟶ T.X₁) (τ₂ : S.X₂ ⟶ T.X₂) (h : τ₁ ≫ T.f = S.f ≫ τ₂) :
    S ⟶ T :=
  haveI := hS.epi_g
  { τ₁ := τ₁
    τ₂ := τ₂
    τ₃ := hS.exact.gIsCokernel.desc (CokernelCofork.ofπ (τ₂ ≫ T.g)
      (by rw [← Category.assoc, ← h, Category.assoc, T.zero, comp_zero]))
    comm₁₂ := h
    comm₂₃ := (hS.exact.gIsCokernel.fac (CokernelCofork.ofπ (τ₂ ≫ T.g) _)
      WalkingParallelPair.one).symm }

/-- **Maps of quotients that agree on the total objects agree**: a diagram chase with an
epimorphism. -/
theorem eq_of_epi_of_squares {C : Type*} [Category* C] {S₂ S₃ T₂ T₃ S₂' S₃' T₂' T₃' : C}
    {g : S₂ ⟶ S₃} [Epi g] {r : T₂ ⟶ T₃} {t₂ : S₂ ⟶ T₂} {t₃ : S₃ ⟶ T₃} {g' : S₂' ⟶ S₃'}
    {r' : T₂' ⟶ T₃'} {t₂' : S₂' ⟶ T₂'} {t₃' : S₃' ⟶ T₃'} {s₂ : S₂ ⟶ S₂'} {s₃ : S₃ ⟶ S₃'}
    {c₂ : T₂ ⟶ T₂'} {c₃ : T₃ ⟶ T₃'} (h₁ : t₂ ≫ r = g ≫ t₃) (h₂ : t₂' ≫ r' = g' ≫ t₃')
    (h₃ : s₂ ≫ t₂' = t₂ ≫ c₂) (h₄ : g ≫ s₃ = s₂ ≫ g') (h₅ : r ≫ c₃ = c₂ ≫ r') :
    t₃ ≫ c₃ = s₃ ≫ t₃' := by
  rw [← cancel_epi g, ← Category.assoc, ← h₁, Category.assoc, h₅, ← Category.assoc, ← h₃,
    Category.assoc, h₂, ← Category.assoc, ← h₄, Category.assoc]

end Diagram

section Triple

variable {V W : Type u} [LinearOrder V] {G : Type} [Group G] [MulAction G W] [Subsingleton G]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {K : AbstractSimplicialComplex V}
  {L L' : PreAbstractSimplicialComplex V} {K' T T' : PreAbstractSimplicialComplex W} {e : W ≃ V}
  (he : VertexEquiv K L K' T e) (he' : VertexEquiv K L' K' T' e) (hL : L ≤ L') (hK : T' ≤ K')
  (hT : T ≤ T')

/-- The sequence of a triple of complexes in cochains on ordered chains. -/
abbrev orderedTripleSequence : ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ) :=
  (Smith.tripleShortComplex K R L L' hL).op.map (TauCeti.ChainComplex.linearYonedaFunctor R M)

/-- **The comparison of ordered cochains with tuple cochains commutes with the change of the
subcomplex.** -/
theorem orderedToTuple_comm :
    orderedToTuple (G := G) he' M ≫ (tripleShortComplex K' (trivialCoeff G M) hK hT).f =
      (orderedTripleSequence (K := K) (R := R) M hL).f ≫ orderedToTuple he M :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext
    fun φ => Subtype.ext (funext fun w => (congrArg (tupleEval φ) (funext fun i => by simp)).trans
      (tupleEval_map (.id K.toPreAbstractSimplicialComplex) (image_id_mem hL) φ (e ∘ w.1)
        (spans_iff_image_mem.1 (he.spans_iff.1 w.2))).symm))

/-- **The comparison of the sequences of a triple**: the morphism from the short exact sequence of
the cochains on ordered chains to that of the tuple cochains. -/
def tripleCompare : orderedTripleSequence (K := K) (R := R) M hL ⟶
    tripleShortComplex K' (trivialCoeff G M) hK hT :=
  homOfShortExact (tripleCochainShortExact M hL) (orderedToTuple he' M) (orderedToTuple he M)
    (orderedToTuple_comm M he he' hL hK hT)

end Triple

section Nerve

variable {G : Type} [Group G] [Subsingleton G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A B : Set X} (hBA : B ⊆ A) (n : ℕ)

omit [TopologicalSpace X] in
theorem smul_subset_of_subsingleton (A : Set X) (g : G) : g • A ⊆ A := by
  rw [Subsingleton.elim g 1, one_smul]

/-- The comparison of the sequences of the triple `(K(𝒰), K(𝒰|A), K(𝒰|B))` of a covering. -/
abbrev nerveCompare (𝒰 : GCovering G X) :
    orderedTripleSequence (K := 𝒰.nerve) (R := R) M (𝒰.subnerve_mono (k := .rel) hBA) ⟶
      tripleShortComplex (borelNerve 𝒰 Set.univ) (trivialCoeff G M)
        (borelNerve_mono 𝒰 (Set.subset_univ A)) (borelNerve_mono 𝒰 hBA) :=
  tripleCompare M (vertexEquiv_borelNerve 𝒰 B) (vertexEquiv_borelNerve 𝒰 A)
    (𝒰.subnerve_mono hBA) (borelNerve_mono 𝒰 (Set.subset_univ A)) (borelNerve_mono 𝒰 hBA)

/-- The comparison `Hⁿ(K(𝒰|A), K(𝒰|B); M) → Hⁿ` with the Borel nerve of a trivial group. -/
abbrev nerveInComparison (𝒰 : GCovering G X) :
    𝒰.tripleCohomology .rel hBA M n ⟶ nerveCohomology 𝒰 A B (trivialCoeff G M) n :=
  HomologicalComplex.homologyMap (nerveCompare M hBA 𝒰).τ₃ n

/-- The comparison on one covering commutes with the connecting maps. -/
theorem nerveInComparison_connecting (𝒰 : GCovering G X) :
    nerveInComparison M hBA n 𝒰 ≫ nerveConnecting (trivialCoeff G M) 𝒰 (Set.subset_univ A) hBA
        (smul_subset_of_subsingleton A) n =
      Smith.tripleCohomologyConnecting M (𝒰.subnerve_mono (k := .rel) hBA) n ≫
        (trivialNerveIso 𝒰 A M (n + 1)).inv :=
  (HomologicalComplex.HomologySequence.δ_naturality (nerveCompare M hBA 𝒰)
    (tripleCochainShortExact M (𝒰.subnerve_mono hBA)) (tripleShortExact _ _ _
      fun g _ _ => spans_borelNerve_smul (smul_subset_of_subsingleton A) g) n (n + 1) rfl).symm

/-- On one covering, for `A = X`, the comparison is the comparison of the pair. -/
theorem tripleInclusion_nerveInComparison (𝒰 : GCovering G X) :
    Smith.cohomologyMap (Smith.tripleInclusion R (𝒰.subnerve_mono (k := .rel)
      (Set.subset_univ B))) M n ≫ nerveInComparison M (Set.subset_univ B) n 𝒰 =
        (trivialNerveIso 𝒰 B M n).inv :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (congrArg
    (HomologicalComplex.homologyMap · n) (nerveCompare M (Set.subset_univ B) 𝒰).comm₂₃.symm)

variable {M}

/-- **The comparison on coverings commutes with the maps of projections** along `f`. -/
theorem nerveInComparison_naturality {𝒱 : GCovering G X} {𝒰 : GCovering G Y} {f : X → Y}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id G) f 𝒱 𝒰 p)
    {A' B' : Set Y} (hBA' : B' ⊆ A') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    nerveInComparison M hBA' n 𝒰 ≫ nerveMap hp hA hB (CoeffHom.id (trivialCoeff G M)) n =
      hp.isProjectionAlong.tripleCohomologyMap .rel hBA hBA' hA hB M n ≫
        nerveInComparison M hBA n 𝒱 := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  refine congrArg (HomologicalComplex.homologyMap · n) ?_
  have := (tripleCochainShortExact (K := 𝒰.nerve) M (𝒰.subnerve_mono (k := .rel) hBA')).epi_g
  let S := Smith.tripleShortComplexMap R (f := hp.isProjectionAlong.simplicialMap)
    (fun _ hs => hp.isProjectionAlong.image_mem_subnerve (k := .rel) hB hs)
    (fun _ hs => hp.isProjectionAlong.image_mem_subnerve (k := .rel) hA hs)
    (𝒱.subnerve_mono hBA) (𝒰.subnerve_mono hBA')
  have h₃ : (TauCeti.ChainComplex.linearYonedaFunctor R M).map S.τ₂.op ≫
      (nerveCompare M hBA 𝒱).τ₂ = (nerveCompare M hBA' 𝒰).τ₂ ≫
        cochainMap (MonoidHom.id G) (Prod.map p (MonoidHom.id G)) hp.map_borelVertex_smul
          (hp.carries (Set.subset_univ _)) (hp.carries hB) LinearMap.id (fun _ _ => rfl) :=
    HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext
      fun φ => Subtype.ext (funext fun w => tupleEval_map _ _ φ _
        (spans_iff_image_mem.1 ((vertexEquiv_borelNerve 𝒱 B).spans_iff.1 w.2))))
  have h₄ : (orderedTripleSequence M (𝒰.subnerve_mono (k := .rel) hBA')).g ≫
      (TauCeti.ChainComplex.linearYonedaFunctor R M).map S.τ₁.op =
        (TauCeti.ChainComplex.linearYonedaFunctor R M).map S.τ₂.op ≫
          (orderedTripleSequence M (𝒱.subnerve_mono (k := .rel) hBA)).g := by
    refine ((TauCeti.ChainComplex.linearYonedaFunctor R M).map_comp _ _).symm.trans
      (Eq.trans ?_ ((TauCeti.ChainComplex.linearYonedaFunctor R M).map_comp _ _))
    exact congrArg (TauCeti.ChainComplex.linearYonedaFunctor R M).map
      (congrArg Quiver.Hom.op S.comm₁₂)
  exact eq_of_epi_of_squares (nerveCompare M hBA' 𝒰).comm₂₃ (nerveCompare M hBA 𝒱).comm₂₃ h₃ h₄
    (HomologicalComplex.hom_ext _ _ fun _ => rfl)

variable (M)

/-- The comparison on the coverings, natural in the covering. -/
def inDiagramComparison : Cech.cohomologyInDiagram G X .rel hBA M n ⟶
    cohomologyInDiagram A B (trivialCoeff G M) n where
  app 𝒰 := nerveInComparison M hBA n 𝒰
  naturality _ _ h := (nerveInComparison_naturality hBA n
    (isBorelProjection_projection (leOfHom h)) hBA subset_rfl subset_rfl).symm

/-- **The comparison** `Ȟⁿ_X(A, B; M) → Ȟⁿ_G(A, B; M)` of the Čech cohomology of sets `B ⊆ A` in
`X` with the Čech–Borel cohomology of a trivial group. -/
def inComparison : Cech.cohomologyIn G X hBA M n ⟶ cohomologyIn A B (trivialCoeff G M) n :=
  colimMap (inDiagramComparison M hBA n)

@[reassoc]
theorem toCohomologyIn_inComparison (𝒰 : GCovering G X) :
    Cech.toCohomologyIn .rel hBA M n 𝒰 ≫ inComparison M hBA n =
      nerveInComparison M hBA n 𝒰 ≫ toCohomologyIn A B (trivialCoeff G M) n 𝒰 :=
  ι_colimMap _ _

/-- The inverse of `subsingletonIso` on the cohomology of a nerve. -/
@[reassoc]
theorem toCohomology_subsingletonIso_inv (𝒰 : GCovering G X) (A : Set X) :
    toCohomology .rel A M n 𝒰 ≫ (subsingletonIso A M n).inv =
      (trivialNerveIso 𝒰 A M n).inv ≫ toCohomologyIn Set.univ A (trivialCoeff G M) n 𝒰 := by
  rw [Iso.comp_inv_eq, Category.assoc, toCohomologyIn_subsingletonIso, Iso.inv_hom_id_assoc]

/-- **The comparison commutes with the connecting maps** to `Ȟⁿ⁺¹(X, A; M)`. -/
theorem inComparison_connecting :
    inComparison M hBA n ≫ cohomologyInConnecting (trivialCoeff G M) (Set.subset_univ A) hBA
        (smul_subset_of_subsingleton A) n =
      Cech.cohomologyInConnecting G .rel hBA M n ≫ (subsingletonIso A M (n + 1)).inv := by
  refine colimit.hom_ext fun 𝒰 => ?_
  change Cech.toCohomologyIn .rel hBA M n 𝒰 ≫ _ = Cech.toCohomologyIn .rel hBA M n 𝒰 ≫ _
  rw [toCohomologyIn_inComparison_assoc, toCohomologyIn_connecting,
    toCohomologyIn_cohomologyInConnecting_assoc, toCohomology_subsingletonIso_inv,
    ← Category.assoc, nerveInComparison_connecting, Category.assoc]

/-- **For `A = X` the comparison is the comparison of the pair.** -/
theorem cohomologyToIn_inComparison (B : Set X) :
    Cech.cohomologyToIn G .rel (Set.subset_univ B) M n ≫ inComparison M (Set.subset_univ B) n =
      (subsingletonIso B M n).inv := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  rw [toCohomology_cohomologyToIn_assoc, toCohomologyIn_inComparison,
    toCohomology_subsingletonIso_inv, ← Category.assoc, tripleInclusion_nerveInComparison]

/-- **Naturality of the comparison** for maps `f` with `f(A) ⊆ A'` and `f(B) ⊆ B'`. -/
theorem inComparison_naturality {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) {A' B' : Set Y} (hBA' : B' ⊆ A')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') :
    inComparison M hBA' n ≫ cohomologyInMap (MonoidHom.id G) hf hfe hA hB
        (CoeffHom.id (trivialCoeff G M)) n =
      Cech.cohomologyInMap .rel M n hf hfe hBA hBA' hA hB ≫ inComparison M hBA n := by
  refine colimit.hom_ext fun 𝒰 => ?_
  change Cech.toCohomologyIn .rel hBA' M n 𝒰 ≫ _ = Cech.toCohomologyIn .rel hBA' M n 𝒰 ≫ _
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.id G) hf hfe 𝒰
  rw [toCohomologyIn_inComparison_assoc, toCohomologyIn_cohomologyInMap hf hfe hp,
    toCohomologyIn_comp_cohomologyInMap_assoc hf hfe hp.isProjectionAlong,
    toCohomologyIn_inComparison, ← Category.assoc, ← Category.assoc,
    nerveInComparison_naturality hBA n hp]

end Nerve

section Closed

variable {X : Type u} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R]
  (S : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) (hS : IsClosed S)

/-- **The restriction to a closed subspace**, compared with the isomorphism `Ȟⁿ_X(S) ≅ Ȟⁿ(S)` of
Čech cohomology. -/
theorem cohomologyInIsoOfClosed_trivialGroupIso_inv :
    (cohomologyInIsoOfClosed S M n hS).hom ≫ (trivialGroupIso (∅ : Set S) M n).inv =
      inComparison M (Set.empty_subset S) n ≫
        cohomologyInMap (MonoidHom.id PUnit.{1}) continuous_subtype_val (fun _ _ => rfl)
          (fun x _ => x.2) (Set.empty_subset _) (CoeffHom.id (trivialCoeff PUnit.{1} M)) n := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  have h := cohomologyToIn_inComparison (G := PUnit.{1}) M n (∅ : Set S)
  rw [inComparison_naturality M (Set.empty_subset (Set.univ : Set S)) n continuous_subtype_val
    (fun _ _ => rfl) (Set.empty_subset S) (fun x _ => x.2) (Set.empty_subset _),
    cohomologyInIsoOfClosed, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  refine congrArg _ ?_
  rw [IsIso.inv_comp_eq]
  exact h.symm

/-- **The comparison commutes with the connecting map of a closed pair**: for a closed subset `S`
of a Hausdorff space `X`, the connecting map `Ȟⁿ(S; M) → Ȟⁿ⁺¹(X, S; M)` of Čech cohomology
corresponds to that of the Čech–Borel cohomology of the trivial group. -/
theorem trivialGroupIso_closedConnecting :
    (cohomologyInIsoOfClosed S M n hS).hom ≫ closedConnecting S M n hS ≫
        (trivialGroupIso S M (n + 1)).inv =
      inComparison M (Set.empty_subset S) n ≫ cohomologyInConnecting (trivialCoeff PUnit.{1} M)
        (Set.subset_univ S) (Set.empty_subset S) (smul_subset_of_subsingleton S) n := by
  rw [closedConnecting, Category.assoc, Iso.hom_inv_id_assoc, inComparison_connecting]
  rfl

end Closed

end TopComb.CechBorel
