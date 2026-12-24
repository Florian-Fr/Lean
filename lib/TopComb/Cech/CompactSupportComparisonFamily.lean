module

public import TopComb.Cech.SingularComparisonColimit
public import TopComb.Smith.TripleSequence
public import TopComb.Smith.TripleContiguity
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

@[expose] public section

/-!
# Čech and singular cohomology: the relative comparison map of an open covering

For a family `U : ι → Opens X` of open sets indexed by a linearly ordered type and a subset
`A ⊆ X`, the traces `A ∩ U i` form a family of open sets of `A` (`Cech.traceFamily`), whose
Čech–singular total complex includes into that of `U` (`Cech.traceTotalι`), degreewise as a direct
summand. The quotient `Tot(U) / Tot(U ∩ A)` (`Cech.relTotal`) maps

* to the chains `C(K(U), K(U|A))` of the nerve relative to the faces whose intersection meets `A`
  (`Cech.familyRelNerve`, `Cech.relNerveAugmentation`), and
* to the relative singular chains `C(X, A)` (`Cech.relSingularAugmentation`), by a
  quasi-isomorphism when `U` covers `X` (`Cech.quasiIso_relSingularAugmentation`).

The two maps give the relative comparison map `Hⁿ(K(U), K(U|A); M) → Hⁿ(X, A; M)`
(`Cech.familyRelComparison`), natural in maps of pairs (`Cech.familyRelComparison_naturality`),
and extending the absolute comparison map `Cech.familyComparison`
(`Cech.familyRelComparison_comp_cohomologyMap_pairπ`).

For `B ⊆ A`, the sequence `0 → Tot(U ∩ A) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ A)
→ 0` (`Cech.tripleTotalShortComplex`) maps to the sequence of the triple of nerves and to the
singular sequence of the triple `(X, A, B)`; this gives the comparison map
`Hⁿ(K(U|A), K(U|B); M) → Hⁿ(A, B; M)` (`Cech.familyTripleComparison`), and the comparison maps
commute with the three maps of the long exact sequences of the triples
(`Cech.tripleProjection_comp_familyRelComparison`,
`Cech.tripleInclusion_comp_familyTripleComparison`,
`Cech.tripleCohomologyConnecting_comp_familyRelComparison`). The squares follow from a general
statement on spans `Y ← X → Z` of chain complexes whose second leg induces isomorphisms in
cohomology (`Cech.spanComparison`, `Cech.cohomologyMap_comp_spanComparison`,
`Cech.δ_comp_spanComparison`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AbstractSimplicialComplex
open scoped Simplicial

namespace TopComb.Cech

section SplitMono

/-- **A map of coproducts given on the summands by split monomorphisms is a split
monomorphism**. -/
theorem isSplitMono_of_isColimit_cofan {C : Type*} [Category* C] {β : Type*} {f g : β → C}
    {c : Cofan f} {d : Cofan g} (hc : IsColimit c) (hd : IsColimit d) (φ : ∀ b, f b ⟶ g b)
    (hφ : ∀ b, IsSplitMono (φ b)) (ψ : c.pt ⟶ d.pt)
    (hψ : ∀ b, c.inj b ≫ ψ = φ b ≫ d.inj b) : IsSplitMono ψ :=
  IsSplitMono.mk' ⟨Cofan.IsColimit.desc hd fun b => retraction (φ b) ≫ c.inj b,
    Cofan.IsColimit.hom_ext hc _ _ fun b => by
      rw [reassoc_of% hψ b, Cofan.IsColimit.fac, IsSplitMono.id_assoc, Category.comp_id]⟩

/-- The chain map of a monomorphism of simplicial sets is degreewise a split monomorphism. -/
theorem isSplitMono_chainComplexMap_f {C : Type*} [Category* C] [HasCoproducts.{0} C]
    [Preadditive C] {S T : SSet.{0}} (t : S ⟶ T) [Mono t] (M : C) (n : ℕ) :
    IsSplitMono ((SSet.chainComplexMap t M).f n) :=
  TauCeti.isSplitMono_sigmaMap' (fun _ ↦ M) (t.app (op ⦋n⦌))
    ((mono_iff_injective _).1 inferInstance)

/-- **In a short exact sequence of chain complexes which is degreewise split, the third terms
are projective when the middle terms are**. -/
theorem projective_X₃_of_shortExact {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact) (n : ℕ)
    (hf : IsSplitMono (S.f.f n)) [Projective (S.X₂.X n)] : Projective (S.X₃.X n) := by
  have hSn := hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
  have : IsSplitEpi (S.g.f n) := hSn.isSplitMono_f_iff_isSplitEpi_g.1 hf
  exact Retract.projective ⟨section_ (S.g.f n), S.g.f n, IsSplitEpi.id _⟩

/-- **The cokernel sequence of a monomorphism is short exact**. -/
theorem shortExact_cokernel_of_mono {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

/-- **A short exact sequence of chain complexes with projective third terms is degreewise
split**. -/
theorem isSplitMono_f_of_projective {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact) (n : ℕ)
    [Projective (S.X₃.X n)] : IsSplitMono (S.f.f n) := by
  have hSn := hS.map_of_exact (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
  have : Epi (S.g.f n) := hSn.epi_g
  have : IsSplitEpi (S.g.f n) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 (S.X₃.X n)) (S.g.f n), Projective.factorThru_comp _ _⟩
  exact hSn.isSplitMono_f_iff_isSplitEpi_g.2 this

/-- **The map of short complexes into a short exact sequence** given by its second and third
components: the first component is the induced map into the kernel. -/
def shortComplexHomOfShortExact {C : Type*} [Category* C] [Abelian C] {S₁ S₂ : ShortComplex C}
    (hS₂ : S₂.ShortExact) (τ₂ : S₁.X₂ ⟶ S₂.X₂) (τ₃ : S₁.X₃ ⟶ S₂.X₃)
    (comm : τ₂ ≫ S₂.g = S₁.g ≫ τ₃) : S₁ ⟶ S₂ :=
  haveI := hS₂.mono_f
  { τ₁ := hS₂.exact.lift (S₁.f ≫ τ₂) (by rw [Category.assoc, comm, ← Category.assoc, S₁.zero,
      zero_comp])
    τ₂ := τ₂
    τ₃ := τ₃
    comm₁₂ := hS₂.exact.lift_f _ _
    comm₂₃ := comm }

end SplitMono

section Span

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The comparison map of a span** `Y ← X → Z` of chain complexes whose second leg induces an
isomorphism in cohomology: `Hⁿ(Hom(Y, M)) → Hⁿ(Hom(X, M)) ≅ Hⁿ(Hom(Z, M))`. -/
def spanComparison {X Y Z : ChainComplex (ModuleCat.{0} R) ℕ} (φ : X ⟶ Y) (ψ : X ⟶ Z)
    [IsIso (Smith.cohomologyMap ψ M n)] :
    (Y.linearYonedaObj R M).homology n ⟶ (Z.linearYonedaObj R M).homology n :=
  Smith.cohomologyMap φ M n ≫ inv (Smith.cohomologyMap ψ M n)

/-- **Naturality of the comparison maps of spans**: a map of spans gives a commutative square. -/
theorem cohomologyMap_comp_spanComparison {X Y Z X' Y' Z' : ChainComplex (ModuleCat.{0} R) ℕ}
    (φ : X ⟶ Y) (ψ : X ⟶ Z) (φ' : X' ⟶ Y') (ψ' : X' ⟶ Z') (a : X ⟶ X') (b : Y ⟶ Y')
    (c : Z ⟶ Z') (hb : a ≫ φ' = φ ≫ b) (hc : a ≫ ψ' = ψ ≫ c)
    [IsIso (Smith.cohomologyMap ψ M n)] [IsIso (Smith.cohomologyMap ψ' M n)] :
    Smith.cohomologyMap b M n ≫ spanComparison M n φ ψ =
      spanComparison M n φ' ψ' ≫ Smith.cohomologyMap c M n := by
  have h1 := congrArg (fun χ => Smith.cohomologyMap χ M n) hb
  have h2 := congrArg (fun χ => Smith.cohomologyMap χ M n) hc
  simp only [Smith.cohomologyMap_comp] at h1 h2
  rw [spanComparison, spanComparison, ← Category.assoc, ← h1, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, reassoc_of% h2, IsIso.hom_inv_id, Category.comp_id]

/-- **The comparison maps of spans of short exact sequences commute with the connecting maps**
of the dual sequences. -/
theorem δ_comp_spanComparison {T N S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)}
    (α : T ⟶ N) (β : T ⟶ S)
    (hT : (T.op.map (TauCeti.ChainComplex.linearYonedaFunctor R M)).ShortExact)
    (hN : (N.op.map (TauCeti.ChainComplex.linearYonedaFunctor R M)).ShortExact)
    (hS : (S.op.map (TauCeti.ChainComplex.linearYonedaFunctor R M)).ShortExact)
    [IsIso (Smith.cohomologyMap β.τ₁ M n)] [IsIso (Smith.cohomologyMap β.τ₃ M (n + 1))] :
    hN.δ n (n + 1) rfl ≫ spanComparison M (n + 1) α.τ₃ β.τ₃ =
      spanComparison M n α.τ₁ β.τ₁ ≫ hS.δ n (n + 1) rfl := by
  have hα := Smith.cohomology_δ_naturality M α hT hN n
  have hβ := Smith.cohomology_δ_naturality M β hT hS n
  let e₁ := asIso (Smith.cohomologyMap β.τ₁ M n)
  let e₃ := asIso (Smith.cohomologyMap β.τ₃ M (n + 1))
  have key : hT.δ n (n + 1) rfl ≫ e₃.inv = e₁.inv ≫ hS.δ n (n + 1) rfl :=
    (Iso.comp_inv_eq e₃).2 (((Iso.eq_inv_comp e₁).2 hβ.symm).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

end Span

section Trace

variable {X : TopCat.{0}} {ι : Type} (U : ι → Opens X)

/-- **The traces of a family of open sets on a subset** `A`: the open sets `A ∩ U i` of `A`. -/
def traceFamily (A : Set X) (i : ι) : Opens (TopCat.of A) :=
  ⟨Subtype.val ⁻¹' (U i : Set X), (U i).2.preimage continuous_subtype_val⟩

/-- The inclusion of a subset, as a map of spaces. -/
abbrev subsetInclusion (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of `A` carries the trace `A ∩ U i` into `U i`. -/
theorem mapsTo_traceFamily (A : Set X) (i : ι) :
    Set.MapsTo (subsetInclusion A) (traceFamily U A i : Set (TopCat.of A)) (U i : Set X) :=
  fun _ h => h

variable {U} in
/-- The traces of a covering of `X` on `A` cover `A`. -/
theorem iUnion_traceFamily (A : Set X) (hU : ⋃ i, (U i : Set X) = Set.univ) :
    ⋃ i, (traceFamily U A i : Set (TopCat.of A)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU ▸ Set.mem_univ x.1)
  exact Set.mem_iUnion.2 ⟨i, hi⟩

variable [LinearOrder ι] (R : Type) [CommRing R]

/-- **The Čech–singular total complex of a family of open sets**. -/
abbrev familyTotal {Y : TopCat.{0}} (V : ι → Opens Y) : ChainComplex (ModuleCat.{0} R) ℕ :=
  (familyDoubleComplex V R).total (ComplexShape.down ℕ)

/-- **The inclusion of the total complex of the traces on `A`** into the total complex of `U`. -/
def traceTotalι (A : Set X) : familyTotal R (traceFamily U A) ⟶ familyTotal R U :=
  TauCeti.cechTotalMap (traceFamily U A) U (subsetInclusion A) (mapsTo_traceFamily U A)
    (ModuleCat.of R R)

omit [LinearOrder ι] in
/-- The restriction `U_s → V_s` of an injective map is injective. -/
theorem mono_infMap {Y : TopCat.{0}} (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) (hinj : Function.Injective f) (s : Finset ι) :
    Mono (infMap U V f hf s) :=
  (TopCat.mono_iff_injective _).2 fun _ _ h =>
    Subtype.ext (hinj (congrArg Subtype.val h :))

/-- **The map of total complexes of an injective map is degreewise split mono**. -/
theorem isSplitMono_cechTotalMap_f {Y : TopCat.{0}} (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) (hinj : Function.Injective f) (n : ℕ) :
    IsSplitMono ((TauCeti.cechTotalMap U V f hf (ModuleCat.of R R)).f n) := by
  have hsum (p q : ℕ) : IsSplitMono
      (((TauCeti.cechDoubleComplexMap U V f hf (ModuleCat.of R R)).f p).f q) := by
    have (s : {s : Finset ι // s.card = p + 1}) : IsSplitMono
        (((TauCeti.cechSingularChainsMap U V f hf (ModuleCat.of R R)).app (op s.1)).f q) := by
      rw [TauCeti.cechSingularChainsMap_app_eq U V f hf _ s.1 (infMap U V f hf s.1)
        (by ext; rfl)]
      have := mono_infMap U V f hf hinj s.1
      exact isSplitMono_chainComplexMap_f _ _ q
    exact isSplitMono_of_isColimit_cofan
      (TauCeti.isColimitCechDoubleComplexXCofan U (ModuleCat.of R R) p q)
      (TauCeti.isColimitCechDoubleComplexXCofan V (ModuleCat.of R R) p q)
      (fun s => ((TauCeti.cechSingularChainsMap U V f hf (ModuleCat.of R R)).app (op s.1)).f q)
      this _ fun s => HomologicalComplex.congr_hom (TauCeti.ι_cechDoubleComplexMap_f U V f hf _ s) q
  exact isSplitMono_of_isColimit_cofan (GradedObject.isColimitCofanMapObj _ _ n)
    (GradedObject.isColimitCofanMapObj _ _ n) (fun i => _) (fun i => hsum i.1.1 i.1.2) _ fun i =>
      TauCeti.ιTotal_cechTotalMap_f U V f hf _ i.1.1 i.1.2 n i.2

/-- The inclusion of the total complex of the traces is degreewise split. -/
instance (A : Set X) (n : ℕ) : IsSplitMono ((traceTotalι U R A).f n) :=
  isSplitMono_cechTotalMap_f _ R U _ _ Subtype.val_injective n

end Trace

section Pair

variable {X : TopCat.{0}} {ι : Type} (U : ι → Opens X)

/-- **The faces of the nerve of a family whose intersection meets a subset** `A`. -/
def familyRelNerve (A : Set X) : PreAbstractSimplicialComplex (FamilyVertex U) where
  faces := {t | t.Nonempty ∧ ((⋂ i ∈ t, (U i.1 : Set X)) ∩ A).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hs, x, hx, hxA⟩ =>
    ⟨hs, fun _ hts ht =>
      ⟨ht, x, Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hx i (hts hi), hxA⟩⟩

/-- Membership in the faces meeting `A`. -/
theorem mem_familyRelNerve {A : Set X} {t : Finset (FamilyVertex U)} :
    t ∈ familyRelNerve U A ↔ t.Nonempty ∧ ((⋂ i ∈ t, (U i.1 : Set X)) ∩ A).Nonempty :=
  Iff.rfl

/-- The faces meeting `B` meet `A` for `B ⊆ A`. -/
theorem familyRelNerve_mono {A B : Set X} (h : B ⊆ A) :
    familyRelNerve U B ≤ familyRelNerve U A :=
  fun _ ⟨hs, x, hx, hxB⟩ => ⟨hs, x, hx, h hxB⟩

variable [LinearOrder ι] (R : Type) [CommRing R]

/-- The map of nerves of the traces on `A` sends every face into the faces meeting `A`. -/
theorem familyNerveMap_trace_mem (A : Set X) {t : Finset (FamilyVertex (traceFamily U A))}
    (ht : t ∈ familyNerve (traceFamily U A)) :
    t.image (familyNerveMap (traceFamily U A) U (subsetInclusion A)
      (mapsTo_traceFamily U A)) ∈ familyRelNerve U A := by
  obtain ⟨hne, x, hx⟩ := ht
  refine ⟨hne.image _, x.1, ?_, x.2⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hx i hi

/-- **A simplicial map sending every face into `L'` induces the zero chain map** to
`C(K', L')`. -/
theorem relChainComplexMap_eq_zero {κ κ' : Type} [LinearOrder κ] [LinearOrder κ']
    {K : AbstractSimplicialComplex κ} {L : PreAbstractSimplicialComplex κ}
    {K' : AbstractSimplicialComplex κ'} {L' : PreAbstractSimplicialComplex κ'}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset κ⦄, s ∈ L → s.image f ∈ L')
    (hK : ∀ ⦃s : Finset κ⦄, s ∈ K → s.image f ∈ L') :
    Smith.relChainComplexMap R f hf = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext fun c r => ?_
  change Smith.RelChain.proj R L' n (TauCeti.OrderedSimplicialChain.map R f n
    (Smith.RelChain.incl R n (Finsupp.single c r))) = 0
  rw [Smith.RelChain.incl_single]
  exact Smith.RelChain.proj_map_single_of_mem (L := K.toPreAbstractSimplicialComplex) f hK
    c.cell.1.2 r

/-- **The relative Čech–singular total complex** `Tot(U) / Tot(U ∩ A)`. -/
abbrev relTotal (A : Set X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  cokernel (traceTotalι U R A)

/-- The sequence `0 → Tot(U ∩ A) → Tot(U) → Tot(U) / Tot(U ∩ A) → 0`. -/
abbrev relTotalShortComplex (A : Set X) : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition (traceTotalι U R A))

/-- The inclusion of the total complex of the traces is a monomorphism. -/
instance (A : Set X) : Mono (traceTotalι U R A) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

/-- The sequence `0 → Tot(U ∩ A) → Tot(U) → Tot(U) / Tot(U ∩ A) → 0` is short exact. -/
theorem relTotalShortComplex_shortExact (A : Set X) :
    (relTotalShortComplex U R A).ShortExact :=
  shortExact_cokernel_of_mono _

/-- The terms of the relative total complex are projective. -/
instance projective_relTotal_X (A : Set X) (n : ℕ) : Projective ((relTotal U R A).X n) :=
  have := projective_familyTotal_X U R n
  projective_X₃_of_shortExact (relTotalShortComplex_shortExact U R A) n
    (inferInstanceAs (IsSplitMono ((traceTotalι U R A).f n)))

/-- **The augmentation of the relative total complex onto the relative chains of the nerve**
`C(K(U), K(U|A))`. -/
def relNerveAugmentation (A : Set X) :
    relTotal U R A ⟶ Smith.relChainComplex (familyNerve U) (familyRelNerve U A) R :=
  cokernel.desc _ (familyAugmentation U R ≫ Smith.tripleProjection (K := familyNerve U) R
    (L := ⊥) (L' := familyRelNerve U A) bot_le) (by
      rw [traceTotalι, ← Category.assoc, cechTotalMap_comp_familyAugmentation, Category.assoc,
        Smith.tripleProjection, Smith.relChainComplexMap_comp_eq R
          (h := familyNerveMap _ U (subsetInclusion A) (mapsTo_traceFamily U A))
          (hh := fun _ h => (h : False).elim)
          (hgf := fun _ => PreAbstractSimplicialComplex.SimplicialMap.id_apply _),
        relChainComplexMap_eq_zero R _ _ fun _ ht => familyNerveMap_trace_mem U A ht, comp_zero])

/-- The quotient map `C(X) → C(X, A)` of singular chains. -/
abbrev pairπ (A : Set X) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).obj X ⟶ (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R) :=
  (TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R)

omit [LinearOrder ι] in
/-- The singular chains of `A` vanish in the relative singular chains of `(X, A)`. -/
theorem chainComplexMap_comp_pairπ (A : Set X) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).map (subsetInclusion A) ≫ pairπ R A = 0 :=
  TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset A) (ModuleCat.of R R)

/-- **The augmentation of the relative total complex onto the relative singular chains**
`C(X, A)`. -/
def relSingularAugmentation (A : Set X) :
    relTotal U R A ⟶ (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R) :=
  cokernel.desc _ (TauCeti.cechTotalAugmentation U (ModuleCat.of R R) ≫ pairπ R A) (by
      rw [traceTotalι, ← Category.assoc, TauCeti.cechTotalMap_comp_cechTotalAugmentation,
        Category.assoc, chainComplexMap_comp_pairπ, comp_zero])

/-- **The map from the sequence of the total complexes to the singular sequence of `(X, A)`**:
the augmentations of the traces on `A`, of `U`, and of the relative total complex. -/
def relSingularShortComplexMap (A : Set X) :
    relTotalShortComplex U R A ⟶
      (TopPair.ofSubset A).singularChainComplexShortComplex (ModuleCat.of R R) where
  τ₁ := TauCeti.cechTotalAugmentation (traceFamily U A) (ModuleCat.of R R)
  τ₂ := TauCeti.cechTotalAugmentation U (ModuleCat.of R R)
  τ₃ := relSingularAugmentation U R A
  comm₁₂ := (TauCeti.cechTotalMap_comp_cechTotalAugmentation _ _ _ _ _).symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- **The relative augmentation onto the singular chains of `(X, A)` is a quasi-isomorphism**
for a covering `U`. -/
theorem quasiIso_relSingularAugmentation (A : Set X) (hU : ⋃ i, (U i : Set X) = Set.univ) :
    QuasiIso (relSingularAugmentation U R A) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (relSingularShortComplexMap U R A)
    (relTotalShortComplex_shortExact U R A)
    (TopPair.shortExact_singularChainComplexShortComplex _ _)
    (TauCeti.quasiIso_cechTotalAugmentation (traceFamily U A) (ModuleCat.of R R)
      (iUnion_traceFamily A hU))
    (TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hU)

omit [LinearOrder ι] in
/-- The relative singular chains are projective. -/
theorem projective_pair_X (A : Set X) (n : ℕ) :
    Projective (((TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R)).X n) :=
  have := projective_singular_X (X := X) R n
  SSetPair.projective_chainComplex_X _ _ n

/-- **The relative Čech–singular total complex of a covering computes relative singular
cohomology**. -/
theorem isIso_cohomologyMap_relSingularAugmentation (A : Set X) (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    IsIso (Smith.cohomologyMap (relSingularAugmentation U R A) M n) := by
  have := quasiIso_relSingularAugmentation U R A hU
  have := projective_pair_X R A
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (relSingularAugmentation U R A) R M
  exact (inferInstance : IsIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map (relSingularAugmentation U R A).op) n))

/-- **The relative comparison map of an open covering**:
`Hⁿ(K(U), K(U|A); M) → Hⁿ(X, A; M)`. -/
def familyRelComparison (A : Set X) (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.relCohomology (familyNerve U) (familyRelNerve U A) R M n ⟶
      (TopPair.ofSubset A).singularCohomology (ModuleCat.of R R) R M n :=
  have := isIso_cohomologyMap_relSingularAugmentation U R A M n hU
  spanComparison M n (relNerveAugmentation U R A) (relSingularAugmentation U R A)

end Pair

section PairNaturality

variable {X Y : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (V : ι → Opens Y)
  (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) {A : Set X} {B : Set Y} (hAB : Set.MapsTo f A B)
  (R : Type) [CommRing R]

/-- The restriction `A → B` of a map carrying `A` into `B`. -/
abbrev restrictSubsetMap : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨hAB.restrict, f.hom.continuous.restrict hAB⟩

omit [LinearOrder ι] in
include hf in
/-- The restriction `A → B` of `f` carries the traces of `U` on `A` into those of `V` on `B`. -/
theorem mapsTo_traceFamily_restrict (i : ι) :
    Set.MapsTo (restrictSubsetMap f hAB) (traceFamily U A i : Set (TopCat.of A))
      (traceFamily V B i : Set (TopCat.of B)) :=
  fun _ hx => hf i hx

/-- Equal maps induce equal maps of total complexes. -/
theorem cechTotalMap_congr {Z W : TopCat.{0}} (U' : ι → Opens Z) (V' : ι → Opens W)
    {g g' : Z ⟶ W} (h : g = g') (hg : ∀ i, Set.MapsTo g (U' i) (V' i))
    (hg' : ∀ i, Set.MapsTo g' (U' i) (V' i)) :
    TauCeti.cechTotalMap U' V' g hg (ModuleCat.of R R) =
      TauCeti.cechTotalMap U' V' g' hg' (ModuleCat.of R R) := by
  subst h
  rfl

/-- The maps of total complexes of `f` and of its restriction commute with the inclusions of the
traces. -/
theorem traceTotalι_comp_cechTotalMap :
    TauCeti.cechTotalMap (traceFamily U A) (traceFamily V B) (restrictSubsetMap f hAB)
        (mapsTo_traceFamily_restrict U V f hf hAB) (ModuleCat.of R R) ≫ traceTotalι V R B =
      traceTotalι U R A ≫ TauCeti.cechTotalMap U V f hf (ModuleCat.of R R) := by
  rw [traceTotalι, traceTotalι, ← TauCeti.cechTotalMap_comp, ← TauCeti.cechTotalMap_comp]
  exact cechTotalMap_congr R _ _ rfl _ _

/-- **The map of relative total complexes** `Tot(U) / Tot(U ∩ A) → Tot(V) / Tot(V ∩ B)`. -/
def relTotalMap : relTotal U R A ⟶ relTotal V R B :=
  cokernel.map _ _ _ _ (traceTotalι_comp_cechTotalMap U V f hf hAB R).symm

/-- The map of relative total complexes on the total complex of `U`. -/
@[reassoc (attr := simp)]
theorem π_relTotalMap :
    cokernel.π (traceTotalι U R A) ≫ relTotalMap U V f hf hAB R =
      TauCeti.cechTotalMap U V f hf (ModuleCat.of R R) ≫ cokernel.π (traceTotalι V R B) :=
  cokernel.π_desc _ _ _

include hAB in
/-- The map of nerves of `f` sends the faces meeting `A` to faces meeting `B`. -/
theorem familyNerveMap_mem_familyRelNerve {t : Finset (FamilyVertex U)}
    (ht : t ∈ familyRelNerve U A) : t.image (familyNerveMap U V f hf) ∈ familyRelNerve V B := by
  obtain ⟨hne, x, hx, hxA⟩ := ht
  refine ⟨hne.image _, f x, ?_, hAB hxA⟩
  simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
  rintro _ ⟨i, hi, rfl⟩
  exact hf i.1 (hx i hi)

/-- **Naturality of the augmentation onto the relative nerve chains**. -/
theorem relTotalMap_comp_relNerveAugmentation :
    relTotalMap U V f hf hAB R ≫ relNerveAugmentation V R B =
      relNerveAugmentation U R A ≫ Smith.relChainComplexMap R (familyNerveMap U V f hf)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hAB ht) := by
  refine coequalizer.hom_ext ?_
  rw [π_relTotalMap_assoc, relNerveAugmentation, relNerveAugmentation, cokernel.π_desc,
    cokernel.π_desc_assoc, ← Category.assoc, cechTotalMap_comp_familyAugmentation,
    Category.assoc, Category.assoc, Smith.tripleProjection, Smith.tripleProjection,
    Smith.relChainComplexMap_comp_eq R (h := familyNerveMap U V f hf)
      (hh := fun _ h => (h : False).elim)
      (hgf := fun _ => PreAbstractSimplicialComplex.SimplicialMap.id_apply _),
    Smith.relChainComplexMap_comp_eq R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
      (g := familyNerveMap U V f hf) (h := familyNerveMap U V f hf)
      (hh := fun _ h => (h : False).elim)
      (hgf := fun _ => congrArg (familyNerveMap U V f hf)
        (PreAbstractSimplicialComplex.SimplicialMap.id_apply _))]

/-- **Naturality of the augmentation onto the relative singular chains**. -/
theorem relTotalMap_comp_relSingularAugmentation :
    relTotalMap U V f hf hAB R ≫ relSingularAugmentation V R B =
      relSingularAugmentation U R A ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hAB) (ModuleCat.of R R) := by
  refine coequalizer.hom_ext ?_
  rw [π_relTotalMap_assoc, relSingularAugmentation, relSingularAugmentation, cokernel.π_desc,
    cokernel.π_desc_assoc, ← Category.assoc, TauCeti.cechTotalMap_comp_cechTotalAugmentation,
    Category.assoc, Category.assoc]
  have h := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap f hAB)
    (ModuleCat.of R R)
  rw [TopPair.ofSubsetMap_fst] at h
  exact congrArg (_ ≫ ·) h

/-- **Naturality of the relative comparison map** of open coverings. -/
theorem familyRelComparison_naturality (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set Y) = Set.univ) :
    Smith.cohomologyMap (Smith.relChainComplexMap R (familyNerveMap U V f hf)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hAB ht)) M n ≫
        familyRelComparison U R A M n hU =
      familyRelComparison V R B M n hV ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hAB) n := by
  have := isIso_cohomologyMap_relSingularAugmentation U R A M n hU
  have := isIso_cohomologyMap_relSingularAugmentation V R B M n hV
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ _ _ _
    (relTotalMap_comp_relNerveAugmentation U V f hf hAB R)
    (relTotalMap_comp_relSingularAugmentation U V f hf hAB R)

end PairNaturality

end TopComb.Cech

namespace TopComb.Cech

section Triple

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (R : Type) [CommRing R]
  {A B : Set X} (hBA : B ⊆ A)

/-- The inclusion `B → A` of subsets, as a map of spaces. -/
abbrev subsetInclusionOf : TopCat.of B ⟶ TopCat.of A :=
  TopCat.ofHom (ContinuousMap.inclusion hBA)

omit [LinearOrder ι] in
/-- The inclusion `B → A` carries the traces on `B` into the traces on `A`. -/
theorem mapsTo_traceFamily_inclusion (i : ι) :
    Set.MapsTo (subsetInclusionOf hBA) (traceFamily U B i : Set (TopCat.of B))
      (traceFamily U A i : Set (TopCat.of A)) :=
  fun _ h => h

/-- **The inclusion of the total complex of the traces on `B`** into that of the traces on `A`. -/
def traceTotalMap : familyTotal R (traceFamily U B) ⟶ familyTotal R (traceFamily U A) :=
  TauCeti.cechTotalMap (traceFamily U B) (traceFamily U A) (subsetInclusionOf hBA)
    (mapsTo_traceFamily_inclusion U hBA) (ModuleCat.of R R)

/-- The inclusion of the total complexes of traces is degreewise split. -/
instance (n : ℕ) : IsSplitMono ((traceTotalMap U R hBA).f n) :=
  isSplitMono_cechTotalMap_f _ R _ _ _ (Set.inclusion_injective hBA) n

/-- The inclusion of the total complexes of traces is a monomorphism. -/
instance : Mono (traceTotalMap U R hBA) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

/-- The inclusions of the total complexes of traces are compatible. -/
@[reassoc (attr := simp)]
theorem traceTotalMap_comp_traceTotalι :
    traceTotalMap U R hBA ≫ traceTotalι U R A = traceTotalι U R B := by
  rw [traceTotalMap, traceTotalι, traceTotalι, ← TauCeti.cechTotalMap_comp]
  exact cechTotalMap_congr R _ _ rfl _ _

/-- **The total complex of the pair of traces** `Tot(U ∩ A) / Tot(U ∩ B)`. -/
abbrev innerTotal : ChainComplex (ModuleCat.{0} R) ℕ :=
  cokernel (traceTotalMap U R hBA)

/-- The terms of the total complex of a pair of traces are projective. -/
instance projective_innerTotal_X (n : ℕ) : Projective ((innerTotal U R hBA).X n) :=
  have := projective_familyTotal_X (traceFamily U A) R n
  projective_X₃_of_shortExact (shortExact_cokernel_of_mono (traceTotalMap U R hBA)) n
    (inferInstanceAs (IsSplitMono ((traceTotalMap U R hBA).f n)))

/-- The map `Tot(U ∩ A) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ B)`. -/
def innerToRel : innerTotal U R hBA ⟶ relTotal U R B :=
  cokernel.desc _ (traceTotalι U R A ≫ cokernel.π (traceTotalι U R B)) (by
    rw [traceTotalMap_comp_traceTotalι_assoc, cokernel.condition])

/-- The map `Tot(U) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ A)`. -/
def relToRel : relTotal U R B ⟶ relTotal U R A :=
  cokernel.desc _ (cokernel.π (traceTotalι U R A)) (by
    rw [← traceTotalMap_comp_traceTotalι U R hBA, Category.assoc, cokernel.condition, comp_zero])

/-- The map `innerToRel` on the total complex of the traces on `A`. -/
@[reassoc (attr := simp)]
theorem π_innerToRel :
    cokernel.π (traceTotalMap U R hBA) ≫ innerToRel U R hBA =
      traceTotalι U R A ≫ cokernel.π (traceTotalι U R B) :=
  cokernel.π_desc _ _ _

/-- The map `relToRel` on the total complex of `U`. -/
@[reassoc (attr := simp)]
theorem π_relToRel :
    cokernel.π (traceTotalι U R B) ≫ relToRel U R hBA = cokernel.π (traceTotalι U R A) :=
  cokernel.π_desc _ _ _

/-- **The sequence of the triple of total complexes**
`0 → Tot(U ∩ A) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ B) → Tot(U) / Tot(U ∩ A) → 0`. -/
abbrev tripleTotalShortComplex : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (innerToRel U R hBA) (relToRel U R hBA) (by
    refine coequalizer.hom_ext ?_
    rw [π_innerToRel_assoc, π_relToRel, cokernel.condition, comp_zero])

/-- The sequence of the triple of total complexes is short exact. -/
theorem tripleTotalShortComplex_shortExact : (tripleTotalShortComplex U R hBA).ShortExact :=
  TauCeti.shortExact_of_isColimit_cokernelCofork (traceTotalMap_comp_traceTotalι U R hBA)
    inferInstance (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernelIsCokernel _)
    (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)

/-- The sequence of the triple of total complexes is degreewise split. -/
instance (n : ℕ) : IsSplitMono ((tripleTotalShortComplex U R hBA).f.f n) :=
  isSplitMono_f_of_projective (tripleTotalShortComplex_shortExact U R hBA) n

/-- The augmentations onto the chains of the nerve commute with the maps of the triple. -/
theorem relToRel_comp_relNerveAugmentation :
    relToRel U R hBA ≫ relNerveAugmentation U R A =
      relNerveAugmentation U R B ≫ Smith.tripleProjection (K := familyNerve U) R
        (familyRelNerve_mono U hBA) := by
  refine coequalizer.hom_ext ?_
  rw [π_relToRel_assoc, relNerveAugmentation, relNerveAugmentation, cokernel.π_desc,
    cokernel.π_desc_assoc, Category.assoc, Smith.tripleProjection, Smith.tripleProjection,
    Smith.tripleProjection, Smith.relChainComplexMap_comp_eq R
      (h := PreAbstractSimplicialComplex.SimplicialMap.id _)
      (hh := fun _ h => (h : False).elim)
      (hgf := fun _ => PreAbstractSimplicialComplex.SimplicialMap.id_apply _)]

/-- **The map from the sequence of the triple of total complexes to the sequence of the triple
of nerves** `0 → C(K(U|A), K(U|B)) → C(K(U), K(U|B)) → C(K(U), K(U|A)) → 0`. -/
def tripleNerveMap : tripleTotalShortComplex U R hBA ⟶
    Smith.tripleShortComplex (familyNerve U) R (familyRelNerve U B) (familyRelNerve U A)
      (familyRelNerve_mono U hBA) :=
  shortComplexHomOfShortExact (Smith.tripleShortComplex_shortExact R _)
    (relNerveAugmentation U R B) (relNerveAugmentation U R A)
    (relToRel_comp_relNerveAugmentation U R hBA).symm

/-- The map `C(X, B) → C(X, A)` of relative singular chains. -/
abbrev singularPairMap :
    (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R) ⟶
      (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R) :=
  TopPair.singularChainComplexMap (TauCeti.TopTriple.totalToOuter.app
    (TauCeti.TopTriple.ofSubset hBA)) (ModuleCat.of R R)

omit [LinearOrder ι] in
/-- The quotient maps to the relative singular chains commute with `C(X, B) → C(X, A)`. -/
@[reassoc]
theorem pairπ_comp_singularPairMap : pairπ R B ≫ singularPairMap R hBA = pairπ R A :=
  TauCeti.TopTriple.singularChainComplexπ_comp_totalToOuter (TauCeti.TopTriple.ofSubset hBA)
    (ModuleCat.of R R)

/-- The augmentations onto the singular chains commute with the maps of the triple. -/
theorem relToRel_comp_relSingularAugmentation :
    relToRel U R hBA ≫ relSingularAugmentation U R A =
      relSingularAugmentation U R B ≫ singularPairMap R hBA := by
  refine coequalizer.hom_ext ?_
  rw [π_relToRel_assoc, relSingularAugmentation, relSingularAugmentation, cokernel.π_desc,
    cokernel.π_desc_assoc, Category.assoc, pairπ_comp_singularPairMap]

/-- **The map from the sequence of the triple of total complexes to the singular sequence of the
triple** `(X, A, B)`. -/
def tripleSingularMap : tripleTotalShortComplex U R hBA ⟶
    (TauCeti.TopTriple.ofSubset hBA).singularChainComplexShortComplex (ModuleCat.of R R) :=
  shortComplexHomOfShortExact (TauCeti.TopTriple.shortExact_singularChainComplexShortComplex _ _)
    (relSingularAugmentation U R B) (relSingularAugmentation U R A)
    (relToRel_comp_relSingularAugmentation U R hBA).symm

/-- The augmentation of the pair of traces onto the singular chains of `(A, B)` is a
quasi-isomorphism for a covering `U`. -/
theorem quasiIso_tripleSingularMap_τ₁ (hU : ⋃ i, (U i : Set X) = Set.univ) :
    QuasiIso (tripleSingularMap U R hBA).τ₁ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₁ (tripleSingularMap U R hBA)
    (tripleTotalShortComplex_shortExact U R hBA)
    (TauCeti.TopTriple.shortExact_singularChainComplexShortComplex _ _)
    (quasiIso_relSingularAugmentation U R B hU) (quasiIso_relSingularAugmentation U R A hU)

omit [LinearOrder ι] in
/-- The relative singular chains of `(A, B)` are projective. -/
theorem projective_innerPair_X (n : ℕ) :
    Projective (((TauCeti.TopTriple.innerPair.obj
      (TauCeti.TopTriple.ofSubset hBA)).singularChainComplex
      (ModuleCat.of R R)).X n) :=
  have := projective_singular_X (X := TopCat.of A) R n
  SSetPair.projective_chainComplex_X _ _ n

/-- The augmentation of the pair of traces induces isomorphisms onto the singular cohomology of `(A,
B)` for a covering `U`. -/
theorem isIso_cohomologyMap_tripleSingularMap_τ₁ (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    IsIso (Smith.cohomologyMap (tripleSingularMap U R hBA).τ₁ M n) := by
  have := quasiIso_tripleSingularMap_τ₁ U R hBA hU
  have := projective_innerPair_X R hBA
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (tripleSingularMap U R hBA).τ₁ R M
  exact (inferInstance : IsIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map (tripleSingularMap U R hBA).τ₁.op) n))

/-- **The comparison map of an open covering for a pair of subsets** `B ⊆ A`:
`Hⁿ(K(U|A), K(U|B); M) → Hⁿ(A, B; M)`, where `K(U|A)` consists of the faces of the nerve whose
intersection meets `A`. -/
def familyTripleComparison (M : ModuleCat.{0} R) (n : ℕ) (hU : ⋃ i, (U i : Set X) = Set.univ) :
    ((Smith.tripleChainComplex (familyNerve U) R (familyRelNerve_mono U hBA)).linearYonedaObj R
      M).homology n ⟶
      (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularCohomology
        (ModuleCat.of R R) R M n :=
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ U R hBA M n hU
  spanComparison M n (tripleNerveMap U R hBA).τ₁ (tripleSingularMap U R hBA).τ₁

/-- The map `C(A, B) → C(X, B)` of relative singular chains. -/
abbrev innerPairMap :
    (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularChainComplex
      (ModuleCat.of R R) ⟶ (TopPair.ofSubset B).singularChainComplex (ModuleCat.of R R) :=
  TopPair.singularChainComplexMap (TauCeti.TopTriple.innerToTotal.app
    (TauCeti.TopTriple.ofSubset hBA)) (ModuleCat.of R R)

omit [LinearOrder ι] in
/-- The dual of the singular sequence of the triple `(X, A, B)` is short exact. -/
theorem singularTripleCochainShortExact (M : ModuleCat.{0} R) :
    (((TauCeti.TopTriple.ofSubset hBA).singularChainComplexShortComplex (ModuleCat.of R R)).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor R M)).ShortExact :=
  TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor R M
    (TauCeti.TopTriple.shortExact_singularChainComplexShortComplex _ _)

/-- **The connecting map of the triple** `(X, A, B)` in singular cohomology:
`Hⁿ(A, B; M) → Hⁿ⁺¹(X, A; M)`. -/
def singularTripleConnecting (M : ModuleCat.{0} R) (n : ℕ) :
    (TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset hBA)).singularCohomology
        (ModuleCat.of R R) R M n ⟶
      (TopPair.ofSubset A).singularCohomology (ModuleCat.of R R) R M (n + 1) :=
  (singularTripleCochainShortExact R hBA M).δ n (n + 1) rfl

/-- **The comparison maps commute with the maps `H(X, A) → H(X, B)`**. -/
theorem tripleProjection_comp_familyRelComparison (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.cohomologyMap (Smith.tripleProjection (K := familyNerve U) R
        (familyRelNerve_mono U hBA)) M n ≫ familyRelComparison U R B M n hU =
      familyRelComparison U R A M n hU ≫ Smith.cohomologyMap (singularPairMap R hBA) M n := by
  have := isIso_cohomologyMap_relSingularAugmentation U R B M n hU
  have := isIso_cohomologyMap_relSingularAugmentation U R A M n hU
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ (relToRel U R hBA) _ _
    (relToRel_comp_relNerveAugmentation U R hBA) (relToRel_comp_relSingularAugmentation U R hBA)

/-- **The comparison maps commute with the maps `H(X, B) → H(A, B)`**. -/
theorem tripleInclusion_comp_familyTripleComparison (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.cohomologyMap (Smith.tripleInclusion (K := familyNerve U) R
        (familyRelNerve_mono U hBA)) M n ≫ familyTripleComparison U R hBA M n hU =
      familyRelComparison U R B M n hU ≫ Smith.cohomologyMap (innerPairMap R hBA) M n := by
  have : IsIso (Smith.cohomologyMap (tripleSingularMap U R hBA).τ₂ M n) :=
    isIso_cohomologyMap_relSingularAugmentation U R B M n hU
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ U R hBA M n hU
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ (innerToRel U R hBA) _ _
    (tripleNerveMap U R hBA).comm₁₂.symm (tripleSingularMap U R hBA).comm₁₂.symm

/-- **The comparison maps commute with the connecting maps of the triples**. -/
theorem tripleCohomologyConnecting_comp_familyRelComparison (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.tripleCohomologyConnecting (K := familyNerve U) M (familyRelNerve_mono U hBA) n ≫
        familyRelComparison U R A M (n + 1) hU =
      familyTripleComparison U R hBA M n hU ≫ singularTripleConnecting R hBA M n := by
  have : IsIso (Smith.cohomologyMap (tripleSingularMap U R hBA).τ₃ M (n + 1)) :=
    isIso_cohomologyMap_relSingularAugmentation U R A M (n + 1) hU
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ U R hBA M n hU
  exact δ_comp_spanComparison M n (tripleNerveMap U R hBA) (tripleSingularMap U R hBA)
    (TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor R M
      (tripleTotalShortComplex_shortExact U R hBA))
    (Smith.tripleCochainShortExact M _) (singularTripleCochainShortExact R hBA M)

end Triple

section TripleNaturality

variable {X Y : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (V : ι → Opens Y)
  (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) {A B : Set X} {A' B' : Set Y}
  (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
  (R : Type) [CommRing R]

/-- The maps of total complexes of the restrictions of `f` commute with the inclusions of traces. -/
theorem traceTotalMap_comp_cechTotalMap :
    TauCeti.cechTotalMap (traceFamily U B) (traceFamily V B') (restrictSubsetMap f hB)
        (mapsTo_traceFamily_restrict U V f hf hB) (ModuleCat.of R R) ≫ traceTotalMap V R hBA' =
      traceTotalMap U R hBA ≫ TauCeti.cechTotalMap (traceFamily U A) (traceFamily V A')
        (restrictSubsetMap f hA) (mapsTo_traceFamily_restrict U V f hf hA) (ModuleCat.of R R) := by
  rw [traceTotalMap, traceTotalMap, ← TauCeti.cechTotalMap_comp, ← TauCeti.cechTotalMap_comp]
  exact cechTotalMap_congr R _ _ rfl _ _

/-- **The map of the total complexes of pairs of traces**
`Tot(U ∩ A) / Tot(U ∩ B) → Tot(V ∩ A') / Tot(V ∩ B')`. -/
def innerTotalMap : innerTotal U R hBA ⟶ innerTotal V R hBA' :=
  cokernel.map _ _ _ _ (traceTotalMap_comp_cechTotalMap U V f hf hBA hBA' hA hB R).symm

/-- The map of the total complexes of pairs of traces on the total complex of the traces on `A`. -/
@[reassoc (attr := simp)]
theorem π_innerTotalMap :
    cokernel.π (traceTotalMap U R hBA) ≫ innerTotalMap U V f hf hBA hBA' hA hB R =
      TauCeti.cechTotalMap (traceFamily U A) (traceFamily V A') (restrictSubsetMap f hA)
        (mapsTo_traceFamily_restrict U V f hf hA) (ModuleCat.of R R) ≫
        cokernel.π (traceTotalMap V R hBA') :=
  cokernel.π_desc _ _ _

/-- The maps of total complexes of pairs commute with `innerToRel`. -/
@[reassoc]
theorem innerTotalMap_comp_innerToRel :
    innerTotalMap U V f hf hBA hBA' hA hB R ≫ innerToRel V R hBA' =
      innerToRel U R hBA ≫ relTotalMap U V f hf hB R := by
  refine coequalizer.hom_ext ?_
  rw [π_innerTotalMap_assoc, π_innerToRel, π_innerToRel_assoc, π_relTotalMap,
    ← Category.assoc, ← Category.assoc, traceTotalι_comp_cechTotalMap]

/-- **Naturality of the augmentation of the pairs of traces onto the chains of the pairs of
nerves**. -/
theorem innerTotalMap_comp_tripleNerveMap_τ₁ :
    innerTotalMap U V f hf hBA hBA' hA hB R ≫ (tripleNerveMap V R hBA').τ₁ =
      (tripleNerveMap U R hBA).τ₁ ≫ Smith.tripleChainMap R (f := familyNerveMap U V f hf)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hB ht)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hA ht)
        (familyRelNerve_mono U hBA) (familyRelNerve_mono V hBA') := by
  have : Mono (Smith.tripleInclusion (K := familyNerve V) R (familyRelNerve_mono V hBA')) :=
    (Smith.tripleShortComplex_shortExact R (familyRelNerve_mono V hBA')).mono_f
  refine (cancel_mono (Smith.tripleInclusion (K := familyNerve V) R
    (familyRelNerve_mono V hBA'))).1 ?_
  have h1 := (tripleNerveMap V R hBA').comm₁₂
  have h2 := (tripleNerveMap U R hBA).comm₁₂
  have h3 := (Smith.tripleShortComplexMap R (f := familyNerveMap U V f hf)
    (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hB ht)
    (fun _ ht => familyNerveMap_mem_familyRelNerve U V f hf hA ht)
    (familyRelNerve_mono U hBA) (familyRelNerve_mono V hBA')).comm₁₂
  have h4 := innerTotalMap_comp_innerToRel U V f hf hBA hBA' hA hB R
  have h5 := relTotalMap_comp_relNerveAugmentation U V f hf hB R
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h5).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3.symm).trans
    (Category.assoc _ _ _).symm)))))))))

end TripleNaturality

section TripleNaturalityId

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U V : ι → Opens X) (hUV : ∀ i, U i ≤ V i)
  {A B : Set X} (hBA : B ⊆ A) (R : Type) [CommRing R]

/-- For `U ≤ V`, the relative augmentations onto the singular chains of `(X, B)` agree. -/
theorem relSingularAugmentation_ofSubsetMap_id (hf : ∀ i, Set.MapsTo (𝟙 X) (U i) (V i))
    (hB : Set.MapsTo (𝟙 X) B B) :
    relTotalMap U V (𝟙 X) hf hB R ≫ relSingularAugmentation V R B =
      relSingularAugmentation U R B := by
  rw [relTotalMap_comp_relSingularAugmentation, TopPair.ofSubsetMap_id,
    TopPair.singularChainComplexMap_id, Category.comp_id]

/-- For `U ≤ V`, the augmentations of the pairs of traces onto the singular chains of `(A, B)`
agree. -/
theorem innerTotalMap_comp_tripleSingularMap_τ₁ (hf : ∀ i, Set.MapsTo (𝟙 X) (U i) (V i))
    (hA : Set.MapsTo (𝟙 X) A A) (hB : Set.MapsTo (𝟙 X) B B) :
    innerTotalMap U V (𝟙 X) hf hBA hBA hA hB R ≫ (tripleSingularMap V R hBA).τ₁ =
      (tripleSingularMap U R hBA).τ₁ := by
  have : Mono (innerPairMap R hBA) := HomologicalComplex.mono_of_mono_f _ fun n =>
    inferInstanceAs (Mono ((TopPair.singularChainComplexMap (TauCeti.TopTriple.innerToTotal.app
      (TauCeti.TopTriple.ofSubset hBA)) (ModuleCat.of R R)).f n))
  refine (cancel_mono (innerPairMap R hBA)).1 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine ((congrArg (_ ≫ ·) (tripleSingularMap V R hBA).comm₁₂).trans ?_).trans
    (tripleSingularMap U R hBA).comm₁₂.symm
  refine (innerTotalMap_comp_innerToRel_assoc U V (𝟙 X) hf hBA hBA hA hB R
    (relSingularAugmentation V R B)).trans ?_
  exact congrArg (_ ≫ ·) (relSingularAugmentation_ofSubsetMap_id U V R hf hB)

/-- **Naturality of the comparison map of pairs of subsets** for an enlargement `U ≤ V` of the
covering. -/
theorem familyTripleComparison_naturality (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) (hV : ⋃ i, (V i : Set X) = Set.univ) :
    Smith.cohomologyMap (Smith.tripleChainMap R
        (f := familyNerveMap U V (𝟙 X) fun i _ hx => hUV i hx)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V (𝟙 X) _ (fun _ hx => hx) ht)
        (fun _ ht => familyNerveMap_mem_familyRelNerve U V (𝟙 X) _ (fun _ hx => hx) ht)
        (familyRelNerve_mono U hBA) (familyRelNerve_mono V hBA)) M n ≫
        familyTripleComparison U R hBA M n hU =
      familyTripleComparison V R hBA M n hV := by
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ U R hBA M n hU
  have := isIso_cohomologyMap_tripleSingularMap_τ₁ V R hBA M n hV
  have h := cohomologyMap_comp_spanComparison M n _ _ _ _
    (innerTotalMap U V (𝟙 X) (fun i _ hx => hUV i hx) hBA hBA (fun _ hx => hx) (fun _ hx => hx) R)
    _ (𝟙 _) (innerTotalMap_comp_tripleNerveMap_τ₁ U V (𝟙 X) _ hBA hBA _ _ R)
    ((innerTotalMap_comp_tripleSingularMap_τ₁ U V hBA R _ _ _).trans (Category.comp_id _).symm)
  rw [Smith.cohomologyMap_id, Category.comp_id] at h
  exact h

end TripleNaturalityId

section Absolute

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] (U : ι → Opens X) (R : Type) [CommRing R]
  (A : Set X)

/-- The relative augmentation onto the nerve chains on the total complex of `U`. -/
theorem π_relNerveAugmentation :
    cokernel.π (traceTotalι U R A) ≫ relNerveAugmentation U R A =
      familyAugmentation U R ≫ Smith.tripleProjection (K := familyNerve U) R
        (L := ⊥) (L' := familyRelNerve U A) bot_le :=
  cokernel.π_desc _ _ _

/-- The relative augmentation onto the singular chains on the total complex of `U`. -/
theorem π_relSingularAugmentation :
    cokernel.π (traceTotalι U R A) ≫ relSingularAugmentation U R A =
      TauCeti.cechTotalAugmentation U (ModuleCat.of R R) ≫ pairπ R A :=
  cokernel.π_desc _ _ _

/-- **The relative comparison map of a covering extends the absolute one**: the relative
comparison map of `(X, A)` followed by `Hⁿ(X, A) → Hⁿ(X)` is the map of `C(K(U)) → C(K(U), K(U|A))`
followed by the comparison map of `U`. -/
theorem familyRelComparison_comp_cohomologyMap_pairπ (M : ModuleCat.{0} R) (n : ℕ)
    (hU : ⋃ i, (U i : Set X) = Set.univ) :
    Smith.cohomologyMap (Smith.tripleProjection (K := familyNerve U) R
        (L := ⊥) (L' := familyRelNerve U A) bot_le) M n ≫ familyComparison U R M n hU =
      familyRelComparison U R A M n hU ≫ Smith.cohomologyMap (pairπ R A) M n := by
  have := isIso_cohomologyMap_cechTotalAugmentation U R M n hU
  have := isIso_cohomologyMap_relSingularAugmentation U R A M n hU
  exact cohomologyMap_comp_spanComparison M n _ _ _ _ (cokernel.π (traceTotalι U R A)) _ _
    (π_relNerveAugmentation U R A) (π_relSingularAugmentation U R A)

end Absolute

end TopComb.Cech
