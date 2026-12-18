module

public import TopComb.Smith.SpecialHomology
public import TopComb.Smith.Transfer
public import TauCeti.Algebra.Homology.LinearYoneda

@[expose] public section

/-!
# Simplicial cochains and the cohomology Smith sequence

Bredon, *Introduction to Compact Transformation Groups*, Section III.3, (3.9) and (3.10)
(p. 125). Cochains with coefficients in a module `A` are morphisms from the chains into `A`:
for a chain complex `X` of `R`-modules, `Hom(X, A)` is Mathlib's `ChainComplex.linearYonedaObj`,
a cochain complex, contravariant in `X` through TauCeti's
`TauCeti.ChainComplex.linearYonedaFunctor` (`Smith.cochainMap`). The book's notation follows
Spanier: `H^*(K, L; A)` is the cohomology of `Hom(C(K, L), A)` (`Smith.relCohomology`), and the
Smith special cohomology `H^*_ρ(K, L; 𝔽_p)` is the cohomology of `Hom(ρ C(K, L; 𝔽_p), 𝔽_p)`
(`Smith.smithCohomology`).

* `Smith.homologyEquivProdOfBiprod`: the homology of a direct sum of complexes, in any complex
  shape; used for `Hom(ρ̄ C ⊕ C(K^G, L^G), A)`.
* `Smith.smithCochainShortExact`: Theorem III.3.1 dualizes to a short exact sequence of cochain
  complexes (every injective map of `𝔽_p`-vector spaces splits).
* **(3.9)**: the cohomology Smith sequence
  `→ H^n_ρ(K, L) → H^n(K, L) → H^n_ρ̄(K, L) ⊕ H^n(K^G, L^G) → H^{n+1}_ρ(K, L) →`, with `ρ^*`,
  `i^*` of degree `0` and `δ^*` of degree `+1` (`Smith.exact_smithCohomologyProjection_inclusion`,
  `Smith.exact_smithCohomologyInclusion_connecting`,
  `Smith.exact_smithCohomologyConnecting_projection`).
* **(3.10)**: `H^*_σ(K, L; 𝔽_p) ≅ H^*(K*, K^G ∪ L*; 𝔽_p)`, dual to (3.4)
  (`Smith.smithCohomologySigmaIso`).

The coefficient module `A` is any `𝔽_p`-vector space in the universe of the chains; the book's
`𝔽_p` is `ULift (ZMod p)`.
-/

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v w

section General

variable {R : Type v} [CommRing R]

/-- The cochain map `φ^* : Hom(X', A) → Hom(X, A)` of a chain map `φ : X → X'`: precomposition
with `φ`. -/
abbrev cochainMap {X X' : ChainComplex (ModuleCat.{w} R) ℕ} (φ : X ⟶ X') (A : ModuleCat.{w} R) :
    X'.linearYonedaObj R A ⟶ X.linearYonedaObj R A :=
  (TauCeti.ChainComplex.linearYonedaFunctor R A).map φ.op

/-- The map `φ^* : H^n(Hom(X', A)) → H^n(Hom(X, A))` in cohomology induced by a chain map
`φ : X → X'`. -/
abbrev cohomologyMap {X X' : ChainComplex (ModuleCat.{w} R) ℕ} (φ : X ⟶ X')
    (A : ModuleCat.{w} R) (n : ℕ) :
    (X'.linearYonedaObj R A).homology n ⟶ (X.linearYonedaObj R A).homology n :=
  HomologicalComplex.homologyMap (cochainMap φ A) n

variable {X Y Z : ChainComplex (ModuleCat.{w} R) ℕ} (A : ModuleCat.{w} R)

theorem cochainMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    cochainMap (φ ≫ ψ) A = cochainMap ψ A ≫ cochainMap φ A := by
  rw [cochainMap, op_comp, Functor.map_comp]
  rfl

theorem cochainMap_id : cochainMap (𝟙 X) A = 𝟙 _ :=
  (TauCeti.ChainComplex.linearYonedaFunctor R A).map_id (Opposite.op X)

theorem cochainMap_zero : cochainMap (0 : X ⟶ Y) A = 0 :=
  (TauCeti.ChainComplex.linearYonedaFunctor R A).map_zero (Opposite.op Y) (Opposite.op X)

theorem cochainMap_add (φ ψ : X ⟶ Y) :
    cochainMap (φ + ψ) A = cochainMap φ A + cochainMap ψ A := by
  rw [cochainMap, op_add, Functor.map_add]
  rfl

theorem cochainMap_sum {J : Type*} (s : Finset J) (φ : J → (X ⟶ Y)) :
    cochainMap (∑ j ∈ s, φ j) A = ∑ j ∈ s, cochainMap (φ j) A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cochainMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cochainMap_add, ih]

theorem cochainMap_nsmul (m : ℕ) (φ : X ⟶ Y) : cochainMap (m • φ) A = m • cochainMap φ A := by
  induction m with
  | zero => rw [zero_smul, zero_smul, cochainMap_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, cochainMap_add, ih]

theorem cohomologyMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ) :
    cohomologyMap (φ ≫ ψ) A n = cohomologyMap ψ A n ≫ cohomologyMap φ A n := by
  rw [cohomologyMap, cochainMap_comp, HomologicalComplex.homologyMap_comp]

theorem cohomologyMap_id (n : ℕ) : cohomologyMap (𝟙 X) A n = 𝟙 _ := by
  rw [cohomologyMap, cochainMap_id, HomologicalComplex.homologyMap_id]

theorem cohomologyMap_sum {J : Type*} (s : Finset J) (φ : J → (X ⟶ Y)) (n : ℕ) :
    cohomologyMap (∑ j ∈ s, φ j) A n = ∑ j ∈ s, cohomologyMap (φ j) A n := by
  rw [cohomologyMap, cochainMap_sum]
  change (HomologicalComplex.homologyFunctor _ _ n).map (∑ j ∈ s, _) = _
  rw [Functor.map_sum]
  rfl

theorem cohomologyMap_nsmul (m : ℕ) (φ : X ⟶ Y) (n : ℕ) :
    cohomologyMap (m • φ) A n = m • cohomologyMap φ A n := by
  rw [cohomologyMap, cochainMap_nsmul]
  change (HomologicalComplex.homologyFunctor _ _ n).map (m • _) = _
  rw [Functor.map_nsmul]
  rfl

/-- `φ^* ψ^* = (ψ φ)^*` on elements of the cohomology. -/
theorem cohomologyMap_comp_apply (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ)
    (x : (Z.linearYonedaObj R A).homology n) :
    (cohomologyMap φ A n).hom ((cohomologyMap ψ A n).hom x) =
      (cohomologyMap (φ ≫ ψ) A n).hom x := by
  rw [cohomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- An isomorphism of chain complexes gives an isomorphism of the cohomology of the cochains. -/
def cohomologyIsoOfIso (e : X ≅ Y) (n : ℕ) :
    (X.linearYonedaObj R A).homology n ≅ (Y.linearYonedaObj R A).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((TauCeti.ChainComplex.linearYonedaFunctor R A).mapIso e.symm.op)

theorem cohomologyIsoOfIso_hom (e : X ≅ Y) (n : ℕ) :
    (cohomologyIsoOfIso A e n).hom = cohomologyMap e.inv A n :=
  rfl

end General

section Biproduct

variable {R : Type v} [Ring R] {J : Type*} {c : ComplexShape J}
  {P X Y : HomologicalComplex (ModuleCat.{w} R) c}

open HomologicalComplex in
/-- **The homology of a direct sum** of two complexes (in any complex shape), given by its
inclusions and projections, is the product of the homologies. -/
def homologyEquivProdOfBiprod (inl : X ⟶ P) (inr : Y ⟶ P) (fst : P ⟶ X) (snd : P ⟶ Y)
    (h₁ : inl ≫ fst = 𝟙 X) (h₂ : inr ≫ snd = 𝟙 Y) (h₃ : inl ≫ snd = 0) (h₄ : inr ≫ fst = 0)
    (h₅ : fst ≫ inl + snd ≫ inr = 𝟙 P) (n : J) :
    P.homology n ≃ₗ[R] X.homology n × Y.homology n := by
  have e : ∀ {X₁ X₂ X₃ : HomologicalComplex (ModuleCat.{w} R) c} (φ : X₁ ⟶ X₂) (ψ : X₂ ⟶ X₃)
      (x), (homologyMap ψ n).hom ((homologyMap φ n).hom x) = (homologyMap (φ ≫ ψ) n).hom x :=
    fun φ ψ x => by rw [homologyMap_comp]; rfl
  refine LinearEquiv.ofLinearMap ((homologyMap fst n).hom.prod (homologyMap snd n).hom)
    ((homologyMap inl n).hom.coprod (homologyMap inr n).hom) ?_ ?_
  · refine LinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_
    · change (homologyMap fst n).hom ((homologyMap inl n).hom a + (homologyMap inr n).hom b) = a
      rw [map_add, e, e, h₁, h₄, homologyMap_id, homologyMap_zero]
      simp
    · change (homologyMap snd n).hom ((homologyMap inl n).hom a + (homologyMap inr n).hom b) = b
      rw [map_add, e, e, h₃, h₂, homologyMap_id, homologyMap_zero]
      simp
  · refine LinearMap.ext fun x => ?_
    change (homologyMap inl n).hom ((homologyMap fst n).hom x) +
      (homologyMap inr n).hom ((homologyMap snd n).hom x) = x
    rw [e, e, ← LinearMap.add_apply, ← ModuleCat.hom_add, ← homologyMap_add, h₅, homologyMap_id]
    rfl

theorem homologyEquivProdOfBiprod_apply (inl : X ⟶ P) (inr : Y ⟶ P) (fst : P ⟶ X)
    (snd : P ⟶ Y) (h₁ : inl ≫ fst = 𝟙 X) (h₂ : inr ≫ snd = 𝟙 Y) (h₃ : inl ≫ snd = 0)
    (h₄ : inr ≫ fst = 0) (h₅ : fst ≫ inl + snd ≫ inr = 𝟙 P) (n : J) (x : P.homology n) :
    homologyEquivProdOfBiprod inl inr fst snd h₁ h₂ h₃ h₄ h₅ n x =
      ((HomologicalComplex.homologyMap fst n).hom x,
        (HomologicalComplex.homologyMap snd n).hom x) :=
  rfl

end Biproduct

section SplitMono

/-- Over a field, every monomorphism of modules is split. -/
theorem isSplitMono_of_mono_moduleCat {k : Type v} [Field k] {M N : ModuleCat.{w} k}
    (f : M ⟶ N) [Mono f] : IsSplitMono f := by
  obtain ⟨h, hh⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp inferInstance))
  exact IsSplitMono.mk' ⟨ModuleCat.ofHom h, ModuleCat.hom_ext hh⟩

end SplitMono

section Cochains

variable {ι : Type u} [LinearOrder ι]

variable (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)

/-- **Simplicial cochains of a pair**: `Hom(C(K, L; R), A)` for an `R`-module `A`, the cochain
complex of Bredon, p. 121 and p. 125 (after Spanier). -/
abbrev relCochainComplex (R : Type v) [CommRing R] (A : ModuleCat.{max u v} R) :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  (relChainComplex K L R).linearYonedaObj R A

/-- **Simplicial cohomology of a pair**: `H^n(K, L; A)`, the cohomology of
`Hom(C(K, L; R), A)`. -/
abbrev relCohomology (R : Type v) [CommRing R] (A : ModuleCat.{max u v} R) (n : ℕ) :
    ModuleCat.{max u v} R :=
  (relCochainComplex K L R A).homology n

variable {G : Type*} [Group G] [MulAction G ι] [K.IsSimplicialAction G] [IsInvariant L G]

/-- The cochains `Hom(ρ C(K, L; 𝔽_p), A)` for `ρ = τ^i` (Bredon, p. 125). -/
abbrev smithCochainComplex (p : ℕ) (g : G) (i : ℕ) (A : ModuleCat.{u} (ZMod p)) :
    CochainComplex (ModuleCat.{u} (ZMod p)) ℕ :=
  (smithChainComplex K L p g i).linearYonedaObj (ZMod p) A

/-- **The Smith special cohomology** `H^n_ρ(K, L; A) = H^n(Hom(ρ C(K, L; 𝔽_p), A))` for
`ρ = τ^i` (Bredon, p. 125). -/
abbrev smithCohomology (p : ℕ) (g : G) (i : ℕ) (A : ModuleCat.{u} (ZMod p)) (n : ℕ) :
    ModuleCat.{u} (ZMod p) :=
  (smithCochainComplex K L p g i A).homology n

/-- `H^n(K^G, L^G; A)` with coefficients in an `𝔽_p`-vector space `A`. -/
abbrev fixedCohomology (p : ℕ) (G : Type*) [Group G] [MulAction G ι] (A : ModuleCat.{u} (ZMod p))
    (n : ℕ) : ModuleCat.{u} (ZMod p) :=
  relCohomology (fixedComplex G K) (preFixedComplex G L) (ZMod p) A n

end Cochains

section SmithCohomology

open HomologicalComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} {g : G} (A : ModuleCat.{u} (ZMod p))

/-- The map `ρ^* : H^n_ρ(K, L) → H^n(K, L)` of the cohomology Smith sequence, induced by
`ρ : C(K, L) → ρ C(K, L)`, `ρ = τ^i`. -/
def smithCohomologyProjection (g : G) (i n : ℕ) :
    smithCohomology K L p g i A n →ₗ[ZMod p] relCohomology K L (ZMod p) A n :=
  (cohomologyMap (smithProjection (K := K) (L := L) g i) A n).hom

/-- The map `i^* : H^n(K, L) → H^n_ρ̄(K, L) ⊕ H^n(K^G, L^G)` of the cohomology Smith sequence,
induced by the two inclusions. -/
def smithCohomologyInclusion (g : G) (j n : ℕ) :
    relCohomology K L (ZMod p) A n →ₗ[ZMod p]
      smithCohomology K L p g j A n × fixedCohomology K L p G A n :=
  (cohomologyMap (smithInclusion (K := K) (L := L) g j) A n).hom.prod
    (cohomologyMap (fixedChainComplexMap (K := K) (L := L) G (ZMod p)) A n).hom

/-- `H^n(Hom(ρ̄ C ⊕ C(K^G, L^G), A)) ≅ H^n_ρ̄ ⊕ H^n(K^G, L^G)`. -/
def smithSumCohomologyEquiv (g : G) (j n : ℕ) :
    ((smithSumComplex K L p g j).linearYonedaObj (ZMod p) A).homology n ≃ₗ[ZMod p]
      smithCohomology K L p g j A n × fixedCohomology K L p G A n :=
  homologyEquivProdOfBiprod (cochainMap (prodChainComplex.fst _ _) A)
    (cochainMap (prodChainComplex.snd _ _) A) (cochainMap (prodChainComplex.inl _ _) A)
    (cochainMap (prodChainComplex.inr _ _) A)
    (by rw [← cochainMap_comp, prodChainComplex.inl_fst, cochainMap_id])
    (by rw [← cochainMap_comp, prodChainComplex.inr_snd, cochainMap_id])
    (by rw [← cochainMap_comp, prodChainComplex.inr_fst, cochainMap_zero])
    (by rw [← cochainMap_comp, prodChainComplex.inl_snd, cochainMap_zero])
    (by rw [← cochainMap_comp, ← cochainMap_comp, ← cochainMap_add,
      prodChainComplex.total, cochainMap_id]) n

/-- `i^*` is the map induced by the sum of the inclusions, read through
`H^n(Hom(ρ̄ C ⊕ C(K^G, L^G), A)) ≅ H^n_ρ̄ ⊕ H^n(K^G, L^G)`. -/
theorem smithCohomologyInclusion_eq (g : G) (j n : ℕ) :
    smithCohomologyInclusion (K := K) (L := L) A g j n =
      (smithSumCohomologyEquiv A g j n).toLinearMap ∘ₗ
        (cohomologyMap (smithSumInclusion (K := K) (L := L) (p := p) g j) A n).hom := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · change _ = (homologyMap (cochainMap (prodChainComplex.inl _ _) A) n).hom
      ((cohomologyMap (smithSumInclusion g j) A n).hom x)
    rw [← cohomologyMap, cohomologyMap_comp_apply, inl_comp_smithSumInclusion]
    rfl
  · change _ = (homologyMap (cochainMap (prodChainComplex.inr _ _) A) n).hom
      ((cohomologyMap (smithSumInclusion g j) A n).hom x)
    rw [← cohomologyMap, cohomologyMap_comp_apply, inr_comp_smithSumInclusion]
    rfl

variable [Fact p.Prime]

/-- The inclusion `ρ̄ C ⊕ C(K^G, L^G) → C(K, L)` of Theorem III.3.1 is split in each degree. -/
theorem isSplitMono_smithShortComplex_f (hS : SmithHypotheses K p g) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (n : ℕ) :
    IsSplitMono ((smithShortComplex K L p hS hi (hip.trans (Nat.sub_le p 1))).f.f n) := by
  have := (smithShortComplex_shortExact (L := L) hS hi hip).mono_f
  exact isSplitMono_of_mono_moduleCat _

/-- **Theorem III.3.1, dualized** (Bredon, p. 125): for `ρ = τ^i`, `1 ≤ i ≤ p − 1`,
`0 → Hom(ρ C(K, L), A) → Hom(C(K, L), A) → Hom(ρ̄ C(K, L) ⊕ C(K^G, L^G), A) → 0` is a short exact
sequence of cochain complexes. -/
theorem smithCochainShortExact (hS : SmithHypotheses K p g) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) :
    ((smithShortComplex K L p hS hi (hip.trans (Nat.sub_le p 1))).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor (ZMod p) A)).ShortExact := by
  have := isSplitMono_smithShortComplex_f (L := L) hS hi hip
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor _ _
    (smithShortComplex_shortExact (L := L) hS hi hip)

/-- The connecting map `δ^* : H^n_ρ̄(K, L) ⊕ H^n(K^G, L^G) → H^{n+1}_ρ(K, L)` of the cohomology
Smith sequence (3.9), of degree `+1`. -/
def smithCohomologyConnecting (hS : SmithHypotheses K p g) {i : ℕ} (hi : 1 ≤ i)
    (hip : i ≤ p - 1) (n : ℕ) :
    smithCohomology K L p g (p - i) A n × fixedCohomology K L p G A n →ₗ[ZMod p]
      smithCohomology K L p g i A (n + 1) :=
  ((smithCochainShortExact A hS hi hip).δ n (n + 1) rfl).hom ∘ₗ
    (smithSumCohomologyEquiv A g (p - i) n).symm.toLinearMap

/-- **(3.9)** (Bredon, p. 125), exactness at `H^n(K, L)`: the kernel of
`i^* : H^n(K, L) → H^n_ρ̄ ⊕ H^n(K^G, L^G)` is the image of `ρ^* : H^n_ρ → H^n(K, L)`. -/
theorem exact_smithCohomologyProjection_inclusion (hS : SmithHypotheses K p g) {i : ℕ}
    (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    Function.Exact (smithCohomologyProjection (K := K) (L := L) A g i n)
      (smithCohomologyInclusion A g (p - i) n) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithCochainShortExact (L := L) A hS hi hip).homology_exact₂ n)
  rw [smithCohomologyInclusion_eq]
  exact LinearEquiv.postcomp_exact_iff_exact.mpr h

/-- **(3.9)** (Bredon, p. 125), exactness at `H^n_ρ̄(K, L) ⊕ H^n(K^G, L^G)`: the kernel of
`δ^*` is the image of `i^*`. -/
theorem exact_smithCohomologyInclusion_connecting (hS : SmithHypotheses K p g) {i : ℕ}
    (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    Function.Exact (smithCohomologyInclusion (K := K) (L := L) A g (p - i) n)
      (smithCohomologyConnecting A hS hi hip n) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithCochainShortExact (L := L) A hS hi hip).homology_exact₃ n (n + 1) rfl)
  rw [smithCohomologyInclusion_eq, smithCohomologyConnecting]
  exact (LinearEquiv.conj_exact_iff_exact _ _ (smithSumCohomologyEquiv A g (p - i) n)).mpr h

/-- **(3.9)** (Bredon, p. 125), exactness at `H^{n+1}_ρ(K, L)`: the kernel of `ρ^*` is the image
of `δ^*`. -/
theorem exact_smithCohomologyConnecting_projection (hS : SmithHypotheses K p g) {i : ℕ}
    (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    Function.Exact (smithCohomologyConnecting (K := K) (L := L) A hS hi hip n)
      (smithCohomologyProjection A g i (n + 1)) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithCochainShortExact (L := L) A hS hi hip).homology_exact₁ n (n + 1) rfl)
  rw [smithCohomologyConnecting]
  exact LinearEquiv.precomp_exact_iff_exact.mpr h

end SmithCohomology

section Sigma

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ}
  {g : G} (hLK : L ≤ K.toPreAbstractSimplicialComplex) [Fact p.Prime]
  (hS : SmithHypotheses K p g) (A : ModuleCat.{u} (ZMod p))

/-- **(3.10)** (Bredon, p. 125): `H^n_σ(K, L; A) ≅ H^n(K*, K^G ∪ L*; A)`, dual to (3.4), from the
chain isomorphism `σ C(K, L; 𝔽_p) ≅ C(K*, K^G ∪ L*; 𝔽_p)`. -/
def smithCohomologySigmaIso (n : ℕ) :
    smithCohomology K L p g (p - 1) A n ≅
      relCohomology (K.quotient G) (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p) A n :=
  cohomologyIsoOfIso A (sigmaChainIso hLK hS).symm n

end Sigma

section TransferCohomology

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] (R : Type v) [CommRing R]
  (A : ModuleCat.{max u v} R)

/-- `g ∘ π = π` as chain maps. -/
theorem relChainComplexSmul_comp_quotientChainComplexMap
    [LinearOrder (MulAction.orbitRel.Quotient G ι)] (g : G) :
    relChainComplexSmul (K := K) (L := L) R g ≫ quotientChainComplexMap (G := G) R =
      quotientChainComplexMap R := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  ext1
  exact quotientChainMap_comp_chainRep R g n

/-- **The action of `G` on cohomology** `H^n(K, L; A)` (Bredon, p. 121): `g` acts by
`(g⁻¹)^*`, so that this is a representation; its invariants are `H^n(K, L; A)^G`. -/
def cohomologyRep (n : ℕ) : Representation R G (relCohomology K L R A n) where
  toFun g := (cohomologyMap (relChainComplexSmul (K := K) (L := L) R g⁻¹) A n).hom
  map_one' := by
    rw [inv_one, relChainComplexSmul_one, cohomologyMap_id, ModuleCat.hom_id]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, relChainComplexSmul_mul, cohomologyMap_comp, ModuleCat.hom_comp]
    rfl

theorem cohomologyRep_apply (n : ℕ) (g : G) (x : relCohomology K L R A n) :
    cohomologyRep (K := K) (L := L) R A n g x =
      (cohomologyMap (relChainComplexSmul (K := K) (L := L) R g⁻¹) A n).hom x :=
  rfl

/-- A class is invariant if and only if it is fixed by every `g^*`. -/
theorem mem_cohomologyRep_invariants_iff (n : ℕ) (x : relCohomology K L R A n) :
    x ∈ (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants ↔
      ∀ g : G, (cohomologyMap (relChainComplexSmul (K := K) (L := L) R g) A n).hom x = x := by
  refine ⟨fun hx g => ?_, fun hx g => hx g⁻¹⟩
  have := hx g⁻¹
  rwa [cohomologyRep_apply, inv_inv] at this

/-- `π^* : H^n(K/G, L/G; A) → H^n(K, L; A)` takes values in the invariants. -/
theorem quotientCohomologyMap_mem_invariants [LinearOrder (MulAction.orbitRel.Quotient G ι)]
    (n : ℕ) (y : relCohomology (K.quotient G) (preQuotient G L) R A n) :
    (cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom y ∈
      (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants := by
  intro g
  rw [cohomologyRep_apply, cohomologyMap_comp_apply,
    relChainComplexSmul_comp_quotientChainComplexMap]

end TransferCohomology

section TransferCohomology

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)
  (hLK : L ≤ K.toPreAbstractSimplicialComplex)

variable (G) in
/-- **The transfer in cohomology** `μ^* : H^n(K, L; A) → H^n(K/G, L/G; A)` (Bredon, p. 121),
induced by the cochain map `Hom(μ, A)`. -/
def transferCohomology (n : ℕ) :
    relCohomology K L R A n ⟶ relCohomology (K.quotient G) (preQuotient G L) R A n :=
  cohomologyMap (transferChainComplexMap G hLK R) A n

/-- **The analog of (2.2) in cohomology**, first part (Bredon, p. 121):
`μ^* π^* = (π μ)^* = |G|` on `H^n(K/G, L/G; A)`. -/
theorem quotientCohomologyMap_comp_transferCohomology (n : ℕ) :
    cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n ≫
      transferCohomology G A hLK n = Fintype.card G • 𝟙 _ := by
  rw [transferCohomology, ← cohomologyMap_comp,
    transferChainComplexMap_comp_quotientChainComplexMap, cohomologyMap_nsmul, cohomologyMap_id]

/-- **The analog of (2.2) in cohomology**, second part (Bredon, p. 121):
`π^* μ^* = (μ π)^* = σ^* = ∑_g g^*` on `H^n(K, L; A)`. -/
theorem transferCohomology_comp_quotientCohomologyMap (n : ℕ) :
    transferCohomology G A hLK n ≫
        cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n =
      ∑ g : G, cohomologyMap (relChainComplexSmul (K := K) (L := L) R g) A n := by
  rw [transferCohomology, ← cohomologyMap_comp,
    quotientChainComplexMap_comp_transferChainComplexMap, normChainComplexMap_eq_sum,
    cohomologyMap_sum]

/-- `π^* μ^* = σ^*`, with `σ^*` induced by the chain map `σ`. -/
theorem transferCohomology_comp_quotientCohomologyMap_eq_norm (n : ℕ) :
    transferCohomology G A hLK n ≫
        cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n =
      cohomologyMap (normChainComplexMap (K := K) (L := L) (G := G) R) A n := by
  rw [transferCohomology, ← cohomologyMap_comp,
    quotientChainComplexMap_comp_transferChainComplexMap]

/-- `μ^* (π^* y) = |G| y`. -/
theorem transferCohomology_quotientCohomologyMap (n : ℕ)
    (y : relCohomology (K.quotient G) (preQuotient G L) R A n) :
    (transferCohomology G A hLK n).hom
        ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom y) =
      (Fintype.card G : R) • y := by
  have h := congrArg (fun f => f.hom y)
    (quotientCohomologyMap_comp_transferCohomology (G := G) A hLK n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

/-- `π^* (μ^* x) = |G| x` for an invariant class `x`. -/
theorem quotientCohomologyMap_transferCohomology_of_mem_invariants (n : ℕ)
    {x : relCohomology K L R A n}
    (hx : x ∈ (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants) :
    (cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom
        ((transferCohomology G A hLK n).hom x) = (Fintype.card G : R) • x := by
  have h := congrArg (fun f => f.hom x)
    (transferCohomology_comp_quotientCohomologyMap (G := G) A hLK n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply] at h
  rw [h, Finset.sum_congr rfl fun g _ => (mem_cohomologyRep_invariants_iff R A n x).mp hx g,
    Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

include hLK in
/-- **Theorem III.2.4 in cohomology**, first part (Bredon, p. 121, "the obvious analog of
(2.4)"): if `|G|` is a unit of `R`, then `π^* : H^n(K/G, L/G; A) → H^n(K, L; A)^G` is an
isomorphism. -/
theorem bijective_quotientCohomologyMap_invariants (hG : IsUnit (Fintype.card G : R))
    (n : ℕ) :
    Function.Bijective
      ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom.codRestrict
        (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants
        (quotientCohomologyMap_mem_invariants R A n)) :=
  bijective_of_comp_eq_smul_of_isUnit hG _
    ((transferCohomology G A hLK n).hom ∘ₗ
      (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants.subtype)
    (fun x => Subtype.ext <|
      quotientCohomologyMap_transferCohomology_of_mem_invariants (G := G) A hLK n x.2)
    (transferCohomology_quotientCohomologyMap (G := G) A hLK n)

/-- **Theorem III.2.4 in cohomology**, second part (Bredon, p. 121): if `|G|` is a unit of `R`,
then `μ^*` restricted to the invariants, `H^n(K, L; A)^G → H^n(K/G, L/G; A)`, is an
isomorphism. -/
theorem bijective_transferCohomology_invariants (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    Function.Bijective ((transferCohomology G A hLK n).hom ∘ₗ
      (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants.subtype) :=
  bijective_of_comp_eq_smul_of_isUnit hG _
    ((cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom.codRestrict
        (cohomologyRep (K := K) (L := L) (G := G) R A n).invariants
        (quotientCohomologyMap_mem_invariants R A n))
    (transferCohomology_quotientCohomologyMap (G := G) A hLK n)
    (fun x => Subtype.ext <|
      quotientCohomologyMap_transferCohomology_of_mem_invariants (G := G) A hLK n x.2)

include hLK in
/-- If `|G|` is a unit of `R`, then `π^*` is injective. -/
theorem injective_quotientCohomologyMap (hG : IsUnit (Fintype.card G : R)) (n : ℕ) :
    Function.Injective
      (cohomologyMap (quotientChainComplexMap (K := K) (L := L) (G := G) R) A n).hom := by
  intro y y' h
  have h' := congrArg (transferCohomology G A hLK n).hom h
  rw [transferCohomology_quotientCohomologyMap (G := G) A hLK,
    transferCohomology_quotientCohomologyMap (G := G) A hLK] at h'
  exact hG.smul_left_cancel.mp h'

/-- **Theorem III.2.4 in cohomology**, third part (Bredon, p. 121): if `|G|` is a unit of `R`,
then the kernel of `μ^*` on `H^n(K, L; A)` is the kernel of `σ^*`. -/
theorem ker_transferCohomology_eq_ker_normCohomologyMap (hG : IsUnit (Fintype.card G : R))
    (n : ℕ) :
    LinearMap.ker (transferCohomology G A hLK n).hom =
      LinearMap.ker (cohomologyMap (normChainComplexMap (K := K) (L := L) (G := G) R) A n).hom := by
  rw [← transferCohomology_comp_quotientCohomologyMap_eq_norm (G := G) A hLK, ModuleCat.hom_comp,
    LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr (injective_quotientCohomologyMap (G := G) A hLK hG n),
    Submodule.comap_bot]

end TransferCohomology

section SubgroupTransferCohomology

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex) (H : Subgroup G)
  [LinearOrder (MulAction.orbitRel.Quotient H ι)] (R : Type v) [CommRing R]
  (A : ModuleCat.{max u v} R)

/-- **The dual of (2.6)** (Bredon, p. 121, "the generalization `μ_{G/H}` of `μ` dualizes"): the
transfer `(μ_{G/H})^* : H^n(K/H, L/H; A) → H^n(K/G, L/G; A)` and
`(π_{G/H})^* : H^n(K/G, L/G; A) → H^n(K/H, L/H; A)` satisfy
`(μ_{G/H})^* (π_{G/H})^* = [G : H]`. -/
theorem subgroupQuotientCohomologyMap_comp_subgroupTransferCohomology (n : ℕ) :
    cohomologyMap (subgroupQuotientChainComplexMap (K := K) (L := L) H R) A n ≫
        cohomologyMap (subgroupTransferChainComplexMap hLK H R) A n =
      H.index • 𝟙 _ := by
  rw [← cohomologyMap_comp,
    subgroupTransferChainComplexMap_comp_subgroupQuotientChainComplexMap, cohomologyMap_nsmul,
    cohomologyMap_id]

end SubgroupTransferCohomology

end TopComb.Smith
