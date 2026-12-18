module

public import TopComb.Smith.Cochains
public import TopComb.Smith.Naturality

@[expose] public section

/-!
# Naturality of the cohomology Smith sequences and the dual of (3.8)

Bredon, *Introduction to Compact Transformation Groups*, Section III.3, pp. 125–126. The Smith
sequences in cohomology are natural: an equivariant simplicial map `f : (K, L) → (K', L')`
induces `f^* : H^*_ρ(K', L') → H^*_ρ(K, L)`, and these homomorphisms commute with the
homomorphisms of the Smith sequences (p. 125). The sequence (3.8) dualizes "in the obvious way".

* `Smith.cochainShortComplexMap`: a morphism of short complexes of chain complexes gives a
  morphism (in the reverse direction) of the short complexes of cochains `Hom(-, A)`.
* **Naturality of (3.9)**: `ρ^*` (`Smith.smithCohomologyProjection_naturality`), `i^*`
  (`Smith.smithCohomologyInclusion_naturality`) and the connecting map `δ^*`
  (`Smith.smithCohomologyConnecting_naturality`) commute with the maps induced by `f`.
* **The dual of (3.8)**: `0 → Hom(τ^{j+1} C, A) → Hom(τ^j C, A) → Hom(σ C, A) → 0` is a short
  exact sequence of cochain complexes for `1 ≤ j ≤ p − 1` (`Smith.smithTauCochainShortExact`),
  hence the exact triangle `H^*_{τ^{j+1}} → H^*_{τ^j} → H^*_σ → H^{*+1}_{τ^{j+1}}`
  (`Smith.exact_smithTauCohomology_sigmaCohomology`,
  `Smith.exact_sigmaCohomology_smithTauCohomologyConnecting`,
  `Smith.exact_smithTauCohomologyConnecting_smithTauCohomology`), with connecting map
  `Smith.smithTauCohomologyConnecting` of degree `+1`.
* **Naturality of (3.8)** in homology and cohomology: `Smith.smithTauShortComplexMap`,
  `Smith.smithTauConnecting_naturality`, `Smith.smithTauCohomologyConnecting_naturality`.
-/

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v w

section Dual

variable {R : Type v} [CommRing R] (A : ModuleCat.{w} R)

/-- **The dual of a morphism of short complexes** of chain complexes: `φ : S₁ → S₂` induces
`Hom(S₂, A) → Hom(S₁, A)`, componentwise the cochain maps `φᵢ^*`. -/
def cochainShortComplexMap {S₁ S₂ : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)}
    (φ : S₁ ⟶ S₂) :
    S₂.op.map (TauCeti.ChainComplex.linearYonedaFunctor R A) ⟶
      S₁.op.map (TauCeti.ChainComplex.linearYonedaFunctor R A) :=
  (TauCeti.ChainComplex.linearYonedaFunctor R A).mapShortComplex.map (ShortComplex.opMap φ)

variable {S₁ S₂ : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)} (φ : S₁ ⟶ S₂)

theorem cochainShortComplexMap_τ₁ : (cochainShortComplexMap A φ).τ₁ = cochainMap φ.τ₃ A :=
  rfl

theorem cochainShortComplexMap_τ₃ : (cochainShortComplexMap A φ).τ₃ = cochainMap φ.τ₁ A :=
  rfl

/-- **Naturality of the connecting map in cohomology**: for a morphism `φ : S₁ → S₂` of short
exact sequences of chain complexes whose dual sequences are short exact,
`δ^* ∘ (φ₁)^* = (φ₃)^* ∘ δ^*` from `H^n(Hom(S₂.X₁, A))` to `H^{n+1}(Hom(S₁.X₃, A))`. -/
theorem cohomology_δ_naturality
    (h₁ : (S₁.op.map (TauCeti.ChainComplex.linearYonedaFunctor R A)).ShortExact)
    (h₂ : (S₂.op.map (TauCeti.ChainComplex.linearYonedaFunctor R A)).ShortExact) (n : ℕ) :
    h₂.δ n (n + 1) rfl ≫ cohomologyMap φ.τ₃ A (n + 1) =
      cohomologyMap φ.τ₁ A n ≫ h₁.δ n (n + 1) rfl :=
  HomologySequence.δ_naturality (cochainShortComplexMap A φ) h₂ h₁ n (n + 1) rfl

end Dual

section SplitDual

variable {k : Type v} [Field k] (A : ModuleCat.{w} k)

/-- **Dualizing a short exact sequence of chain complexes of vector spaces**: every injective
map of vector spaces splits, so `Hom(-, A)` keeps the sequence short exact. -/
theorem shortExact_cochains {S : ShortComplex (ChainComplex (ModuleCat.{w} k) ℕ)}
    (hS : S.ShortExact) :
    (S.op.map (TauCeti.ChainComplex.linearYonedaFunctor k A)).ShortExact := by
  have : ∀ i, IsSplitMono (S.f.f i) := fun i => by
    have := hS.mono_f
    exact isSplitMono_of_mono_moduleCat _
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor _ _ hS

end SplitDual

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {G G' : Type*} [Group G] [Group G'] [MulAction G ι] [MulAction G' κ]
  [K.IsSimplicialAction G] [IsInvariant L G] [K'.IsSimplicialAction G'] [IsInvariant L' G']
  {φ : G →* G'}
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hfe : ∀ (h : G) (v : ι), f (h • v) = φ h • f v)
  {p : ℕ} (A : ModuleCat.{u} (ZMod p))

/-- **`ρ^*` is natural** (Bredon, p. 125): `ρ^* ∘ f^* = f^* ∘ ρ^*` from `H^n_ρ(K', L')` to
`H^n(K, L)`. -/
theorem smithCohomologyProjection_naturality (h : G) (i n : ℕ) :
    smithCohomologyProjection (K := K) (L := L) A h i n ∘ₗ
        (cohomologyMap (smithChainMap hf hfe h i) A n).hom =
      (cohomologyMap (relChainComplexMap (ZMod p) f hf) A n).hom ∘ₗ
        smithCohomologyProjection (K := K') (L := L') A (φ h) i n := by
  rw [smithCohomologyProjection, smithCohomologyProjection, ← ModuleCat.hom_comp,
    ← ModuleCat.hom_comp, ← cohomologyMap_comp, ← cohomologyMap_comp,
    smithProjection_naturality hf hfe]

/-- **`i^*` is natural** (Bredon, p. 125): `i^* ∘ f^* = (f^* × f^*) ∘ i^*` from `H^n(K', L')` to
`H^n_ρ̄(K, L) ⊕ H^n(K^G, L^G)`. -/
theorem smithCohomologyInclusion_naturality
    (hfix : ∀ v : ι, v ∈ MulAction.fixedPoints G ι → f v ∈ MulAction.fixedPoints G' κ)
    (h : G) (j n : ℕ) :
    smithCohomologyInclusion (K := K) (L := L) A h j n ∘ₗ
        (cohomologyMap (relChainComplexMap (ZMod p) f hf) A n).hom =
      ((cohomologyMap (smithChainMap hf hfe h j) A n).hom.prodMap
          (cohomologyMap (fixedRelChainComplexMap hf hfix (ZMod p)) A n).hom) ∘ₗ
        smithCohomologyInclusion (K := K') (L := L') A (φ h) j n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · change (cohomologyMap (smithInclusion h j) A n).hom
        ((cohomologyMap (relChainComplexMap (ZMod p) f hf) A n).hom x) =
      (cohomologyMap (smithChainMap hf hfe h j) A n).hom
        ((cohomologyMap (smithInclusion (φ h) j) A n).hom x)
    rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply, smithInclusion_naturality hf hfe]
  · change (cohomologyMap (fixedChainComplexMap G (ZMod p)) A n).hom
        ((cohomologyMap (relChainComplexMap (ZMod p) f hf) A n).hom x) =
      (cohomologyMap (fixedRelChainComplexMap hf hfix (ZMod p)) A n).hom
        ((cohomologyMap (fixedChainComplexMap G' (ZMod p)) A n).hom x)
    rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply,
      fixedChainComplexMap_naturality hf hfix]

variable (hfix : ∀ v : ι, v ∈ MulAction.fixedPoints G ι → f v ∈ MulAction.fixedPoints G' κ)
  [Fact p.Prime] {g : G}

/-- The isomorphism `H^n(Hom(ρ̄ C ⊕ C(K^G, L^G), A)) ≅ H^n_ρ̄ ⊕ H^n(K^G, L^G)` commutes with the
maps induced by `f`. -/
theorem smithSumCohomologyEquiv_symm_naturality (h : G) (j n : ℕ)
    (x : smithCohomology K' L' p (φ h) j A n × fixedCohomology K' L' p G' A n) :
    (smithSumCohomologyEquiv (K := K) (L := L) A h j n).symm
        ((cohomologyMap (smithChainMap hf hfe h j) A n).hom x.1,
          (cohomologyMap (fixedRelChainComplexMap hf hfix (ZMod p)) A n).hom x.2) =
      (cohomologyMap (prodChainComplexMap (smithChainMap hf hfe h j)
          (fixedRelChainComplexMap hf hfix (ZMod p))) A n).hom
        ((smithSumCohomologyEquiv (K := K') (L := L') A (φ h) j n).symm x) := by
  change (cohomologyMap (prodChainComplex.fst _ _) A n).hom
        ((cohomologyMap (smithChainMap hf hfe h j) A n).hom x.1) +
      (cohomologyMap (prodChainComplex.snd _ _) A n).hom
        ((cohomologyMap (fixedRelChainComplexMap hf hfix (ZMod p)) A n).hom x.2) =
    (cohomologyMap (prodChainComplexMap (smithChainMap hf hfe h j)
        (fixedRelChainComplexMap hf hfix (ZMod p))) A n).hom
      ((cohomologyMap (prodChainComplex.fst _ _) A n).hom x.1 +
        (cohomologyMap (prodChainComplex.snd _ _) A n).hom x.2)
  rw [map_add, cohomologyMap_comp_apply, cohomologyMap_comp_apply, cohomologyMap_comp_apply,
    cohomologyMap_comp_apply, prodChainComplexMap_fst, prodChainComplexMap_snd]

/-- **Naturality of the connecting map** `δ^*` of the cohomology Smith sequence (3.9) (Bredon,
p. 125): `δ^* ∘ (f^* × f^*) = f^* ∘ δ^*` from `H^n_ρ̄(K', L') ⊕ H^n(K'^{G'}, L'^{G'})` to
`H^{n+1}_ρ(K, L)`. -/
theorem smithCohomologyConnecting_naturality (hS : SmithHypotheses K p g)
    (hS' : SmithHypotheses K' p (φ g)) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ)
    (x : smithCohomology K' L' p (φ g) (p - i) A n × fixedCohomology K' L' p G' A n) :
    smithCohomologyConnecting (L := L) A hS hi hip n
        ((cohomologyMap (smithChainMap hf hfe g (p - i)) A n).hom x.1,
          (cohomologyMap (fixedRelChainComplexMap hf hfix (ZMod p)) A n).hom x.2) =
      (cohomologyMap (smithChainMap hf hfe g i) A (n + 1)).hom
        (smithCohomologyConnecting (L := L') A hS' hi hip n x) := by
  let Φ := smithShortComplexMap hf hfe hfix hS hS' hi (hip.trans (Nat.sub_le p 1))
  have E := cohomology_δ_naturality A Φ (smithCochainShortExact (L := L) A hS hi hip)
    (smithCochainShortExact (L := L') A hS' hi hip) n
  change ((smithCochainShortExact (L := L) A hS hi hip).δ n (n + 1) rfl).hom
      ((smithSumCohomologyEquiv A g (p - i) n).symm _) =
    (cohomologyMap (smithChainMap hf hfe g i) A (n + 1)).hom
      (((smithCochainShortExact (L := L') A hS' hi hip).δ n (n + 1) rfl).hom
        ((smithSumCohomologyEquiv A (φ g) (p - i) n).symm x))
  rw [smithSumCohomologyEquiv_symm_naturality hf hfe A hfix]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E) _).symm

end Naturality

section TauDual

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] {p : ℕ} [Fact p.Prime] {g : G}
  (A : ModuleCat.{u} (ZMod p))

/-- **The dual of (3.8)** (Bredon, p. 125): for `1 ≤ j ≤ p − 1`,
`0 → Hom(τ^{j+1} C(K, L), A) → Hom(τ^j C(K, L), A) → Hom(σ C(K, L), A) → 0` is a short exact
sequence of cochain complexes. -/
theorem smithTauCochainShortExact (hS : SmithHypotheses K p g) {j : ℕ} (hj : 1 ≤ j)
    (hjp : j ≤ p - 1) :
    ((smithTauShortComplex K L p hS hjp).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor (ZMod p) A)).ShortExact :=
  shortExact_cochains A (smithTauShortComplex_shortExact hS hj hjp)

/-- The connecting map `H^n_σ(K, L) → H^{n+1}_{τ^{j+1}}(K, L)` of the dual of (3.8), of degree
`+1`. -/
def smithTauCohomologyConnecting (hS : SmithHypotheses K p g) {j : ℕ} (hj : 1 ≤ j)
    (hjp : j ≤ p - 1) (n : ℕ) :
    smithCohomology K L p g (p - 1) A n ⟶ smithCohomology K L p g (j + 1) A (n + 1) :=
  (smithTauCochainShortExact A hS hj hjp).δ n (n + 1) rfl

/-- **The dual of (3.8)**, exactness at `H^n_{τ^j}(K, L)` (Bredon, p. 125): the kernel of the
restriction to `σ C` is the image of `τ^* : H^n_{τ^{j+1}} → H^n_{τ^j}`. -/
theorem exact_smithTauCohomology_sigmaCohomology (hS : SmithHypotheses K p g) {j : ℕ}
    (hj : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    Function.Exact (cohomologyMap (smithTau (K := K) (L := L) (p := p) g j) A n).hom
      (cohomologyMap (smithSigmaInclusion (K := K) (L := L) g hjp) A n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithTauCochainShortExact A hS hj hjp).homology_exact₂ n)

/-- **The dual of (3.8)**, exactness at `H^n_σ(K, L)` (Bredon, p. 125). -/
theorem exact_sigmaCohomology_smithTauCohomologyConnecting (hS : SmithHypotheses K p g) {j : ℕ}
    (hj : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    Function.Exact (cohomologyMap (smithSigmaInclusion (K := K) (L := L) g hjp) A n).hom
      (smithTauCohomologyConnecting A hS hj hjp n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithTauCochainShortExact A hS hj hjp).homology_exact₃ n (n + 1) rfl)

/-- **The dual of (3.8)**, exactness at `H^{n+1}_{τ^{j+1}}(K, L)` (Bredon, p. 125). -/
theorem exact_smithTauCohomologyConnecting_smithTauCohomology (hS : SmithHypotheses K p g)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    Function.Exact (smithTauCohomologyConnecting A hS hj hjp n).hom
      (cohomologyMap (smithTau (K := K) (L := L) (p := p) g j) A (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((smithTauCochainShortExact A hS hj hjp).homology_exact₁ n (n + 1) rfl)

end TauDual

section TauNaturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {G G' : Type*} [Group G] [Group G'] [MulAction G ι] [MulAction G' κ]
  [K.IsSimplicialAction G] [IsInvariant L G] [K'.IsSimplicialAction G'] [IsInvariant L' G']
  {φ : G →* G'}
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (hfe : ∀ (h : G) (v : ι), f (h • v) = φ h • f v)
  {p : ℕ} [Fact p.Prime] {g : G}

omit [Fact p.Prime] in
/-- The inclusions `σ C ⊆ τ^j C` commute with the maps induced by an equivariant simplicial
map. -/
theorem smithSigmaInclusion_naturality {j : ℕ} (hj : j ≤ p - 1) :
    smithSigmaInclusion (K := K) (L := L) g hj ≫ smithChainMap hf hfe g j =
      smithChainMap hf hfe g (p - 1) ≫ smithSigmaInclusion (K := K') (L := L') (φ g) hj := by
  ext n : 1
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ => rfl

omit [Fact p.Prime] in
/-- `τ : τ^j C → τ^{j+1} C` commutes with the maps induced by an equivariant simplicial map. -/
theorem smithTau_naturality (j : ℕ) :
    smithTau (K := K) (L := L) (p := p) g j ≫ smithChainMap hf hfe g (j + 1) =
      smithChainMap hf hfe g j ≫ smithTau (K := K') (L := L') (φ g) j := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact map_tauChain_pow hf hfe g n 1 x.1

/-- **The morphism of the sequences (3.8)** induced by an equivariant simplicial map:
`0 → σ C → τ^j C → τ^{j+1} C → 0` maps to the same sequence for `(K', L')`. -/
def smithTauShortComplexMap (hS : SmithHypotheses K p g) (hS' : SmithHypotheses K' p (φ g))
    {j : ℕ} (hj : j ≤ p - 1) :
    smithTauShortComplex K L p hS hj ⟶ smithTauShortComplex K' L' p hS' hj where
  τ₁ := smithChainMap hf hfe g (p - 1)
  τ₂ := smithChainMap hf hfe g j
  τ₃ := smithChainMap hf hfe g (j + 1)
  comm₁₂ := smithSigmaInclusion_naturality hf hfe hj
  comm₂₃ := (smithTau_naturality hf hfe j).symm

/-- **Naturality of the connecting map of (3.8)** in homology:
`f_* ∘ δ_* = δ_* ∘ f_*` from `H^{τ^{j+1}}_{n+1}(K, L)` to `H^σ_n(K', L')`. -/
theorem smithTauConnecting_naturality (hS : SmithHypotheses K p g)
    (hS' : SmithHypotheses K' p (φ g)) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    (smithTauShortComplex_shortExact (L := L) hS hj hjp).δ (n + 1) n rfl ≫
        homologyMap (smithChainMap hf hfe g (p - 1)) n =
      homologyMap (smithChainMap hf hfe g (j + 1)) (n + 1) ≫
        (smithTauShortComplex_shortExact (L := L') hS' hj hjp).δ (n + 1) n rfl :=
  HomologySequence.δ_naturality (smithTauShortComplexMap hf hfe hS hS' hjp) _ _ (n + 1) n rfl

variable (A : ModuleCat.{u} (ZMod p))

/-- **Naturality of the connecting map of the dual of (3.8)**:
`δ^* ∘ f^* = f^* ∘ δ^*` from `H^n_σ(K', L')` to `H^{n+1}_{τ^{j+1}}(K, L)`. -/
theorem smithTauCohomologyConnecting_naturality (hS : SmithHypotheses K p g)
    (hS' : SmithHypotheses K' p (φ g)) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) (n : ℕ) :
    smithTauCohomologyConnecting (L := L') A hS' hj hjp n ≫
        cohomologyMap (smithChainMap hf hfe g (j + 1)) A (n + 1) =
      cohomologyMap (smithChainMap hf hfe g (p - 1)) A n ≫
        smithTauCohomologyConnecting (L := L) A hS hj hjp n :=
  cohomology_δ_naturality A (smithTauShortComplexMap hf hfe hS hS' hjp)
    (smithTauCochainShortExact A hS hj hjp) (smithTauCochainShortExact A hS' hj hjp) n

end TauNaturality

end TopComb.Smith
