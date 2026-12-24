module

public import TopComb.BorelCech.Products
public import TopComb.CechBorel.CoinducedReduction
public import TopComb.CechBorel.OrbitSpace
public import TopComb.TransformationGroups.Lashof

/-!
# Invariant coverings and the Borel construction for finite groups

For a finite group `G` the library has two forms of equivariant Čech cohomology:
`CechBorel.cohomology`, defined by the invariant coverings of a `G`-space `X`, and
`BorelCech.cohomology`, the Čech cohomology of `EG ×_G X`. For a paracompact Hausdorff space `X`, a
closed invariant subset `A` and untwisted coefficients they are isomorphic
(`BorelCech.comparison`).

**Construction.** The projections `X ← EG × X → EG ×_G X` induce maps

`Ȟⁿ_G(X, A; M) → Ȟⁿ_G(EG × X, EG × A; M) ← Ȟⁿ(EG ×_G X, EG ×_G A; M)`,

where the first two groups are defined by invariant coverings. The second map is an isomorphism,
since `G` acts freely on the paracompact Hausdorff space `EG × X` (`CechBorel.isIso_fromOrbits`).
The first map is an isomorphism, since `EG` is contractible and since equivariant maps that induce
isomorphisms without the group induce isomorphisms with the group
(`CechBorel.bijective_equivariantMap_of_cech`).

* `BorelCech.pullOver`, `BorelCech.orbitsOver`: the two maps, for any `G`-space `E`;
* `BorelCech.comparison`: **the comparison isomorphism**; `BorelCech.comparison_eq_iff`: its
  characterization, `BorelCech.orbitsOver_toStage_comparison`: the form for the stages `E_N`;
* `BorelCech.comparison_naturality`: naturality for homomorphisms of finite groups and equivariant
  maps;
* `BorelCech.comparison_cup`, `BorelCech.comparison_one`: it is multiplicative;
* `BorelCech.comparison_act`: it is linear over `H^*(BG; R)`;
* `BorelCech.fibreMap_comparison`: it is compatible with the restriction to the fibre.

The compatibility with the connecting maps is in `TopComb.BorelCech.FiniteGroupsConnecting`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction TopComb.CechBorel TopComb.JoinStages
open scoped Pointwise

namespace TopComb.BorelCech

universe u v

section Composites

variable {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G₁ X] [MulAction G₂ Y] [MulAction G₃ Z]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₂ M₂} {ρ₃ : Representation R G₃ M₃}

/-- Composites of the maps of Čech–Borel cohomology, on elements and for maps that agree with the
composites. -/
theorem cohomologyInMap_cohomologyInMap {α : G₁ →* G₂} {β : G₂ →* G₃} {γ : G₁ →* G₃}
    {f : X → Y} {g : Y → Z} {h : X → Z} (hγ : β.comp α = γ) (hh : g ∘ f = h) (hf : Continuous f)
    (hfe : ∀ c x, f (c • x) = α c • f x) (hg : Continuous g) (hge : ∀ c x, g (c • x) = β c • g x)
    (hhc : Continuous h) (hhe : ∀ c x, h (c • x) = γ c • h x) {A B : Set X} {A' B' : Set Y}
    {A'' B'' : Set Z} (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ g ⁻¹' A'')
    (hB' : B' ⊆ g ⁻¹' B'') (hA'' : A ⊆ h ⁻¹' A'') (hB'' : B ⊆ h ⁻¹' B'') (φ : CoeffHom α ρ₂ ρ₁)
    (ψ : CoeffHom β ρ₃ ρ₂) (χ : CoeffHom γ ρ₃ ρ₁)
    (hχ : φ.toLinearMap ∘ₗ ψ.toLinearMap = χ.toLinearMap) {n : ℕ}
    (x : cohomologyIn A'' B'' ρ₃ n) :
    (cohomologyInMap α hf hfe hA hB φ n).hom ((cohomologyInMap β hg hge hA' hB' ψ n).hom x) =
      (cohomologyInMap γ hhc hhe hA'' hB'' χ n).hom x := by
  subst hγ hh
  obtain ⟨χ, hχ'⟩ := χ
  obtain rfl : _ = χ := hχ
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp (α := α) (β := β) hf
    hfe hg hge hhc hhe hA hB hA' hB' hA'' hB'' ψ φ n)) x).symm

end Composites

/-- A pairing of modules as a pairing of trivial representations. -/
abbrev trivialPairing (G : Type) [Group G] {R : Type v} [CommRing R]
    {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    CoeffPairing (trivialCoeff G M₁) (trivialCoeff G M₂) (trivialCoeff G M₃) :=
  ⟨μ, fun _ _ _ => rfl⟩

/-! ### The two projections -/

section Over

variable {G : Type} [Group G] (E : Type u) {X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]

/-- **The projection to `E ×_G X`** induces
`Ȟⁿ(E ×_G X, E ×_G A; M) → Ȟⁿ_G(E × X, E × A; M)`, with the group on the right defined by invariant
coverings. -/
def orbitsOver (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E X A M n ⟶
      CechBorel.cohomology (G := G) (Prod.snd ⁻¹' A : Set (E × X)) (trivialCoeff G M) n :=
  fromOrbits (G := G) (Prod.snd ⁻¹' A) M n

/-- **The projection to `X`** induces `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(E × X, E × A; M)`; both groups are
defined by invariant coverings. -/
def pullOver (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    CechBorel.cohomology (G := G) A (trivialCoeff G M) n ⟶
      CechBorel.cohomology (G := G) (Prod.snd ⁻¹' A : Set (E × X)) (trivialCoeff G M) n :=
  equivariantMap.{u, v} (M := M) (continuous_snd : Continuous (Prod.snd : E × X → X))
    (fun _ _ => rfl) subset_rfl (trivialCoeff G M) n

variable {E} {A B C : Set X} {M M₁ M₂ M₃ : ModuleCat.{max u v} R} {n : ℕ}

/-- The projection to the orbit space on the classes given by coverings of the trivial group. -/
theorem orbitsOver_trivialGroupIso
    (x : CechBorel.cohomology (G := PUnit.{1}) (orbitSet G E A) (trivialCoeff PUnit.{1} M) n) :
    (orbitsOver E A M n).hom ((trivialGroupIso (orbitSet G E A) M n).hom.hom x) =
      (cohomologyInMap (1 : G →* PUnit.{1}) (f := Quotient.mk (orbitRel G (E × X)))
        continuous_quotient_mk' (fun g _ => Quotient.sound ⟨g, rfl⟩) (subset_univ _)
        (subset_preimage_image _ (Prod.snd ⁻¹' A)) (CoeffHom.ofTrivial _ LinearMap.id) n).hom
          x := by
  exact congrArg (cohomologyInMap (1 : G →* PUnit.{1}) (f := Quotient.mk (orbitRel G (E × X)))
        continuous_quotient_mk' (fun g _ => Quotient.sound ⟨g, rfl⟩) (subset_univ _)
        (subset_preimage_image _ (Prod.snd ⁻¹' A)) (CoeffHom.ofTrivial _ LinearMap.id) n).hom
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (trivialGroupIso (orbitSet G E A) M n).hom_inv_id) x)

section Naturality

variable {H : Type} [Group H] {E' Y : Type u} [TopologicalSpace E'] [TopologicalSpace Y]
  [MulAction H E'] [MulAction H Y] {A' : Set Y} {φ : G →* H} {i : C(E, E')} {f : C(X, Y)}
  (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x) (hA : A ⊆ f ⁻¹' A')

/-- The map of the groups of `E × X` and `E' × Y`. -/
def prodOver (M : ModuleCat.{max u v} R) (n : ℕ) :
    CechBorel.cohomology (G := H) (Prod.snd ⁻¹' A' : Set (E' × Y)) (trivialCoeff H M) n ⟶
      CechBorel.cohomology (G := G) (Prod.snd ⁻¹' A : Set (E × X)) (trivialCoeff G M) n :=
  cohomologyInMap φ (f := i.prodMap f) (i.prodMap f).continuous
    (fun g p => Prod.ext (hi g p.1) (hf g p.2)) (subset_univ _) (fun _ hp => hA hp)
    (CoeffHom.ofTrivial _ LinearMap.id) n

/-- **The projection to the orbit space is natural.** -/
theorem orbitsOver_mapOver (y : cohomologyOver H E' Y A' M n) :
    (orbitsOver E A M n).hom ((mapOver φ i f hi hf hA M n).hom y) =
      (prodOver hi hf hA M n).hom ((orbitsOver E' A' M n).hom y) := by
  obtain ⟨y, rfl⟩ := (trivialGroupIso (orbitSet H E' A') M n).toLinearEquiv.surjective y
  have h₁ : (mapOver φ i f hi hf hA M n).hom ((trivialGroupIso (orbitSet H E' A') M n).hom.hom y) =
      _ := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (trivialGroupIso_naturality (M := M)
        (assocMap φ i f hi hf).continuous (orbitSet_subset_preimage φ i f hi hf hA) n)) y).symm
  refine (congrArg (orbitsOver E A M n).hom h₁).trans ?_
  refine (orbitsOver_trivialGroupIso _).trans ?_
  refine Eq.trans ?_ (congrArg (prodOver hi hf hA M n).hom (orbitsOver_trivialGroupIso y).symm)
  have hhe : ∀ (g : G) (p : E × X), (Quotient.mk (orbitRel H (E' × Y)) ∘ i.prodMap f) (g • p) =
      (1 : G →* PUnit.{1}) g • (Quotient.mk (orbitRel H (E' × Y)) ∘ i.prodMap f) p := fun g p =>
    Quotient.sound ⟨φ g, Prod.ext (hi g p.1).symm (hf g p.2).symm⟩
  have hB : (Prod.snd ⁻¹' A : Set (E × X)) ⊆
      (Quotient.mk (orbitRel H (E' × Y)) ∘ i.prodMap f) ⁻¹' orbitSet H E' A' :=
    fun p hp => mk_mem_orbitSet_of_mem (hA hp)
  refine (cohomologyInMap_cohomologyInMap (f := Quotient.mk (orbitRel G (E × X)))
    (g := assocMap φ i f hi hf) (γ := (1 : G →* PUnit.{1})) (A := univ) (A' := univ)
    (A'' := univ) (h := Quotient.mk (orbitRel H (E' × Y)) ∘ i.prodMap f)
    (MonoidHom.ext fun _ => rfl) rfl _ _ _ _
    (continuous_quotient_mk'.comp (i.prodMap f).continuous) hhe
    _ _ _ _
    (subset_univ _) hB
    (CoeffHom.ofTrivial (1 : G →* PUnit.{1}) LinearMap.id) (CoeffHom.id _)
    (CoeffHom.ofTrivial _ LinearMap.id) rfl y).trans ?_
  exact (cohomologyInMap_cohomologyInMap (γ := (1 : G →* PUnit.{1})) (A := univ) (A' := univ)
    (A'' := univ) (h := Quotient.mk (orbitRel H (E' × Y)) ∘ i.prodMap f)
    (MonoidHom.ext fun _ => rfl) rfl _ _ _ _
    (continuous_quotient_mk'.comp (i.prodMap f).continuous) hhe
    _ _ _ _
    (subset_univ _) hB (CoeffHom.ofTrivial φ LinearMap.id)
    (CoeffHom.ofTrivial (1 : H →* PUnit.{1}) LinearMap.id) (CoeffHom.ofTrivial _ LinearMap.id) rfl
      y).symm

/-- **The projection to the `G`-space is natural.** -/
theorem pullOver_naturality
    (y : CechBorel.cohomology (G := H) A' (trivialCoeff H M) n) :
    (pullOver E A M n).hom ((cohomologyInMap φ f.continuous hf (subset_univ univ) hA
        (CoeffHom.ofTrivial _ LinearMap.id) n).hom y) =
      (prodOver hi hf hA M n).hom ((pullOver E' A' M n).hom y) :=
  (cohomologyInMap_cohomologyInMap (γ := φ) (A := univ) (A' := univ) (A'' := univ)
    (h := f ∘ (Prod.snd : E × X → X)) (MonoidHom.comp_id φ) rfl continuous_snd (fun _ _ => rfl)
    f.continuous hf (f.continuous.comp continuous_snd) (fun g p => hf g p.2) (subset_univ _)
    subset_rfl (subset_univ _) hA (subset_univ _) (fun _ hp => hA hp) (CoeffHom.id _)
    (CoeffHom.ofTrivial _ LinearMap.id) (CoeffHom.ofTrivial _ LinearMap.id) rfl y).trans
  (cohomologyInMap_cohomologyInMap (γ := φ) (A := univ) (A' := univ) (A'' := univ)
    (f := i.prodMap f) (g := (Prod.snd : E' × Y → Y)) (B' := Prod.snd ⁻¹' A')
    (B := (Prod.snd : E × X → X) ⁻¹' A)
    (h := f ∘ (Prod.snd : E × X → X)) (MonoidHom.id_comp φ) rfl (i.prodMap f).continuous
    (fun g p => Prod.ext (hi g p.1) (hf g p.2)) continuous_snd (fun _ _ => rfl)
    (f.continuous.comp continuous_snd) (fun g p => hf g p.2) (subset_univ _) (fun _ hp => hA hp)
    (subset_univ _) subset_rfl (subset_univ _) (fun _ hp => hA hp)
    (CoeffHom.ofTrivial _ LinearMap.id) (CoeffHom.id _) (CoeffHom.ofTrivial _ LinearMap.id) rfl
    y).symm

end Naturality

/-- **The projection to the orbit space is multiplicative.** -/
theorem orbitsOver_cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)
    (x : cohomologyOver G E X A M₁ p) (y : cohomologyOver G E X B M₂ q) :
    (orbitsOver E C M₃ n).hom (cup μ hC h x y) =
      CechBorel.cup.{u, v} (B₁ := Prod.snd ⁻¹' A) (B₂ := Prod.snd ⁻¹' B)
        (trivialPairing.{u, v} G μ) univ (fun _ hp => hC hp) h ((orbitsOver E A M₁ p).hom x)
          ((orbitsOver E B M₂ q).hom y) := by
  obtain ⟨x, rfl⟩ := (trivialGroupIso (orbitSet G E A) M₁ p).toLinearEquiv.surjective x
  obtain ⟨y, rfl⟩ := (trivialGroupIso (orbitSet G E B) M₂ q).toLinearEquiv.surjective y
  have h₁ := trivialGroupIso_cup μ (orbitSet_subset_union (G := G) (E := E) hC) h x y
  refine (congrArg (orbitsOver E C M₃ n).hom h₁.symm).trans ?_
  refine (orbitsOver_trivialGroupIso _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => CechBorel.cup.{u, v} (B₁ := Prod.snd ⁻¹' A)
    (B₂ := Prod.snd ⁻¹' B) (trivialPairing.{u, v} G μ) univ (fun _ hp => hC hp) h a b)
      (orbitsOver_trivialGroupIso x).symm (orbitsOver_trivialGroupIso y).symm)
  exact cohomologyInMap_cup continuous_quotient_mk' _ (trivialPairing.{u, v} G μ)
    (trivialPairing PUnit.{1} μ) _ _ (subset_univ _) _ _ _ _ _ _ (fun _ _ => rfl) h x y

/-- **The projection to the `G`-space is multiplicative.** -/
theorem pullOver_cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)
    (x : CechBorel.cohomology.{u, v} (G := G) A (trivialCoeff G M₁) p)
    (y : CechBorel.cohomology.{u, v} (G := G) B (trivialCoeff G M₂) q) :
    (pullOver.{u, v} E C M₃ n).hom
        (CechBorel.cup.{u, v} (trivialPairing.{u, v} G μ) univ hC h x y) =
      CechBorel.cup.{u, v} (B₁ := Prod.snd ⁻¹' A) (B₂ := Prod.snd ⁻¹' B)
        (trivialPairing.{u, v} G μ) univ (fun _ hp => hC hp) h
          ((pullOver.{u, v} E A M₁ p).hom x) ((pullOver.{u, v} E B M₂ q).hom y) :=
  cohomologyInMap_cup.{u, v} continuous_snd _ (trivialPairing.{u, v} G μ)
    (trivialPairing.{u, v} G μ) _ _ (subset_univ _) _ _ _ _ _ _ (fun _ _ => rfl) h x y

/-! ### Bijectivity -/

section Bijective

variable [Finite G] [ContinuousConstSMul G E] [ContinuousConstSMul G X] [T2Space E] [T2Space X]

omit [TopologicalSpace E] [TopologicalSpace X] [Finite G] [ContinuousConstSMul G E]
  [ContinuousConstSMul G X] [T2Space E] [T2Space X] in
/-- The preimage of an invariant subset is invariant. -/
theorem smul_preimage_snd_subset (hG : ∀ g : G, g • A ⊆ A) (g : G) :
    g • (Prod.snd ⁻¹' A : Set (E × X)) ⊆ Prod.snd ⁻¹' A := by
  rintro _ ⟨p, hp, rfl⟩
  exact hG g ⟨p.2, hp, rfl⟩

variable (E) in
/-- **The projection to the orbit space is an isomorphism** if `G` acts freely on `E` and `E × X` is
paracompact. -/
theorem bijective_orbitsOver [ParacompactSpace (E × X)]
    (hE : ∀ (g : G) (e : E), g • e = e → g = 1) (hG : ∀ g : G, g • A ⊆ A)
    (M : ModuleCat.{max u v} R) (n : ℕ) : Bijective (orbitsOver (G := G) E A M n).hom :=
  have := isIso_fromOrbits (G := G) (Prod.snd ⁻¹' A : Set (E × X)) (smul_preimage_snd_subset hG)
    (fun p _ g hg => hE g p.1 (congrArg Prod.fst hg)) M n
  (ConcreteCategory.isIso_iff_bijective _).1 this

variable (E) in
/-- **The projection to the `G`-space is an isomorphism** if the projections `E × Z → Z` induce
isomorphisms in the cohomology without the group, in the degrees `≤ n`. -/
theorem bijective_pullOver (hE : ∀ (M : ModuleCat.{max u v} R) (Z : Type u) [TopologicalSpace Z],
      ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R
        (ContinuousMap.snd : C(E × Z, Z)))) (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A)
    (M : ModuleCat.{max u v} R) : Bijective (pullOver (G := G) E A M n).hom :=
  bijective_equivariantMap_of_cech (f := (Prod.snd : E × X → X)) continuous_snd (fun _ _ => rfl)
    subset_rfl (smul_preimage_snd_subset hG) hG (fun _ hk N =>
      Cech.bijective_cohomologyMap_snd_pair E (fun Z _ l hl => hE N Z l (hl.trans hk)) hA) M _

end Bijective

end Over

/-! ### The comparison isomorphism -/

section Comparison

/-- The empty subset is invariant. -/
theorem invariant_empty {G X : Type*} [Group G] [MulAction G X] (g : G) : g • (∅ : Set X) ⊆ ∅ :=
  smul_set_empty.subset

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  {R : Type v} [CommRing R] {A B C : Set X} {M M₁ M₂ M₃ : ModuleCat.{v} R} {n : ℕ}

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- `G` acts freely on Milnor's join. -/
theorem eq_one_of_smul_join (g : G) (e : MilnorJoin G) (h : g • e = e) : g = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 0 < e.weight n := by
    by_contra h₀
    push Not at h₀
    have h₁ : e.weight = 0 := funext fun n => le_antisymm (h₀ n) (e.nonneg n)
    have h₂ := e.sum
    rw [h₁] at h₂
    exact zero_ne_one (hasSum_zero.unique h₂)
  have h₁ : ∀ (e' : MilnorJoin G) (h' : 0 < e'.weight n), e' = e →
      e'.label n h' = e.label n hn := by
    rintro _ _ rfl
    rfl
  exact mul_eq_right.1 (h₁ (g • e) hn h)

variable (X) in
/-- The projection `EG × X → EG ×_G X` induces an isomorphism. -/
theorem bijective_orbitsOver_join (hG : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{v} R) (n : ℕ) :
    Bijective (orbitsOver.{0, v} (G := G) (MilnorJoin G) A M n).hom :=
  have := Lashof.t2_join G
  have := Lashof.regular_join G
  have := Lashof.sigmaCompact_join G
  have : ParacompactSpace (MilnorJoin G × X) := Lashof.paracompact_prod
  bijective_orbitsOver _ eq_one_of_smul_join hG M n

omit [ParacompactSpace X] in
/-- The projection `EG × X → X` induces an isomorphism. -/
theorem bijective_pullOver_join (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{v} R)
    (n : ℕ) : Bijective (pullOver.{0, v} (G := G) (MilnorJoin G) A M n).hom :=
  have := Lashof.t2_join G
  have := Lashof.contractible G
  bijective_pullOver _ (fun _ _ _ _ _ => Cech.bijective_map_snd_of_contractible _) hA hG M

/-- **The comparison of invariant coverings with the Borel construction**: for a finite group `G`, a
paracompact Hausdorff `G`-space `X`, a closed invariant subset `A` and a module `M` the equivariant
cohomology defined by the invariant coverings of `X` is the Čech cohomology of
`(EG ×_G X, EG ×_G A)`. -/
def comparison (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{v} R) (n : ℕ) :
    CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n ≃ₗ[R] cohomology G X A M n :=
  (LinearEquiv.ofBijective _ (bijective_pullOver_join hA hG M n)).trans
    (LinearEquiv.ofBijective _ (bijective_orbitsOver_join X hG M n)).symm

variable (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A)

/-- **The characterization of the comparison**: the pullbacks of `x` and of its image to `EG × X`
agree. -/
theorem orbitsOver_comparison (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n) :
    (orbitsOver (MilnorJoin G) A M n).hom (comparison hA hG M n x) =
      (pullOver (MilnorJoin G) A M n).hom x :=
  (LinearEquiv.ofBijective _ (bijective_orbitsOver_join X hG M n)).apply_symm_apply _

theorem comparison_eq_iff (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n)
    (y : cohomology G X A M n) : comparison hA hG M n x = y ↔
      (orbitsOver (MilnorJoin G) A M n).hom y = (pullOver (MilnorJoin G) A M n).hom x := by
  rw [← orbitsOver_comparison hA hG x, (bijective_orbitsOver_join X hG M n).1.eq_iff, eq_comm]

/-- **The comparison at the stages**: for every `N` the pullbacks of `x` and of the restriction of
its image to the stage `E_N` agree in the cohomology of `E_N × X`. -/
theorem orbitsOver_toStage_comparison (N : ℕ)
    (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n) :
    (orbitsOver (JoinStages.stage G N) A M n).hom
        ((toStage N A M n).hom (comparison hA hG M n x)) =
      (pullOver (JoinStages.stage G N) A M n).hom x := by
  refine (orbitsOver_mapOver _ _ _ _).trans ?_
  rw [orbitsOver_comparison]
  refine (pullOver_naturality (φ := MonoidHom.id G) (i := stageMap G N) (f := .id X)
    (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl A) x).symm.trans (congrArg _ ?_)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_id (G := G) (X := X)
    (A := univ) (B := A) (ρ := trivialCoeff G M) continuous_id (fun _ _ => rfl) subset_rfl
      subset_rfl n)) x

section Naturality

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H] {Y : Type}
  [TopologicalSpace Y] [MulAction H Y] [ContinuousConstSMul H Y] [T2Space Y] [ParacompactSpace Y]
  {A' : Set Y}

/-- **Naturality of the comparison** for a homomorphism `φ : G → H` of finite groups and a
`φ`-equivariant map `f : (X, A) → (Y, A')`. -/
theorem comparison_naturality (hA' : IsClosed A') (hG' : ∀ g : H, g • A' ⊆ A') (φ : G →ₜ* H)
    (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x) (h : A ⊆ f ⁻¹' A')
    (y : CechBorel.cohomology.{0, v} (G := H) A' (trivialCoeff H M) n) :
    comparison hA hG M n ((cohomologyInMap φ.toMonoidHom f.continuous hf (subset_univ univ) h
        (CoeffHom.ofTrivial _ LinearMap.id) n).hom y) =
      (map φ f hf h M n).hom (comparison hA' hG' M n y) := by
  rw [comparison_eq_iff]
  refine (orbitsOver_mapOver (MilnorJoin.mapHom_smul φ) hf h _).trans ?_
  rw [orbitsOver_comparison]
  exact (pullOver_naturality (MilnorJoin.mapHom_smul φ) hf h y).symm

end Naturality

/-- **The comparison is multiplicative.** -/
theorem comparison_cup {hA : IsClosed A} {hG : ∀ g : G, g • A ⊆ A} (hB : IsClosed B)
    (hGB : ∀ g : G, g • B ⊆ B) (hC : IsClosed C) (hGC : ∀ g : G, g • C ⊆ C)
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hCAB : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)
    (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M₁) p)
    (y : CechBorel.cohomology.{0, v} (G := G) B (trivialCoeff G M₂) q) :
    comparison hC hGC M₃ n (CechBorel.cup.{0, v} (trivialPairing.{0, v} G μ) univ hCAB h x y) =
      cup μ hCAB h (comparison hA hG M₁ p x) (comparison hB hGB M₂ q y) := by
  rw [comparison_eq_iff, orbitsOver_cup, orbitsOver_comparison, orbitsOver_comparison,
    pullOver_cup]

/-- A left unit of the cup product goes to the unit of `Ȟ⁰(EG ×_G X; R)`. -/
theorem comparison_eq_one
    (u : CechBorel.cohomology.{0, v} (G := G) (∅ : Set X)
      (trivialCoeff G (Smith.fieldCoeff.{v, 0} R)) 0)
    (hu : ∀ y : CechBorel.cohomology.{0, v} (G := G) (∅ : Set X)
      (trivialCoeff G (Smith.fieldCoeff.{v, 0} R)) 0,
      CechBorel.cup.{0, v} (trivialPairing.{0, v} G (Smith.smulPairing R
        (Smith.fieldCoeff.{v, 0} R))) univ (subset_union_right (s := (∅ : Set X))) (zero_add 0)
          u y = y) :
    comparison isClosed_empty invariant_empty (Smith.fieldCoeff.{v, 0} R) 0 u =
      one G (MilnorJoin G) X R := by
  obtain ⟨y, hy⟩ := (comparison isClosed_empty invariant_empty (Smith.fieldCoeff.{v, 0} R)
    0).surjective (one G (MilnorJoin G) X R)
  have h₁ := comparison_cup (hA := isClosed_empty) (hG := invariant_empty) isClosed_empty
    invariant_empty isClosed_empty invariant_empty
    (Smith.smulPairing R (Smith.fieldCoeff.{v, 0} R)) (subset_union_right (s := ∅)) (zero_add 0) u y
  rw [hu, hy] at h₁
  exact (h₁.trans (cup_one _)).symm

/-- **The comparison preserves the unit.** -/
theorem comparison_one :
    comparison isClosed_empty invariant_empty (Smith.fieldCoeff.{v, 0} R) 0
      ((CechBorel.fromPoint (X := X) univ 0).hom (classifyingOne G R)) =
        one G (MilnorJoin G) X R := by
  refine comparison_eq_one _ fun y => ?_
  exact CechBorel.one_act (G := G) (ρ := trivialCoeff G (Smith.fieldCoeff.{v, 0} R)) y

/-- The comparison commutes with the characteristic maps `H^*(BG; R) → H^*_G(X; R)`. -/
theorem comparison_fromPoint {p : ℕ}
    (a : CechBorel.classifyingCohomology.{0, v} G R p) :
    comparison isClosed_empty invariant_empty (Smith.fieldCoeff.{v, 0} R) p
        ((CechBorel.fromPoint (X := X) univ p).hom a) =
      (fromPoint G (MilnorJoin G) R X p).hom
        (comparison (X := PUnit.{1}) isClosed_empty invariant_empty (Smith.fieldCoeff.{v, 0} R) p
          a) :=
  comparison_naturality isClosed_empty invariant_empty isClosed_empty invariant_empty (.id G)
    (.const X PUnit.unit) (fun _ _ => rfl) (empty_subset _) a

/-- **The comparison is linear over the cohomology of the classifying space**:
`a · x ↦ κ(a) · κ(x)`, where `κ` is the comparison for a point and for `X`. -/
theorem comparison_act {p q n : ℕ} (h : p + q = n)
    (a : CechBorel.classifyingCohomology.{0, v} G R p)
    (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) q) :
    comparison hA hG M n (CechBorel.act univ A (trivialCoeff G M) h a x) =
      act h (comparison (X := PUnit.{1}) isClosed_empty invariant_empty
        (Smith.fieldCoeff.{v, 0} R) p a)
        (comparison hA hG M q x) := by
  rw [act_apply, ← comparison_fromPoint]
  exact comparison_cup hA hG hA hG (Smith.smulPairing R M) (subset_union_right (s := ∅)) h _ x

/-- **The comparison is compatible with the restriction to the fibre** `Ȟⁿ(X, A; M)`. -/
theorem fibreMap_comparison (x : CechBorel.cohomology.{0, v} (G := G) A (trivialCoeff G M) n) :
    (fibreMap A M n).hom (comparison hA hG M n x) = (toCech A M n).hom x := by
  have h₀ := orbitsOver_comparison hA hG x
  obtain ⟨y, hy⟩ := (trivialGroupIso (orbitSet G (MilnorJoin G) A) M n).toLinearEquiv.surjective
    (comparison hA hG M n x)
  let e : MilnorJoin G := vertexPoint 0 (1 : G)
  let j : X → MilnorJoin G × X := fun x => (e, x)
  have hj : Continuous j := by fun_prop
  have hje : ∀ (g : PUnit.{1}) (x : X), j (g • x) = (1 : PUnit.{1} →* G) g • j x :=
    fun _ x => (one_smul G (j x)).symm
  rw [← hy] at h₀ ⊢
  have h₁ := (orbitsOver_trivialGroupIso y).symm.trans h₀
  have h₂ := congrArg (cohomologyInMap (1 : PUnit.{1} →* G) hj hje (subset_univ univ)
    (subset_refl A : A ⊆ j ⁻¹' (Prod.snd ⁻¹' A))
      (CoeffHom.ofTrivial (M₁ := M) (1 : PUnit.{1} →* G) LinearMap.id) n).hom h₁
  refine (Cech.trivialGroupIso_tupleMap (fibreIncl G X e) (subset_preimage_fibreIncl e A)
    y).symm.trans ?_
  refine congrArg (trivialGroupIso A M n).hom.hom ?_
  refine Eq.trans ?_ (h₂.trans ?_)
  · exact (cohomologyInMap_cohomologyInMap (f := j)
      (g := Quotient.mk (orbitRel G (MilnorJoin G × X)))
      (h := fibreIncl G X e) (γ := MonoidHom.id PUnit.{1}) (MonoidHom.ext fun _ => rfl) rfl
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ (CoeffHom.id _) rfl y).symm
  · exact cohomologyInMap_cohomologyInMap (h := id) (MonoidHom.ext fun _ => rfl) rfl
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl x

end Comparison

end TopComb.BorelCech
