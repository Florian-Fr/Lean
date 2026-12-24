module

public import TopComb.BorelGeneralGroups.SubgroupModels
public import TopComb.ClassifyingSpaces.Circle.ChernAdditive

/-!
# Restriction to subgroups in the Borel cohomology of topological groups

Let `K` be a subgroup of a topological group `G`, let `X` be a `G`-space and `A` an invariant
subset. The map `EK ×_K X → EG ×_G X` over `Bi : BK → BG` induces the restriction
`res^G_K : H*_G(X, A) → H*_K(X, A)` of T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
III.(1.6)–(1.9). More generally every continuous homomorphism `φ : K → G` and every map `f : X → Y`
with `f (k x) = φ(k) f(x)` induce `H*_G(Y, B) → H*_K(X, A)`
(`TopComb.JoinBorel.changePair`).

* `TopComb.JoinBorel.restrictionPair`: the map of Borel pairs which induces `res^G_K`;
* `TopComb.JoinBorel.restrictionPair_trans`: transitivity, III.(1.8);
* `TopComb.JoinBorel.baseAct`: the product `x y = p_X^*(x) y` of `x ∈ H*(BG)` and `y ∈ H*_G(X, A)`;
* `TopComb.JoinBorel.changePair_baseAct`: maps along homomorphisms are multiplicative, III.(1.7);
* `TopComb.JoinBorel.isInducedSpace_prod`: the `G`-space `G/K × X` is induced from `X` with the
  action of `K`, and `TopComb.JoinBorel.inductionPair_comp_inducedPair`: the composite of
  `pr^* : H*_G(X, A) → H*_G(G/K × X, G/K × A)` with the induction isomorphism is `res^G_K`,
  III.(1.9).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

open MilnorJoin AbelianBundle

/-! ### The module structure over the cohomology of the classifying space -/

section Base

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : SubMulAction G X} {k : Type}
  [CommRing k]

/-- The product `x y = p_X^*(x) ⌣ y ∈ Hⁿ_G(X, A; k)` of `x ∈ Hᵖ(BG; k)` and `y ∈ H^q_G(X, A; k)`,
`p + q = n` (T. tom Dieck, *Transformation Groups*, III.(1.5)). -/
def baseAct (A : SubMulAction G X) {p q n : ℕ} (h : p + q = n) :
    CohomologyGroup k (of (MilnorJoin.Base G)) p →ₗ[k] PairCohomology.Group k (pair A) q →ₗ[k]
      PairCohomology.Group k (pair A) n :=
  (PairCohomology.cup (P := pair A) h).comp (cohomologyMap (projHom G X) p)

/-- The formula for the action of the cohomology of the classifying space. -/
theorem baseAct_apply {p q n : ℕ} (h : p + q = n) (x : CohomologyGroup k (of (MilnorJoin.Base G)) p)
    (y : PairCohomology.Group k (pair A) q) :
    baseAct A h x y = PairCohomology.cup (P := pair A) h (cohomologyMap (projHom G X) p x) y := rfl

/-- The unit class of `BG` acts as the identity. -/
theorem baseAct_one {q : ℕ} (h : 0 + q = q) (y : PairCohomology.Group k (pair A) q) :
    baseAct A h cohomologyOne y = y := by
  have h₁ := cohomologyMap_one (K := k) (projHom G X)
  exact (congrArg (fun x ↦ PairCohomology.cup (P := pair A) h x y) h₁).trans
    (PairCohomology.cup_one h y)

/-- The action is associative: `(x x') y = x (x' y)`. -/
theorem baseAct_cup {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m')
    (hpm : p + m' = n) (x : CohomologyGroup k (of (MilnorJoin.Base G)) p)
    (x' : CohomologyGroup k (of (MilnorJoin.Base G)) q) (y : PairCohomology.Group k (pair A) r) :
    baseAct A hmr (cohomologyCup hpq x x') y = baseAct A hpm x (baseAct A hqr x' y) := by
  have h₁ := cohomologyMap_cup (projHom G X) hpq x x'
  exact (congrArg (fun z ↦ PairCohomology.cup (P := pair A) hmr z y) h₁).trans
    (PairCohomology.cup_assoc hpq hmr hqr hpm _ _ y)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] {Y : Type}
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]

/-- **Maps along homomorphisms are multiplicative** (T. tom Dieck, *Transformation Groups*,
III.(1.7)): let `φ : K → G` be a homomorphism and `f : (Y, B) → (X, A)` a map with
`f (a y) = φ(a) f(y)`. Then `f^*(x y) = (Bφ)^*(x) f^*(y)` for `x ∈ H*(BG)`, `y ∈ H*_G(X, A)`. -/
theorem changePair_baseAct (B : SubMulAction K Y) (φ : K →ₜ* G) (f : C(Y, X))
    (hf : ∀ (a : K) y, f (a • y) = φ a • f y) (hB : ∀ y ∈ B, f y ∈ A) {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (of (MilnorJoin.Base G)) p) (y : PairCohomology.Group k (pair A) q) :
    PairLocalization.rel (ModuleCat.of k k) (changePair B A φ f hf hB) n (baseAct A h x y) =
      baseAct B h (cohomologyMap (ofHom (classifyingMap φ)) p x)
        (PairLocalization.rel (ModuleCat.of k k) (changePair B A φ f hf hB) q y) := by
  let c := changePair B A φ f hf hB
  let x' : CohomologyGroup k (of (Space G X)) p := cohomologyMap (projHom G X) p x
  have h₀ : cohomologyMap (TopPair.Hom.fst c) p x' =
      cohomologyMap (projHom K Y) p (cohomologyMap (ofHom (classifyingMap φ)) p x) := by
    refine (cohomologyMap_comp (ofHom (change φ f hf)) (projHom G X) p x).symm.trans (Eq.trans ?_
      (cohomologyMap_comp (projHom K Y) (ofHom (classifyingMap φ)) p x))
    exact congrArg (fun g ↦ cohomologyMap (K := k) g p x) (changePair_projHom B A φ f hf hB)
  have h₁ := TopPair.singularCup_naturality k c (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h x' y
  exact h₁.symm.trans (congrArg (fun z ↦ PairCohomology.cup (P := pair B) h z
    (PairLocalization.rel (ModuleCat.of k k) c q y)) h₀)

end Base

/-! ### Restriction -/

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- A `G`-invariant subset as a `K`-invariant subset for a subgroup `K`. -/
def restrictSub (K : Subgroup G) (A : SubMulAction G X) : SubMulAction K X where
  carrier := A
  smul_mem' k _ hx := A.smul_mem (k : G) hx

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **The restriction to a subgroup** (T. tom Dieck, *Transformation Groups*, III.(1.6)): the map of
pairs `(EK ×_K X, EK ×_K A) → (EG ×_G X, EG ×_G A)`. -/
def restrictionPair (K : Subgroup G) (A : SubMulAction G X) : pair (restrictSub K A) ⟶ pair A :=
  changePair (restrictSub K A) A (subgroupInclusion K) (ContinuousMap.id X) (fun _ _ ↦ rfl)
    fun _ hx ↦ hx

/-- The inclusion of a subgroup into a larger subgroup as a continuous homomorphism. -/
def subgroupInclusionOfLE {L K : Subgroup G} (h : L ≤ K) : L →ₜ* K :=
  ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk fun x ↦ h x.2⟩

/-- The map of pairs that induces the restriction from `K` to `L ⊆ K`. -/
def restrictionPairOfLE {L K : Subgroup G} (h : L ≤ K) (A : SubMulAction G X) :
    pair (restrictSub L A) ⟶ pair (restrictSub K A) :=
  changePair (restrictSub L A) (restrictSub K A) (subgroupInclusionOfLE h) (ContinuousMap.id X)
    (fun _ _ ↦ rfl) fun _ hx ↦ hx

/-- **Transitivity of the restriction**, `res^G_L = res^K_L ∘ res^G_K` (T. tom Dieck,
*Transformation Groups*, III.(1.8)). -/
theorem restrictionPair_trans {L K : Subgroup G} (h : L ≤ K) (A : SubMulAction G X) :
    restrictionPairOfLE h A ≫ restrictionPair K A = restrictionPair L A :=
  (changePair_comp _ _ _ _ _ _ _ _ _ _ _).trans (changePair_congr rfl rfl)

end Restriction

/-! ### Restriction and induction -/

section Induction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a `G`-space `X` the space `G/K × X` with the diagonal action is induced from `X` with the
action of `K`, along `x ↦ (K, x)`. Compare the homeomorphism `G ×_K X ≅ G/K × X`,
`[g, x] ↦ (g K, g x)`. -/
theorem isInducedSpace_prod :
    IsInducedSpace K (⟨fun x ↦ (((1 : G) : G ⧸ K), x), by fun_prop⟩ : C(X, (G ⧸ K) × X)) where
  map_smul k x := Prod.ext (QuotientGroup.eq.2 (by simp) :
    ((1 : G) : G ⧸ K) = (((k : G) * 1 : G) : G ⧸ K)) rfl
  isOpenQuotientMap := by
    let e : G × X ≃ₜ G × X :=
      { toFun := fun p ↦ (p.1, p.1 • p.2)
        invFun := fun p ↦ (p.1, p.1⁻¹ • p.2)
        left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul p.1 p.2)
        right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul p.1 p.2)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    convert ((QuotientGroup.isOpenQuotientMap_mk (N := K)).prodMap
      (IsOpenQuotientMap.id (X := X))).comp e.isOpenQuotientMap using 1
    exact funext fun p ↦ Prod.ext
      (congrArg (QuotientGroup.mk (s := K)) (mul_one p.1) : ((p.1 * 1 : G) : G ⧸ K) = _) rfl
  exists_of_eq g x x' h := by
    have h₁ : ((g * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := congrArg Prod.fst h
    have hg : g ∈ K := by simpa using QuotientGroup.eq.1 h₁
    exact ⟨⟨g, hg⟩, rfl, congrArg Prod.snd h⟩

variable {K}

/-- **Restriction through induction** (T. tom Dieck, *Transformation Groups*, III.(1.9)): let the
`G`-space `Z` be induced from the `G`-space `X`, considered as a `K`-space, along `j`, and let
`p : Z → X` be an equivariant map with `p j = id`. The composite of
`p^* : H*_G(X, A) → H*_G(Z, G A)` with the induction isomorphism
`H*_G(Z, G A) ≅ H*_K(X, A)` is the restriction `res^G_K`. -/
theorem inductionPair_comp_inducedPair {Z : Type} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {j : C(X, Z)} (h : IsInducedSpace K j) (p : EquivariantMap G Z X)
    (hp : ∀ x, p (j x) = x) (A : SubMulAction G X)
    (hA : ∀ z ∈ inducedSub j (restrictSub K A), p z ∈ A) :
    h.inductionPair (restrictSub K A) ≫ inducedPair (inducedSub j (restrictSub K A)) A p hA =
      restrictionPair K A :=
  (changePair_comp _ _ _ _ _ _ _ _ _ _ _).trans
    (changePair_congr rfl (ContinuousMap.ext hp))

end Induction

end TopComb.JoinBorel
