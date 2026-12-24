module

public import TopComb.EquivariantHomotopy.LocalizationLie.BorelFamilies
public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.LocalizationFamilies.CoefficientFamily

/-!
# The localization theorems for discrete groups in the two models of Borel cohomology

For a discrete group `G` the Borel cohomology groups can be formed with the realization of the
countable join of copies of `G` in the weak topology or with Milnor's join. The comparison map of
the two models carries multiplicative sets, the families of subgroups, tautness and local
isomorphisms of one model to those of the other. So the localization theorems for topological groups
in `TopComb.EquivariantHomotopy.LocalizationLie.BorelFamilies` contain the theorems for discrete
groups in the first model. See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
III.(3.2)–(3.8) and III.(3.15), Exercise 4.

* `TopComb.JoinBorel.weakClass`: the class of the first model given by a class of the second;
* `TopComb.JoinBorel.mem_annihilatorFamily_weakClass_iff`: the families of subgroups;
* `TopComb.JoinBorel.isBorelTaut_iff`, `TopComb.JoinBorel.isBorelLocalIso_iff`: tautness and local
  isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction AlgebraicTopology TauCeti

namespace TopComb.JoinBorel

open ClassLocalization (BaseClass IsMultiplicativeSet)

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {k : Type} [CommRing k]
  {M : ModuleCat.{0} k} {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] {n m : ℕ}

local notation "𝕜" => (ModuleCat.of k k)

/-- The class in the model with the weak topology that corresponds to a homogeneous class of the
cohomology of Milnor's classifying space. -/
def weakClass (s : BaseClass (TopCat.of (MilnorJoin.Base G)) k) : BorelClass G k :=
  ⟨s.1, PairLocalization.pull 𝕜 (TopCat.ofHom (comparisonBase G)) s.1 s.2⟩

variable (M X) in
/-- The isomorphism from the model with Milnor's topology to the model with the weak topology. -/
def toWeak (n : ℕ) : ModuleCohomology M G X n →ₗ[k] borelCohomology G X 𝕜 k M n :=
  PairLocalization.pull M (TopCat.ofHom (comparisonMap G X)) n

/-- The comparison homomorphism of the two models of the cohomology of the Borel construction
is bijective. -/
theorem bijective_toWeak [ContinuousConstSMul G X] (n : ℕ) :
    Function.Bijective (toWeak (G := G) M X n) := by
  have := isIso_comparisonMap (G := G) (X := X) 𝕜 k M n
  exact ConcreteCategory.bijective_of_isIso _

/-- The comparison map of the two models of the cohomology of `BG` is bijective. -/
theorem bijective_weakClass : Function.Bijective (weakClass (G := G) (k := k)) := by
  have h (n : ℕ) : Function.Bijective
      (PairLocalization.pull 𝕜 (TopCat.ofHom (comparisonBase G)) n) := by
    have := isIso_comparisonBase (G := G) 𝕜 k 𝕜 n
    exact ConcreteCategory.bijective_of_isIso _
  refine ⟨fun ⟨n, a⟩ ⟨m, b⟩ hab ↦ ?_, fun ⟨n, b⟩ ↦ ?_⟩
  · obtain rfl : n = m := congrArg Sigma.fst hab
    exact congrArg (Sigma.mk n) ((h n).1 (eq_of_heq (Sigma.mk.inj hab).2))
  · obtain ⟨a, rfl⟩ := (h n).2 b
    exact ⟨⟨n, a⟩, rfl⟩

/-- The comparison is natural for equivariant maps. -/
theorem toWeak_modulePull (f : EquivariantMap G X Y) (y : ModuleCohomology M G Y n) :
    toWeak M X n (modulePull M f n y) = borelCohomologyMap f n (toWeak M Y n y) := by
  refine (ClassLocalization.pull_pull _ _ y).trans (Eq.trans ?_
    (ClassLocalization.pull_pull (TopCat.ofHom (AlgebraicTopology.borelMap f)) _ y).symm)
  refine congrArg (fun g ↦ PairLocalization.pull M g n y) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  exact (congrArg (comparisonMap G Y) (AlgebraicTopology.borelMap_mk f e x)).symm

/-- The comparison is compatible with the products with classes of `BG`. -/
theorem toWeak_baseMul (s : BaseClass (TopCat.of (MilnorJoin.Base G)) k) (h : s.1 + n = m)
    (x : ModuleCohomology M G X n) :
    toWeak M X m (baseMul M s h x) =
      borelCupAction k M (weakClass s).1 n m h (weakClass s).2 (toWeak M X n x) := by
  refine (ClassLocalization.pull_mul _ _ h x).trans ?_
  refine congrArg (fun c ↦ ClassLocalization.mul c h (toWeak M X n x)) ?_
  refine (ClassLocalization.pull_pull _ _ _).trans (Eq.trans ?_
    (ClassLocalization.pull_pull (TopCat.ofHom (borelBaseProj G X)) _ s.2).symm)
  refine congrArg (fun g ↦ PairLocalization.pull 𝕜 g s.1 s.2) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  exact ((congrArg (comparisonBase G) (borelBaseProj_mk e x)).trans (comparisonBase_proj e)).symm

variable {S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)}

/-- Multiplicative sets of the two models correspond to each other. -/
theorem isMultiplicative_image_weakClass (hS : IsMultiplicativeSet S) :
    IsMultiplicative (weakClass '' S) where
  one_mem := by
    refine ⟨_, hS.one_mem, congrArg (Sigma.mk 0) ?_⟩
    exact singularCohomologyMap_singularCohomologyZeroOne (k := k) _
  mul_mem := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ rfl
    exact ⟨_, hS.cup_mem a ha b hb, congrArg (Sigma.mk _) (ClassLocalization.pull_cup _ _ _)⟩

/-- **The families of subgroups of the two models agree.** -/
theorem mem_annihilatorFamily_weakClass_iff [IsTopologicalGroup G] {K : Subgroup G} :
    K ∈ TopComb.annihilatorFamily M (weakClass '' S) ↔ K ∈ annihilatorFamily M S := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let a : EquivariantMap G (G ⧸ K) (DiscreteOrbit K) :=
    ⟨⟨id, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  let b : EquivariantMap G (DiscreteOrbit K) (G ⧸ K) :=
    ⟨⟨id, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  have : ContinuousConstSMul G (DiscreteOrbit K) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hab {n : ℕ} (y : ModuleCohomology M G (G ⧸ K) n) : modulePull M a n (modulePull M b n y) =
    y :=
    (modulePull_comp b a y).symm.trans (LinearMap.congr_fun modulePull_id y)
  have hba {n : ℕ} (y : ModuleCohomology M G (DiscreteOrbit K) n) :
      modulePull M b n (modulePull M a n y) = y :=
    (modulePull_comp a b y).symm.trans (LinearMap.congr_fun modulePull_id y)
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
    refine ⟨s, hs, fun n m hm y ↦ ?_⟩
    subst hm
    have h1 : baseMul M s rfl (modulePull M b n y) = 0 := by
      refine (bijective_toWeak _).1 ?_
      rw [toWeak_baseMul, map_zero]
      exact h n _
    rw [← hab (baseMul M s rfl y), modulePull_baseMul, h1, map_zero]
  · rintro ⟨s, hs, h⟩
    refine ⟨_, ⟨s, hs, rfl⟩, fun n y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := DiscreteOrbit K) n).2 y
    refine (toWeak_baseMul s rfl y).symm.trans ?_
    rw [← hba (baseMul M s rfl y), modulePull_baseMul, h, map_zero]
    exact map_zero _

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **Local isomorphisms of the two models agree.** -/
theorem isBorelLocalIso_iff {f : EquivariantMap G X Y} :
    IsBorelLocalIso M (weakClass '' S) f ↔ IsLocalIso M S f := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := h1 n (toWeak M Y n x) (by
        rw [← toWeak_modulePull, hx, map_zero])
      refine ⟨s, hs, fun m hm ↦ ?_⟩
      subst hm
      refine (bijective_toWeak _).1 ?_
      rw [toWeak_baseMul, map_zero]
      exact h
    · obtain ⟨_, ⟨s, hs, rfl⟩, x, hx⟩ := h2 n (toWeak M X n y)
      refine ⟨s, hs, fun m hm ↦ ?_⟩
      subst hm
      obtain ⟨x, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := Y) _).2 x
      refine ⟨x, (bijective_toWeak _).1 ?_⟩
      exact (toWeak_modulePull f x).trans (hx.trans (toWeak_baseMul s rfl y).symm)
  · rintro ⟨h1, h2⟩
    refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := Y) n).2 x
      rw [← toWeak_modulePull] at hx
      obtain ⟨s, hs, h⟩ := h1 n x ((bijective_toWeak _).1 (hx.trans (map_zero _).symm))
      refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
      exact (toWeak_baseMul s rfl x).symm.trans ((congrArg _ (h _ rfl)).trans (map_zero _))
    · obtain ⟨y, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := X) n).2 y
      obtain ⟨s, hs, h⟩ := h2 n y
      obtain ⟨x, hx⟩ := h _ rfl
      refine ⟨_, ⟨s, hs, rfl⟩, toWeak M Y _ x, ?_⟩
      exact (toWeak_modulePull f x).symm.trans ((congrArg _ hx).trans (toWeak_baseMul s rfl y))

omit [ContinuousConstSMul G Y] in
/-- **Tautness in the two models agrees.** -/
theorem isBorelTaut_iff {A : SubMulAction G X} : IsBorelTaut M A ↔ IsModuleTaut M A := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n y ↦ ?_, fun V hAV hV n x hx ↦ ?_⟩
    · obtain ⟨V, hAV, hV, x, hx⟩ := h1 n (toWeak M A n y)
      obtain ⟨x, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := V) n).2 x
      exact ⟨V, hAV, hV, x, (bijective_toWeak _).1 ((toWeak_modulePull _ x).trans hx)⟩
    · obtain ⟨V', hAV', hV'V, hV', h⟩ := h2 V hAV hV n (toWeak M V n x) (by
        rw [← toWeak_modulePull, hx, map_zero])
      refine ⟨V', hAV', hV'V, hV', (bijective_toWeak _).1 ?_⟩
      rw [toWeak_modulePull, h, map_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨fun n y ↦ ?_, fun V hAV hV n x hx ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := A) n).2 y
      obtain ⟨V, hAV, hV, x, rfl⟩ := h1 n y
      exact ⟨V, hAV, hV, toWeak M V n x, (toWeak_modulePull _ x).symm⟩
    · obtain ⟨x, rfl⟩ := (bijective_toWeak (G := G) (M := M) (X := V) n).2 x
      rw [← toWeak_modulePull] at hx
      obtain ⟨V', hAV', hV'V, hV', h⟩ := h2 V hAV hV n x
        ((bijective_toWeak _).1 (hx.trans (map_zero _).symm))
      refine ⟨V', hAV', hV'V, hV', ?_⟩
      rw [← toWeak_modulePull, h, map_zero]

end TopComb.JoinBorel
