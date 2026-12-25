module

public import TopComb.EquivariantHopf.ExtensionClasses.PairClass
public import TopComb.GCW.HopfTheorem.TopDegree

/-!
# Equivariant cohomology in the top degree and the weighted norm

Let a finite group `W` act on `U` and let `(U, B)` be a relative `W`-complex of dimension at most
`n = m + 1`, with free cells. Let `M` be a `ℤW`-module with an isomorphism `e : M ≅ ℤ` under which
`w ∈ W` acts by the sign `ε(w)`. The element `ω = Σ_w ε(w⁻¹) w` of the group ring acts on
`Hⁿ(U, B; ℤ)`, where `w` acts by `w^*`; see (5.23) in A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996,
pp. 102–105. We describe the map `𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; ℤ)` that forgets the action.

* `TopComb.weightedNorm`: the action of `ω` on `Hⁿ(U, B; ℤ)`.
* `TopComb.RelGCWComplex.cochainClass`: the class in `Hⁿ(U, B; ℤ)` of a cellular cochain.
* `TopComb.RelGCWComplex.forgetClass`: the forgetful map `t`; it is bijective for the trivial group.
* `TopComb.RelGCWComplex.exists_normClass`: the norm `ν : Hⁿ(U, B; ℤ) → 𝔥ⁿ_W(U, B; M)`. It is onto,
  `t ν = ω`, and its kernel consists of the sums of elements `u - ε(w⁻¹) w^* u`. Thus
  `𝔥ⁿ_W(U, B; M)` is the group of coinvariants of the twisted `W`-module `Hⁿ(U, B; ℤ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set

namespace TopComb

open Fundamental RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

/-! ### The action of the group ring element `ω` -/

section WeightedNorm

variable {W U : Type} [Group W] [TopologicalSpace U] [MulAction W U] [ContinuousConstSMul W U]
  {B : Set U} (hB : ∀ (w : W), MapsTo (translation U w) B B) (ε : W →* ℤˣ) {n : ℕ}

/-- The action of `ω = Σ_w ε(w⁻¹) w` on `Hⁿ(U, B; ℤ)`, where `w` acts by `w^*`. -/
def weightedNorm [Fintype W] (n : ℕ) :
    integralPairCohomology B n →ₗ[ℤ] integralPairCohomology B n :=
  ∑ w : W, ((ε w⁻¹ : ℤˣ) : ℤ) • pairPullback (translation U w) (hB w) n

theorem weightedNorm_apply [Fintype W] (u : integralPairCohomology B n) :
    weightedNorm hB ε n u =
      ∑ w : W, ((ε w⁻¹ : ℤˣ) : ℤ) • pairPullback (translation U w) (hB w) n u := by
  unfold weightedNorm
  rw [LinearMap.sum_apply]
  rfl

/-- The action of `ω = Σ_w ε(w⁻¹) w` on `Hⁿ(U; ℤ)`, where `w` acts by `w^*`. -/
def absoluteWeightedNorm (U : Type) [TopologicalSpace U] [MulAction W U] [ContinuousConstSMul W U]
    [Fintype W] (ε : W →* ℤˣ) (n : ℕ) : integralCohomology U n →ₗ[ℤ] integralCohomology U n :=
  ∑ w : W, ((ε w⁻¹ : ℤˣ) : ℤ) • integralPullback (translation U w) n

theorem absoluteWeightedNorm_apply [Fintype W] (u : integralCohomology U n) :
    absoluteWeightedNorm U ε n u =
      ∑ w : W, ((ε w⁻¹ : ℤˣ) : ℤ) • integralPullback (translation U w) n u := by
  unfold absoluteWeightedNorm
  rw [LinearMap.sum_apply]
  rfl

/-- The map `j^* : Hⁿ(U, B) → Hⁿ(U)` is linear over the group ring. -/
theorem pairToSpace_weightedNorm [Fintype W] (u : integralPairCohomology B n) :
    pairToSpace B n (weightedNorm hB ε n u) = absoluteWeightedNorm U ε n (pairToSpace B n u) := by
  rw [weightedNorm_apply, absoluteWeightedNorm_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, pairToSpace_pairPullback]

end WeightedNorm

/-! ### The kernel of the norm of cochains -/

section RepNorm

variable {G : Type} [Group G] [Fintype G] {M N : Rep.{0} ℤ G}

/-- If `G` permutes freely a basis of `M`, an additive map with zero norm is a sum of differences
`f - g f g⁻¹`. -/
theorem exists_eq_sum_of_repNorm_eq_zero {ι : Type} (e : Module.Basis (G × ι) ℤ M)
    (he : ∀ (g g' : G) (i : ι), M.ρ g (e (g', i)) = e (g * g', i)) (f : M →+ N)
    (hf : repNorm f = 0) :
    ∃ c : G → (M →+ N), ∀ x, f x = ∑ g, (c g x - N.ρ g (c g (M.ρ g⁻¹ x))) := by
  classical
  let c (g : G) : M →+ N :=
    ((Finsupp.linearCombination ℤ fun p : G × ι ↦ if p.1 = g⁻¹ then f (e p) else 0).comp
      e.repr.toLinearMap).toAddMonoidHom
  have hc (g : G) (p : G × ι) : c g (e p) = if p.1 = g⁻¹ then f (e p) else 0 := by
    change Finsupp.linearCombination ℤ _ (e.repr (e p)) = _
    rw [e.repr_self, Finsupp.linearCombination_single]
    exact @one_smul ℤ N _ N.hV2.toMulAction _
  refine ⟨c, fun x ↦ ?_⟩
  let r : M →+ N := ∑ g, (c g - (N.ρ g).toAddMonoidHom.comp ((c g).comp (M.ρ g⁻¹).toAddMonoidHom))
  have hr (x : M) : r x = ∑ g, (c g x - N.ρ g (c g (M.ρ g⁻¹ x))) := by
    simp only [r, AddMonoidHom.finsetSum_apply]
    rfl
  rw [← hr]
  have hL : intLinear f = intLinear r := by
    refine e.ext fun p ↦ ?_
    change f (e p) = r (e p)
    obtain ⟨g', i⟩ := p
    rw [hr, Finset.sum_sub_distrib]
    have h1 : ∑ g, c g (e (g', i)) = f (e (g', i)) := by
      rw [Finset.sum_eq_single g'⁻¹]
      · rw [hc, ite_eq_left (inv_inv g').symm]
      · intro g _ hg
        rw [hc, ite_eq_right]
        exact fun h ↦ hg (inv_eq_iff_eq_inv.2 h).symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have h2 : ∑ g, N.ρ g (c g (M.ρ g⁻¹ (e (g', i)))) = 0 := by
      by_cases hg' : g' = 1
      · subst hg'
        have h3 := repNorm_apply f (e ((1 : G), i))
        rw [hf] at h3
        refine Eq.trans (Finset.sum_congr rfl fun g _ ↦ ?_) h3.symm
        rw [he, hc, ite_eq_left (mul_one _)]
      · refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [he, hc, ite_eq_right (fun h ↦ hg' (mul_eq_left.1 h)), map_zero]
    rw [h1, h2, sub_zero]
  exact LinearMap.congr_fun hL x

end RepNorm

namespace RelGCWComplex

variable {W U : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  [TopologicalSpace U] [T2Space U] [MulAction W U] [ContinuousSMul W U] {B : Set U}
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) {m : ℕ}

omit [DiscreteTopology W] [T2Space U] [ContinuousSMul W U] in
/-- If a skeleton is everything there are no cells of higher dimension. -/
theorem isEmpty_cell_of_dim {n : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT n) :
    IsEmpty (K.cell n) :=
  ⟨fun j ↦ (K.charMap_center_mem n j).2 (hdim (mem_univ _))⟩

omit [DiscreteTopology W] [T2Space U] in
include K in
/-- Translations preserve the base. -/
theorem mapsTo_translation (w : W) : MapsTo (translation U w) B B :=
  fun _ hx ↦ K.smul_mem_base w hx

/-- The inclusion of the pair `(Uₙ, B)` into the pair `(U, B)`. -/
def basePairIncl (n : ℕ) :
    letI := K.toRelCWComplex
    skeletonBasePair (univ : Set U) n ⟶ TopPair.ofSubset (X := TopCat.of U) B :=
  letI := K.toRelCWComplex
  TopPair.ofHom (K.skeletonIncl (n + 1))
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, by
      have h := (K.mem_skeletonLT_toRelCWComplex (n := 0)).1 x.2
      rwa [K.skeletonLT_zero] at h⟩, by fun_prop⟩) rfl

theorem isIso_basePairIncl {n : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT (n + 1)) :
    letI := K.toRelCWComplex
    IsIso (K.basePairIncl n) := by
  let := K.toRelCWComplex
  have : IsIso (TopPair.Hom.fst (K.basePairIncl n)) := K.isIso_skeletonIncl hdim
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun x ↦ ?_
  refine ⟨⟨x.1, (K.mem_skeletonLT_toRelCWComplex (n := 0)).2 ?_⟩, rfl⟩
  rw [K.skeletonLT_zero]
  exact x.2

/-- If `U = Uₙ`, the group `Hⁿ(U, B; ℤ)` is the group `Hⁿ(Uₙ, B; ℤ)` of the skeletal filtration. -/
def pairRestriction (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2)) :
    letI := K.toRelCWComplex
    integralPairCohomology B (m + 1) ≃ₗ[ℤ]
      (skeletonBasePair (univ : Set U) (m + 1)).singularCohomology Z ℤ Z (m + 1) :=
  letI := K.toRelCWComplex
  LinearEquiv.ofBijective (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
    (K.basePairIncl (m + 1)) (m + 1)).hom (by
      have := K.isIso_basePairIncl hdim
      have : IsIso (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
          (K.basePairIncl (m + 1)) (m + 1)) :=
        ⟨TopPair.singularCohomologyMap (inv (K.basePairIncl (m + 1))) (m + 1), by
          rw [← TopPair.singularCohomologyMap_comp, IsIso.inv_hom_id,
            TopPair.singularCohomologyMap_id], by
          rw [← TopPair.singularCohomologyMap_comp, IsIso.hom_inv_id,
            TopPair.singularCohomologyMap_id]⟩
      exact ConcreteCategory.bijective_of_isIso _)

variable (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2))

/-- The class in `Hⁿ(U, B; ℤ)` of an ordinary cellular cochain, for `U = Uₙ` and `n = m + 1`. -/
def cochainClass :
    letI := K.toRelCWComplex
    (cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) →+ integralPairCohomology B (m + 1) :=
  letI := K.toRelCWComplex
  (K.pairRestriction hdim).symm.toAddMonoidHom.comp (onSkeletonHom univ Z Z m)

theorem pairRestriction_cochainClass
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) :
    letI := K.toRelCWComplex
    K.pairRestriction hdim (K.cochainClass hdim a) = onSkeletonHom univ Z Z m a :=
  (K.pairRestriction hdim).apply_symm_apply _

theorem cochainClass_surjective : Function.Surjective (K.cochainClass hdim) := by
  let := K.toRelCWComplex
  intro u
  obtain ⟨a, ha⟩ := onSkeleton_surjective (univ : Set U) Z Z m (K.pairRestriction hdim u)
  exact ⟨a, (congrArg (K.pairRestriction hdim).symm ha).trans (LinearEquiv.symm_apply_apply _ _)⟩

theorem cochainClass_eq_zero_iff
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) :
    letI := K.toRelCWComplex
    K.cochainClass hdim a = 0 ↔
      ∃ b : cellularChainGroup (univ : Set U) Z m ⟶ Z, cellularDifferential univ Z m ≫ b = a := by
  let := K.toRelCWComplex
  rw [← onSkeletonHom_eq_zero_iff (univ : Set U) Z Z m a, ← K.pairRestriction_cochainClass hdim]
  exact (map_eq_zero_iff _ (K.pairRestriction hdim).injective).symm

/-- The class of a translated cochain. -/
theorem cochainClass_translate (w : W)
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) :
    letI := K.toRelCWComplex
    K.cochainClass hdim
        (cellularChainGroupMap univ univ (K.isCellular_smulHom w) Z (m + 1) ≫ a) =
      pairPullback (translation U w) (K.mapsTo_translation w) (m + 1)
        (K.cochainClass hdim a) := by
  let := K.toRelCWComplex
  apply (K.pairRestriction hdim).injective
  rw [K.pairRestriction_cochainClass]
  refine (onSkeleton_map (univ : Set U) Z Z univ (K.isCellular_smulHom w) m a).trans ?_
  have h2 : skeletonBasePairMap univ univ (K.isCellular_smulHom w) (m + 1) ≫
      K.basePairIncl (m + 1) = K.basePairIncl (m + 1) ≫
        TopPair.ofSubsetMap (TopCat.ofHom (translation U w)) (K.mapsTo_translation w) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, skeletonBasePairMap_fst,
      TopPair.ofSubsetMap_fst]
    ext x
    exact congrArg (fun y : skeletonObj (univ : Set U) (m + 2) ↦ (y : U))
      (skeletonMap_apply univ univ (K.isCellular_smulHom w) (m + 2) x)
  have h3 := congrArg (fun φ ↦ TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) φ (m + 1))
    h2
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at h3
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h3 (K.cochainClass hdim a))
  exact congrArg _ (K.pairRestriction_cochainClass hdim a).symm

/-! ### The forgetful map -/

variable {M : Rep.{0} ℤ W} (e : ModuleCat.of ℤ M ⟶ Z)

/-- The forgetful map `t : 𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; ℤ)`, `n = m + 1`, followed by a map
`e : M → ℤ` of the coefficients, for a relative complex of dimension at most `n`. -/
def forgetClass : K.cellularCohomology ℤ M (m + 1) →+ integralPairCohomology B (m + 1) :=
  letI := K.toRelCWComplex
  haveI := K.isEmpty_cell_of_dim hdim
  (K.pairRestriction hdim).symm.toAddMonoidHom.comp (K.topForget m e)

theorem forgetClass_topClass (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    haveI := K.isEmpty_cell_of_dim hdim
    K.forgetClass hdim e (K.topClass M m φ) = K.cochainClass hdim (K.forgetCochain φ ≫ e) := by
  have := K.isEmpty_cell_of_dim hdim
  exact congrArg (K.pairRestriction hdim).symm (K.topForget_topClass m e φ)

/-- For the trivial group the forgetful map is bijective. -/
theorem forgetClass_bijective [Subsingleton W] [IsIso e] :
    Function.Bijective (K.forgetClass hdim e) := by
  have := K.isEmpty_cell_of_dim hdim
  let := K.toRelCWComplex
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
    rw [K.forgetClass_topClass, K.cochainClass_eq_zero_iff] at hv
    obtain ⟨b, hb⟩ := hv
    obtain ⟨c, hc⟩ := K.forgetCochain_surjective m (b ≫ inv e)
    refine (K.topClass_eq_zero_iff M m φ).2 ⟨c, K.forgetCochain_injective _ ?_⟩
    rw [K.forgetCochain_d, hc, ← Category.assoc, hb, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · intro u
    obtain ⟨a, rfl⟩ := K.cochainClass_surjective hdim u
    obtain ⟨φ, hφ⟩ := K.forgetCochain_surjective (m + 1) (a ≫ inv e)
    refine ⟨K.topClass M m φ, ?_⟩
    rw [K.forgetClass_topClass, hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-! ### The norm -/

/-- Conjugate cochains have the same norm. -/
theorem cochainNorm_conjCochain [Fintype W] {n : ℕ} (w : W)
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z n ⟶ ModuleCat.of ℤ M) :
    K.cochainNorm (K.conjCochain w a) = K.cochainNorm a := by
  let := K.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  refine LinearMap.ext fun x ↦ (K.cochainNorm_apply _ x).trans
    (Eq.trans ?_ (K.cochainNorm_apply a x).symm)
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun g ↦ ?_
  rw [Equiv.coe_mulRight, map_mul, mul_inv_rev, map_mul]
  rfl

variable {e} {ε : W →* ℤˣ}
  (he : ∀ w : W, ModuleCat.ofHom (M.ρ w) ≫ e = ((ε w : ℤˣ) : ℤ) • e)

include he

/-- The class of the conjugate of a cochain. -/
theorem cochainClass_conjCochain (w : W)
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z (m + 1) ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.cochainClass hdim (K.conjCochain w a ≫ e) = ((ε w : ℤˣ) : ℤ) •
      pairPullback (translation U w⁻¹) (K.mapsTo_translation w⁻¹) (m + 1)
        (K.cochainClass hdim (a ≫ e)) := by
  let := K.toRelCWComplex
  unfold conjCochain
  rw [Category.assoc, Category.assoc, he, K.cochainClass_translate, Preadditive.comp_zsmul,
    map_zsmul, map_zsmul]

variable [Fintype W]

/-- **The class of a norm.** Forgetting the action turns the norm of a cochain into the action of
`ω = Σ_w ε(w⁻¹) w` on its class. -/
theorem cochainClass_cochainNorm
    (a : letI := K.toRelCWComplex
      cellularChainGroup (univ : Set U) Z (m + 1) ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.cochainClass hdim (K.forgetCochain (K.cochainNorm a) ≫ e) =
      weightedNorm K.mapsTo_translation ε (m + 1) (K.cochainClass hdim (a ≫ e)) := by
  let := K.toRelCWComplex
  rw [K.forgetCochain_cochainNorm, Preadditive.sum_comp, map_sum, weightedNorm_apply]
  refine (Finset.sum_congr rfl fun w _ ↦ K.cochainClass_conjCochain hdim he w a).trans ?_
  refine Fintype.sum_equiv (Equiv.inv W) _ _ fun w ↦ ?_
  rw [Equiv.inv_apply, inv_inv]

variable [IsIso e] (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

include hfree

/-- **The norm** `ν : Hⁿ(U, B; ℤ) → 𝔥ⁿ_W(U, B; M)` for a finite group and free cells. It is onto,
composed with the forgetful map it is the action of `ω`, and its kernel consists of the sums of
elements `u - ε(w⁻¹) w^* u`: the equivariant group is the group of coinvariants. -/
theorem exists_normClass :
    ∃ ν : integralPairCohomology B (m + 1) →+ K.cellularCohomology ℤ M (m + 1),
      Function.Surjective ν ∧
      (∀ u, K.forgetClass hdim e (ν u) = weightedNorm K.mapsTo_translation ε (m + 1) u) ∧
      (∀ v, ν (K.forgetClass hdim e v) = Fintype.card W • v) ∧
      ∀ u, ν u = 0 ↔ ∃ c : W → integralPairCohomology B (m + 1), u = ∑ w : W,
        (c w - ((ε w⁻¹ : ℤˣ) : ℤ) •
          pairPullback (translation U w) (K.mapsTo_translation w) (m + 1) (c w)) := by
  have := K.isEmpty_cell_of_dim hdim
  let := K.toRelCWComplex
  have hfr (n : ℕ) : ∀ j, K.isotropy n j = ⊥ :=
    K.isotropy_eq_bot_of_free (fun u _ ↦ hfree u) n
  have hee (a : cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) : (a ≫ inv e) ≫ e = a := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hee' (a : cellularChainGroup (univ : Set U) Z (m + 1) ⟶ ModuleCat.of ℤ M) :
      (a ≫ e) ≫ inv e = a := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨ν, hν⟩ := exists_descend (K.cochainClass_surjective hdim)
    (AddMonoidHom.mk' (fun a ↦ K.topClass M m (K.cochainNorm (a ≫ inv e))) fun a b ↦ by
      rw [Preadditive.add_comp, K.cochainNorm_add, map_add]) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := (K.cochainClass_eq_zero_iff hdim a).1 ha
    refine (K.topClass_eq_zero_iff M m _).2 ⟨K.cochainNorm (b ≫ inv e), ?_⟩
    rw [← K.cochainNorm_boundary, Category.assoc]
  have hν' (a : cellularChainGroup (univ : Set U) Z (m + 1) ⟶ Z) :
      ν (K.cochainClass hdim a) = K.topClass M m (K.cochainNorm (a ≫ inv e)) := hν a
  refine ⟨ν, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
    obtain ⟨a, rfl⟩ := K.cochainNorm_surjective (hfr _) φ
    exact ⟨K.cochainClass hdim (a ≫ e), by rw [hν', hee']⟩
  · obtain ⟨a, rfl⟩ := K.cochainClass_surjective hdim u
    rw [hν', K.forgetClass_topClass, K.cochainClass_cochainNorm hdim he, hee]
  · obtain ⟨φ, rfl⟩ := K.topClass_surjective M m v
    rw [K.forgetClass_topClass, hν', hee', K.cochainNorm_forgetCochain, map_nsmul]
  · obtain ⟨a, rfl⟩ := K.cochainClass_surjective hdim u
    rw [hν', K.topClass_eq_zero_iff] at hu
    obtain ⟨b, hb⟩ := hu
    obtain ⟨b, rfl⟩ := K.cochainNorm_surjective (hfr _) b
    rw [← K.cochainNorm_boundary] at hb
    let a' : cellularChainGroup (univ : Set U) Z (m + 1) ⟶ ModuleCat.of ℤ M :=
      a ≫ inv e - cellularDifferential univ Z m ≫ b
    have ha' : K.cochainNorm a' = 0 := by
      have h1 := K.cochainNorm_add a' (cellularDifferential univ Z m ≫ b)
      rw [sub_add_cancel, hb] at h1
      exact right_eq_add.1 h1
    let r : W × K.cell (m + 1) ≃ K.OrdCell (m + 1) :=
      (Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans
        (K.ordCellEquivOfFree (m + 1) (hfr _)))
    obtain ⟨c, hc⟩ := exists_eq_sum_of_repNorm_eq_zero ((K.cellularBasis ℤ (m + 1)).reindex r.symm)
      (fun w w' i ↦ by
        rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
        exact K.cellularChains_basis ℤ (m + 1) w _) a'.hom.toAddMonoidHom ha'
    let c' (w : W) : cellularChainGroup (univ : Set U) Z (m + 1) ⟶ ModuleCat.of ℤ M :=
      ModuleCat.ofHom (intLinear (c w))
    have h2 : a' = ∑ w, (c' w - K.conjCochain w (c' w)) := by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_sum]
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.sum_apply]
      exact hc x
    have h3 : a = a' ≫ e + cellularDifferential univ Z m ≫ b ≫ e := by
      rw [← Category.assoc, ← Preadditive.add_comp, sub_add_cancel, hee]
    refine ⟨fun w ↦ K.cochainClass hdim (c' w⁻¹ ≫ e), ?_⟩
    rw [h3, map_add, (K.cochainClass_eq_zero_iff hdim _).2 ⟨b ≫ e, rfl⟩, add_zero, h2,
      Preadditive.sum_comp, map_sum]
    refine Fintype.sum_equiv (Equiv.inv W) _ _ fun w ↦ ?_
    rw [Preadditive.sub_comp, map_sub, K.cochainClass_conjCochain hdim he, Equiv.inv_apply]
    simp only [inv_inv]
  · rintro ⟨c, rfl⟩
    rw [map_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    obtain ⟨a, ha⟩ := K.cochainClass_surjective hdim (c w)
    have h1 := K.cochainClass_conjCochain hdim he w⁻¹ (a ≫ inv e)
    have h2 (g : W) (h : g = w) : pairPullback (translation U g) (K.mapsTo_translation g) (m + 1) =
        pairPullback (translation U w) (K.mapsTo_translation w) (m + 1) := by
      subst h
      rfl
    rw [hee, h2 _ (inv_inv w)] at h1
    rw [map_sub, ← ha, ← h1, hν', hν', hee', K.cochainNorm_conjCochain, sub_self]

end RelGCWComplex

end TopComb
