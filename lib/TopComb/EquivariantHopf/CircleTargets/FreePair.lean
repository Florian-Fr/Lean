module

public import TopComb.EquivariantHopf.CircleTargets.Obstruction
public import TopComb.EquivariantHopf.CircleTargets.Orientation
public import TopComb.GCW.HopfTheorem.FreePair

/-!
# The Hopf theorem for one free relative complex, in degrees `n ≥ 1`

Let a finite group `W` act on `U`, and let `(U, B)` be a relative `W`-complex with free cells of
dimension at most `n = m + 1`. Let `V` be an `(n - 1)`-connected `W`-space with `πₙ V ≅ ℤ`. Suppose
that `Hⁿ(U; ℤ) ≅ ℤ` and `Hⁿ(V; ℤ) ≅ ℤ` are isomorphic `ℤW`-modules, and choose generators.
`TopComb.HopfPair` treats `n ≥ 2`; here `n = 1` is included. Then `U` is a graph, relative to `B`,
with `H¹(U; ℤ) ≅ ℤ`, and `V` is path connected with infinite cyclic fundamental group.

* `TopComb.CyclicPair.equivariantClass_difference`: the class of the difference cochain of two
  `W`-maps is `(d(f₀) - d(f₁)) z(U)` (tom Dieck, *Transformation Groups*, (3.19)).
* `TopComb.CyclicPair.degree_modEq`, `exists_degree_eq`, `exists_homotopy`: the steps for
  (4.11)(iii), (ii) and (iv), p. 127.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

section Class

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {m : ℕ} {a b : SkeletonGMap K (Y := Y) (m + 1)}

/-- **II(3.19), coefficient form, for cochains in degrees `n ≥ 1`.** The class in `Hⁿ(Xₙ)` of the
difference cochain is the difference of the pullbacks. -/
theorem RelGCWComplex.SkeletonGMap.BelowHomotopy.equivariantClass_difference {M : ModuleCat.{0} ℤ}
    (e : homology Z (TopCat.of Y) (m + 1) ⟶ M) (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    K.equivariantClass (M := homologyRep G ℤ Y (m + 1)) e (k.difference ℤ) =
      pull (R := Z) (n := m + 1) e a.top - pull (R := Z) (n := m + 1) e b.top := by
  let := K.toRelCWComplex
  obtain ⟨a', he, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  have htop : TopCat.Homotopy a.top a'.top :=
    F.compContinuousMap ⟨Set.inclusion (by rw [K.coe_skeletonLT_toRelCWComplex (m + 2)]),
      continuous_inclusion _⟩
  rw [k.difference_eq ℤ he F hF, pull_eq_of_homotopy (R := Z) (n := m + 1) e htop]
  exact onSkeleton_difference C (n := m) e (map_comp_top_eq he)

/-- The class of a difference vanishes if the difference cochain is a coboundary. -/
theorem RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_eq_zero_of_boundary
    (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (h : ∃ c : (K.cellularChains ℤ).X m ⟶ homologyRep G ℤ Y (m + 1),
      (K.cellularChains ℤ).d (m + 1) m ≫ c = k.difference ℤ) : k.gammaExtended ha hb = 0 := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y (m + 1))
  unfold gammaExtended
  dsimp only
  erw [← map_zero (L.homologyπ (m + 1)).hom,
    L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ m), L.iCycles_moduleCatCyclesMk,
    map_zero, sub_zero]
  exact h

end Class

variable {W U V : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  [TopologicalSpace U] [T2Space U] [MulAction W U] [ContinuousSMul W U]
  [TopologicalSpace V] [MulAction W V] [ContinuousSMul W V] {B : Set U}

/-- The data and hypotheses for the Hopf theorem for one relative complex `(U, B)` with free cells
of dimension at most `n = m + 1`, and an `(n - 1)`-connected space `V` with `πₙ V ≅ ℤ`. -/
structure CyclicPair (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (V : Type) [TopologicalSpace V]
    [MulAction W V] [ContinuousSMul W V] (m : ℕ) where
  dim_le : (univ : Set U) ⊆ K.skeletonLT (m + 2)
  free : ∀ u ∉ B, MulAction.stabilizer W u = ⊥
  nonempty : Nonempty V
  cyclic : CyclicTarget V m
  /-- The orientation of `U`. -/
  source : CohomologyOrientation U (m + 1)
  /-- The orientation of `V`. -/
  target : CohomologyOrientation V (m + 1)
  sign_eq : orientationSign (G := W) source = orientationSign target

namespace CyclicPair

variable {K : RelGCWComplex.{0, 0} W (univ : Set U) B} {m : ℕ} (P : CyclicPair K V m)

/-- Evaluation on the generator `z(V)`, on the coefficients `Hₙ(V)`. -/
def evaluation : ModuleCat.of ℤ (homologyRep W ℤ V (m + 1)) ⟶ Z :=
  orientationEvaluation P.target

omit [DiscreteTopology W] [T2Space U] in
theorem isIso_evaluation : IsIso P.evaluation :=
  P.cyclic.isIso_orientationEvaluation P.target

/-- The group acts by the same signs on `Hₙ(V)` and on the cohomology of the top skeleton. -/
theorem sameSigns : K.SameSigns P.evaluation (orientationSign (G := W) P.target) m where
  coefficient w := by
    have h1 := integralPullback_translation P.target w P.target.generator
    have h2 := congrArg ((TopCat.of V).singularKronecker ℤ (m + 1)) h1
    rw [map_zsmul] at h2
    exact (TopCat.singularKronecker_naturality (R := Z) (k := ℤ) (M := Z)
      (TopCat.ofHom (translation V w)) (m + 1) P.target.generator).symm.trans h2
  cohomology w u := by
    rw [← P.sign_eq]
    exact K.skeletonMap_smul P.dim_le P.source w u

/-- The degree of a map `U → V`. -/
def degree (f : C(U, V)) : ℤ := mapDegree P.source P.target f

/-- **II(3.19)** for the pair: the class of the difference of two `W`-maps is
`(d(f₀) - d(f₁)) z(U)`. -/
theorem equivariantClass_difference {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u)
    (k : (K.ofWhole f₀ hf₀ (m + 1)).BelowHomotopy (K.ofWhole f₁ hf₁ (m + 1))) :
    letI := K.toRelCWComplex
    K.equivariantClass P.evaluation (k.difference ℤ) =
      TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 2)) (m + 1)
        ((P.degree f₀ - P.degree f₁) • P.source.generator) := by
  let := K.toRelCWComplex
  have hp (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u) :
      pull (R := Z) (n := m + 1) (orientationEvaluation P.target) (K.ofWhole f hf (m + 1)).top =
        TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 2)) (m + 1)
          (P.degree f • P.source.generator) := by
    rw [ofWhole_top, pull_comp]
    exact congrArg _ ((P.cyclic.pull_orientationEvaluation P.target f).trans
      (mapDegree_spec P.source P.target f))
  refine (k.equivariantClass_difference (orientationEvaluation P.target)).trans ?_
  rw [hp f₀ hf₀, hp f₁ hf₁, ← map_sub]
  exact congrArg _ ((sub_eq_add_neg _ _).trans (sub_zsmul _ _ _).symm)

include P in
/-- `Hⁿ` of the top skeleton has no torsion. -/
theorem eq_zero_of_card_zsmul [Fintype W] :
    letI := K.toRelCWComplex
    ∀ u : (skeletonObj (univ : Set U) (m + 2)).singularCohomology Z ℤ Z (m + 1),
      (Fintype.card W : ℤ) • u = 0 → u = 0 := by
  let := K.toRelCWComplex
  intro u hu
  obtain ⟨v, rfl⟩ := (K.skeletonIncl_bijective P.dim_le Z (m + 1)).2 u
  rw [← map_zsmul] at hu
  have h1 := (K.skeletonIncl_bijective P.dim_le Z (m + 1)).1 (hu.trans (map_zero _).symm)
  have h2 := congrArg P.source h1
  rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at h2
  have h3 : P.source v = 0 := h2.resolve_left (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
  rw [P.source.injective (h3.trans (map_zero _).symm), map_zero]

/-- **Theorem II(4.11)(iii) for one free pair**, `n ≥ 1`. If two `W`-maps `U → V` are `W`-homotopic
on `B`, their degrees are congruent modulo `|W|`. -/
theorem degree_modEq [Fintype W] {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u)
    (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f₀ b) (h1 : ∀ b ∈ B, h (1, b) = f₁ b) :
    P.degree f₀ ≡ P.degree f₁ [ZMOD Fintype.card W] := by
  let := K.toRelCWComplex
  have := P.nonempty
  obtain ⟨k, -⟩ := K.exists_belowHomotopy (fun u _ ↦ P.free u) P.cyclic.hurewicz.connected
    (K.ofWhole f₀ hf₀ (m + 1)) (K.ofWhole f₁ hf₁ (m + 1)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  obtain ⟨u, hu⟩ := P.sameSigns.equivariantClass_dvd
    (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) (k.difference ℤ)
  rw [P.equivariantClass_difference hf₀ hf₁ k] at hu
  obtain ⟨v, rfl⟩ := (K.skeletonIncl_bijective P.dim_le Z (m + 1)).2 u
  rw [← map_zsmul] at hu
  have h2 := congrArg P.source ((K.skeletonIncl_bijective P.dim_le Z (m + 1)).1 hu)
  rw [map_zsmul, map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
    smul_eq_mul, smul_eq_mul, mul_one] at h2
  exact (Int.modEq_iff_dvd.2 ⟨P.source v, h2⟩).symm

/-- **Theorem II(4.11)(ii) for one free pair**, `n ≥ 1`. If `Hⁿ(B; ℤ) = 0`, every integer congruent
to `d(f)` modulo `|W|` is the degree of a `W`-map which agrees with `f` on `B`. -/
theorem exists_degree_eq [Fintype W] (hB : IsZero (integralCohomology B (m + 1)))
    {f : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u) {d : ℤ}
    (hd : d ≡ P.degree f [ZMOD Fintype.card W]) :
    ∃ g : C(U, V), (∀ (w : W) u, g (w • u) = w • g u) ∧ (∀ b ∈ B, g b = f b) ∧
      P.degree g = d := by
  let := K.toRelCWComplex
  have := P.nonempty
  have := P.isIso_evaluation
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hd
  let a := K.ofWhole f hf (m + 1)
  let k : a.BelowHomotopy a := .constant fun _ _ ↦ rfl
  obtain ⟨φ, hφ⟩ := P.sameSigns.exists_equivariantClass_eq (K.isZero_skeletonObj_zero hB)
    (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 2)) (m + 1)
      (c • P.source.generator))
  obtain ⟨b, hb, k', -, hk'⟩ := P.cyclic.hurewicz.realize_difference
    (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) k φ
  obtain ⟨g, hg, rfl⟩ : ∃ (g : C(U, V)) (hg : ∀ (w : W) u, g (w • u) = w • g u),
      b = K.ofWhole g hg (m + 1) :=
    ⟨b.toFun.comp ⟨fun u ↦ ⟨u, P.dim_le (mem_univ u)⟩, by fun_prop⟩,
      fun w u ↦ b.map_smul w ⟨u, P.dim_le (mem_univ u)⟩, rfl⟩
  refine ⟨g, hg, fun u hu ↦ hb u (K.base_subset_skeletonLT _ hu), ?_⟩
  have h1 := P.equivariantClass_difference hf hg k'
  rw [hk', hφ, ← map_zsmul] at h1
  have h2 := congrArg P.source ((K.skeletonIncl_bijective P.dim_le Z (m + 1)).1 h1)
  simp only [map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one] at h2
  linarith

/-- **Theorem II(4.11)(iv) for one free pair**, `n ≥ 1`. If `Hⁿ⁻¹(B; ℤ) = 0` and two `W`-maps
`U → V` have the same degree, every `W`-homotopy on `B` between them extends to a `W`-homotopy on
`U`. For `n = 1` the condition says that `B` is empty. -/
theorem exists_homotopy [Finite W] (hB : IsZero (integralCohomology B m))
    {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u) (hd : P.degree f₀ = P.degree f₁)
    (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f₀ b) (h1 : ∀ b ∈ B, h (1, b) = f₁ b) :
    ∃ F : C(I × U, V), (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧
      (∀ u, F (0, u) = f₀ u) ∧ (∀ u, F (1, u) = f₁ u) ∧ ∀ t, ∀ b ∈ B, F (t, b) = h (t, b) := by
  let := K.toRelCWComplex
  let := Fintype.ofFinite W
  have := P.nonempty
  have := P.isIso_evaluation
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ P.free u) P.cyclic.hurewicz.connected
    (K.ofWhole f₀ hf₀ (m + 1)) (K.ofWhole f₁ hf₁ (m + 1)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  have hz : k.gammaExtended (K.ofWhole_extendable f₀ hf₀ _) (K.ofWhole_extendable f₁ hf₁ _) =
      0 := by
    apply k.gammaExtended_eq_zero_of_boundary
    apply P.sameSigns.exists_boundary_of_equivariantClass_eq_zero
      (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) (K.isZero_skeletonObj_zero hB)
      P.eq_zero_of_card_zsmul
    rw [P.equivariantClass_difference hf₀ hf₁ k, hd, sub_self, zero_smul, map_zero]
  obtain ⟨F, hF, hFk⟩ := (P.cyclic.hurewicz.gammaExtended_zero_iff (fun u _ ↦ P.free u) k _ _).1 hz
  let j : C(I × U, I × K.skeletonLT (m + 2)) :=
    ⟨fun p ↦ (p.1, ⟨p.2, P.dim_le (mem_univ _)⟩), by fun_prop⟩
  refine ⟨F.toContinuousMap.comp j, fun w t u ↦ hF w t ⟨u, P.dim_le (mem_univ _)⟩, fun u ↦ ?_,
    fun u ↦ ?_, fun t b hb ↦ (hFk t ⟨b, hb⟩).trans (hk t ⟨b, hb⟩)⟩
  · exact F.map_zero_left _
  · exact F.map_one_left _

end CyclicPair

end TopComb
