module

public import TopComb.GCW.HopfTheorem.MapDegree

/-!
# The Hopf theorem for one free relative complex

Let a finite group `W` act on `U`, and let `(U, B)` be a relative `W`-complex with free cells of
dimension at most `n`, `n ≥ 2`. Let `V` be an `(n - 1)`-connected `W`-space with `πₙ V ≅ ℤ`. Suppose
that `Hⁿ(U; ℤ) ≅ ℤ` and `Hⁿ(V; ℤ) ≅ ℤ` are isomorphic `ℤW`-modules, and choose generators. This is
the situation of T. tom Dieck, *Transformation Groups*, p. 127, for `W = WH`, `U = X^H`,
`B = X^{>H}` and `V = Y^H`. For `W`-maps `U → V`:

* `TopComb.HopfPair.degree_modEq`: if the restrictions to `B` are `W`-homotopic, the degrees are
  congruent modulo `|W|` (the step for (4.11)(iii));
* `TopComb.HopfPair.exists_degree_eq`: if `Hⁿ(B; ℤ) = 0`, every degree congruent to `d(f)` modulo
  `|W|` is realized by a `W`-map which agrees with `f` on `B` (the step for (4.11)(ii));
* `TopComb.HopfPair.exists_homotopy`: if `Hⁿ⁻¹(B; ℤ) = 0` and the degrees agree, a `W`-homotopy of
  the restrictions to `B` extends to a `W`-homotopy (the step for (4.11)(iv)).

The hypotheses are collected in `TopComb.HopfPair`. If all homotopy groups of `V` vanish up to
degree `n`, every `W`-homotopy on `B` extends, in every dimension `n ≥ 0`
(`TopComb.RelGCWComplex.exists_homotopy_of_connected`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

variable {W U V : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  [TopologicalSpace U] [T2Space U] [MulAction W U] [ContinuousSMul W U]
  [TopologicalSpace V] [MulAction W V] [ContinuousSMul W V] {B : Set U}

section Whole

variable (K : RelGCWComplex.{0, 0} W (univ : Set U) B)

/-- A `W`-map on `U` as a map on the skeleton of a given dimension. -/
def RelGCWComplex.ofWhole (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u) (n : ℕ) :
    SkeletonGMap K (Y := V) n :=
  ⟨f.comp ⟨Subtype.val, continuous_subtype_val⟩, fun w u ↦ hf w u⟩

omit [DiscreteTopology W] [T2Space U] [ContinuousSMul W U] [ContinuousSMul W V] in
theorem RelGCWComplex.ofWhole_extendable (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (n : ℕ) : (K.ofWhole f hf n).Extendable :=
  ⟨K.ofWhole f hf (n + 1), fun _ ↦ rfl⟩

/-- A homotopy on the base between two maps of `U`. -/
def baseHomotopy {f₀ f₁ : C(U, V)} (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (h0 : ∀ b ∈ B, h (0, b) = f₀ b) (h1 : ∀ b ∈ B, h (1, b) = f₁ b) :
    (f₀.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(B, V)).Homotopy
      (f₁.comp ⟨Subtype.val, continuous_subtype_val⟩) where
  toFun p := h (p.1, p.2)
  continuous_toFun := hc.comp_continuous (by fun_prop) fun p ↦ ⟨mem_univ _, p.2.2⟩
  map_zero_left b := h0 b b.2
  map_one_left b := h1 b b.2

variable {K}

omit [DiscreteTopology W] [T2Space U] in
/-- **No obstruction.** If the free cells of `(U, B)` have dimension at most `n` and `πₖ V = 0` for
`k ≤ n`, every `W`-homotopy on `B` between the restrictions of two `W`-maps `U → V` extends to a
`W`-homotopy between them. -/
theorem RelGCWComplex.exists_homotopy_of_connected [Nonempty V] {n : ℕ}
    (hdim : (univ : Set U) ⊆ K.skeletonLT (n + 1))
    (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)
    (hV : ∀ k < n + 1, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v))
    {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u)
    (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f₀ b) (h1 : ∀ b ∈ B, h (1, b) = f₁ b) :
    ∃ F : C(I × U, V), (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧
      (∀ u, F (0, u) = f₀ u) ∧ (∀ u, F (1, u) = f₁ u) ∧ ∀ t, ∀ b ∈ B, F (t, b) = h (t, b) := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ hfree u) hV (K.ofWhole f₀ hf₀ (n + 1))
    (K.ofWhole f₁ hf₁ (n + 1)) (baseHomotopy h hc h0 h1) fun w t b ↦ hG w t b b.2
  let j : C(I × U, I × K.skeletonLT (n + 1)) :=
    ⟨fun p ↦ (p.1, ⟨p.2, hdim (mem_univ _)⟩), by fun_prop⟩
  refine ⟨k.homotopy.toContinuousMap.comp j,
    fun w t u ↦ k.map_smul w t ⟨u, hdim (mem_univ _)⟩, fun u ↦ ?_, fun u ↦ ?_,
    fun t b hb ↦ hk t ⟨b, hb⟩⟩
  · exact k.homotopy.map_zero_left _
  · exact k.homotopy.map_one_left _

variable (K)

/-- The inclusion of the classical skeleton into `U`. -/
def RelGCWComplex.skeletonIncl (n : ℕ) :
    letI := K.toRelCWComplex
    skeletonObj (univ : Set U) n ⟶ TopCat.of U :=
  letI := K.toRelCWComplex
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

omit [ContinuousSMul W V] in
theorem RelGCWComplex.ofWhole_top (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u) (n : ℕ) :
    letI := K.toRelCWComplex
    (K.ofWhole f hf n).top = K.skeletonIncl (n + 1) ≫ TopCat.ofHom f :=
  rfl

/-- If the skeleton is all of `U`, its inclusion is a homeomorphism. -/
theorem RelGCWComplex.isIso_skeletonIncl {n : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT n) :
    letI := K.toRelCWComplex
    IsIso (K.skeletonIncl n) := by
  let := K.toRelCWComplex
  have hd (u : U) : u ∈ (Topology.RelCWComplex.skeletonLT (univ : Set U) (n : ℕ∞) : Set U) := by
    rw [K.coe_skeletonLT_toRelCWComplex]
    exact hdim (mem_univ u)
  exact ⟨TopCat.ofHom ⟨fun u ↦ ⟨u, hd u⟩, by fun_prop⟩, rfl, rfl⟩

/-- If the skeleton is all of `U`, restriction to it is bijective on cohomology. -/
theorem RelGCWComplex.skeletonIncl_bijective {n : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT n)
    (N : ModuleCat.{0} ℤ) (q : ℕ) :
    letI := K.toRelCWComplex
    Function.Bijective (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := N)
      (K.skeletonIncl n) q) := by
  let := K.toRelCWComplex
  have := K.isIso_skeletonIncl hdim
  have : IsIso (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := N) (K.skeletonIncl n) q) :=
    ((singularCohomologyFunctor Z ℤ N q).map_isIso (K.skeletonIncl n).op)
  exact ConcreteCategory.bijective_of_isIso _

/-- If `Hⁿ(U; ℤ) ≅ ℤ` and the skeleton is all of `U`, the group acts on the cohomology of the
skeleton through the orientation behaviour. -/
theorem RelGCWComplex.skeletonMap_smul {n q : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT n)
    (oU : CohomologyOrientation U q) (w : W) :
    letI := K.toRelCWComplex
    ∀ u : (skeletonObj (univ : Set U) n).singularCohomology Z ℤ Z q,
      TopCat.singularCohomologyMap (skeletonMap univ univ (K.isCellular_smulHom w) n) q u =
        ((orientationSign oU w : ℤˣ) : ℤ) • u := by
  let := K.toRelCWComplex
  intro u
  obtain ⟨v, rfl⟩ := (K.skeletonIncl_bijective hdim Z q).2 u
  have h1 := integralPullback_translation oU w v
  have h2 : skeletonMap univ univ (K.isCellular_smulHom w) n ≫ K.skeletonIncl n =
      K.skeletonIncl n ≫ TopCat.ofHom (translation U w) := by
    ext x
    exact congrArg (fun y : skeletonObj (univ : Set U) n ↦ (y : U))
      (skeletonMap_apply univ univ (K.isCellular_smulHom w) n x)
  have h3 := congrArg (fun φ ↦ TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) φ q) h2
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp] at h3
  refine (ConcreteCategory.congr_hom h3 v).trans ?_
  refine (congrArg (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
    (K.skeletonIncl n) q) h1).trans ?_
  exact map_zsmul _ _ _

/-- A space without points outside the base has the cohomology of the base. -/
theorem RelGCWComplex.isZero_skeletonObj_zero {q : ℕ}
    (hB : IsZero (integralCohomology B q)) :
    letI := K.toRelCWComplex
    IsZero ((skeletonObj (univ : Set U) 0).singularCohomology Z ℤ Z q) := by
  let := K.toRelCWComplex
  have he : (Topology.RelCWComplex.skeletonLT (univ : Set U) ((0 : ℕ) : ℕ∞) : Set U) = B := by
    rw [K.coe_skeletonLT_toRelCWComplex, K.skeletonLT_zero]
  let i : skeletonObj (univ : Set U) 0 ≅ TopCat.of B := TopCat.isoOfHomeo (Homeomorph.setCongr he)
  exact hB.of_iso ((singularCohomologyFunctor Z ℤ Z q).mapIso i.symm.op)

end Whole

/-- The data and hypotheses for the Hopf theorem for one relative complex `(U, B)` with free cells
of dimension at most `n = m + 2`, and an `(n - 1)`-connected space `V` with `πₙ V ≅ ℤ`. -/
structure HopfPair (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (V : Type) [TopologicalSpace V]
    [MulAction W V] [ContinuousSMul W V] (m : ℕ) where
  dim_le : (univ : Set U) ⊆ K.skeletonLT (m + 3)
  free : ∀ u ∉ B, MulAction.stabilizer W u = ⊥
  nonempty : Nonempty V
  connected : ∀ k < m + 2, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v)
  homotopy_equiv : ∀ v : V, Nonempty (HomotopyGroup (Fin (m + 2)) V v ≃* Multiplicative ℤ)
  /-- The orientation of `U`. -/
  source : CohomologyOrientation U (m + 2)
  /-- The orientation of `V`. -/
  target : CohomologyOrientation V (m + 2)
  sign_eq : orientationSign (G := W) source = orientationSign target

namespace HopfPair

variable {K : RelGCWComplex.{0, 0} W (univ : Set U) B} {m : ℕ} (P : HopfPair K V m)

/-- Evaluation on the generator `z(V)`, on the coefficients `Hₙ(V)`. -/
def evaluation : ModuleCat.of ℤ (homologyRep W ℤ V (m + 2)) ⟶ Z :=
  orientationEvaluation P.target

omit [DiscreteTopology W] [T2Space U] in
theorem isIso_evaluation : IsIso P.evaluation := by
  obtain ⟨v⟩ := P.nonempty
  obtain ⟨i⟩ := P.homotopy_equiv v
  exact isIso_orientationEvaluation P.target (fun k hk ↦ P.connected k hk v)
    (LinearEquiv.toModuleIso (AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive i)))

/-- The group acts by the same signs on `Hₙ(V)` and on the cohomology of the top skeleton. -/
theorem sameSigns : K.SameSigns P.evaluation (orientationSign (G := W) P.target) (m + 1) where
  coefficient w := by
    have h1 := integralPullback_translation P.target w P.target.generator
    have h2 := congrArg ((TopCat.of V).singularKronecker ℤ (m + 2)) h1
    rw [map_zsmul] at h2
    exact (TopCat.singularKronecker_naturality (R := Z) (k := ℤ) (M := Z)
      (TopCat.ofHom (translation V w)) (m + 2) P.target.generator).symm.trans h2
  cohomology w u := by
    rw [← P.sign_eq]
    exact K.skeletonMap_smul P.dim_le P.source w u

/-- The degree of a map `U → V`. -/
def degree (f : C(U, V)) : ℤ := mapDegree P.source P.target f

/-- **II(3.19)** for the pair: the absolute class of the difference of two `W`-maps is
`(d(f₀) - d(f₁)) z(U)`. -/
theorem absolute_gamma {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u)
    (k : (K.ofWhole f₀ hf₀ (m + 2)).BelowHomotopy (K.ofWhole f₁ hf₁ (m + 2))) :
    letI := K.toRelCWComplex
    K.absoluteComparison P.evaluation m (k.gammaExtended (K.ofWhole_extendable f₀ hf₀ _)
        (K.ofWhole_extendable f₁ hf₁ _)) =
      TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 3)) (m + 2)
        ((P.degree f₀ - P.degree f₁) • P.source.generator) := by
  let := K.toRelCWComplex
  obtain ⟨v⟩ := P.nonempty
  have hp (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u) :
      pull (R := Z) (n := m + 2) (orientationEvaluation P.target) (K.ofWhole f hf (m + 2)).top =
        TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 3)) (m + 2)
          (P.degree f • P.source.generator) := by
    rw [ofWhole_top, pull_comp]
    exact congrArg _ ((pull_orientationEvaluation P.target (fun k hk ↦ P.connected k hk v) f).trans
      (mapDegree_spec P.source P.target f))
  refine (k.gammaExtended_pull (orientationEvaluation P.target) (K.ofWhole_extendable f₀ hf₀ _)
        (K.ofWhole_extendable f₁ hf₁ _)).trans ?_
  rw [hp f₀ hf₀, hp f₁ hf₁, ← map_sub]
  exact congrArg _ ((sub_eq_add_neg _ _).trans (sub_zsmul _ _ _).symm)

omit [DiscreteTopology W] [T2Space U] in
include P in
theorem isEmpty_cell : IsEmpty (K.cell (m + 3)) :=
  ⟨fun j ↦ (K.charMap_center_mem (m + 3) j).2 (P.dim_le (mem_univ _))⟩

include P in
/-- `Hⁿ` of the top skeleton is infinite cyclic, with a generator read off from `z(U)`. -/
theorem eq_zero_of_card_zsmul [Fintype W] :
    letI := K.toRelCWComplex
    ∀ u : (skeletonObj (univ : Set U) (m + 3)).singularCohomology Z ℤ Z (m + 2),
      (Fintype.card W : ℤ) • u = 0 → u = 0 := by
  let := K.toRelCWComplex
  intro u hu
  obtain ⟨v, rfl⟩ := (K.skeletonIncl_bijective P.dim_le Z (m + 2)).2 u
  rw [← map_zsmul] at hu
  have h1 := (K.skeletonIncl_bijective P.dim_le Z (m + 2)).1 (hu.trans (map_zero _).symm)
  have h2 := congrArg P.source h1
  rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at h2
  have h3 : P.source v = 0 := h2.resolve_left (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
  rw [P.source.injective (h3.trans (map_zero _).symm), map_zero]

/-- **Theorem II(4.11)(iii) for one free pair.** If two `W`-maps `U → V` are `W`-homotopic on `B`,
their degrees are congruent modulo `|W|`. -/
theorem degree_modEq [Fintype W] {f₀ f₁ : C(U, V)} (hf₀ : ∀ (w : W) u, f₀ (w • u) = w • f₀ u)
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u)
    (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f₀ b) (h1 : ∀ b ∈ B, h (1, b) = f₁ b) :
    P.degree f₀ ≡ P.degree f₁ [ZMOD Fintype.card W] := by
  let := K.toRelCWComplex
  have := P.nonempty
  obtain ⟨k, -⟩ := K.exists_belowHomotopy (fun u _ ↦ P.free u) P.connected
    (K.ofWhole f₀ hf₀ (m + 2)) (K.ofWhole f₁ hf₁ (m + 2)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  obtain ⟨u, hu⟩ := P.sameSigns.absoluteComparison_dvd
    (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _)
    (k.gammaExtended (K.ofWhole_extendable f₀ hf₀ _) (K.ofWhole_extendable f₁ hf₁ _))
  rw [P.absolute_gamma hf₀ hf₁ k] at hu
  obtain ⟨v, rfl⟩ := (K.skeletonIncl_bijective P.dim_le Z (m + 2)).2 u
  rw [← map_zsmul] at hu
  have h2 := congrArg P.source ((K.skeletonIncl_bijective P.dim_le Z (m + 2)).1 hu)
  rw [map_zsmul, map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
    smul_eq_mul, smul_eq_mul, mul_one] at h2
  exact (Int.modEq_iff_dvd.2 ⟨P.source v, h2⟩).symm

/-- **Theorem II(4.11)(ii) for one free pair.** If `Hⁿ(B; ℤ) = 0`, every integer congruent to
`d(f)` modulo `|W|` is the degree of a `W`-map which agrees with `f` on `B`. -/
theorem exists_degree_eq [Fintype W] (hB : IsZero (integralCohomology B (m + 2)))
    {f : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u) {d : ℤ}
    (hd : d ≡ P.degree f [ZMOD Fintype.card W]) :
    ∃ g : C(U, V), (∀ (w : W) u, g (w • u) = w • g u) ∧ (∀ b ∈ B, g b = f b) ∧
      P.degree g = d := by
  let := K.toRelCWComplex
  have := P.nonempty
  have := P.isIso_evaluation
  have := P.isEmpty_cell
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hd
  let a := K.ofWhole f hf (m + 2)
  let k : a.BelowHomotopy a := .constant fun _ _ ↦ rfl
  obtain ⟨v, hv⟩ := P.sameSigns.exists_absoluteComparison_eq (K.isZero_skeletonObj_zero hB)
    (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (K.skeletonIncl (m + 3)) (m + 2)
      (c • P.source.generator))
  obtain ⟨b, hb, k', hb', -, hk'⟩ := SkeletonGMap.BelowHomotopy.realize_gammaExtended P.connected
    (fun u _ ↦ P.free u) k (K.ofWhole_extendable f hf _) v
  obtain ⟨g, hg, rfl⟩ : ∃ (g : C(U, V)) (hg : ∀ (w : W) u, g (w • u) = w • g u),
      b = K.ofWhole g hg (m + 2) :=
    ⟨b.toFun.comp ⟨fun u ↦ ⟨u, P.dim_le (mem_univ u)⟩, by fun_prop⟩,
      fun w u ↦ b.map_smul w ⟨u, P.dim_le (mem_univ u)⟩, rfl⟩
  refine ⟨g, hg, fun u hu ↦ hb u (K.base_subset_skeletonLT _ hu), ?_⟩
  have h1 := P.absolute_gamma hf hg k'
  rw [hk', hv, ← map_zsmul] at h1
  have h2 := congrArg P.source ((K.skeletonIncl_bijective P.dim_le Z (m + 2)).1 h1)
  simp only [map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one] at h2
  linarith

/-- **Theorem II(4.11)(iv) for one free pair.** If `Hⁿ⁻¹(B; ℤ) = 0` and two `W`-maps `U → V` have
the same degree, every `W`-homotopy on `B` between them extends to a `W`-homotopy on `U`. -/
theorem exists_homotopy [Finite W] (hB : IsZero (integralCohomology B (m + 1)))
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
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ P.free u) P.connected
    (K.ofWhole f₀ hf₀ (m + 2)) (K.ofWhole f₁ hf₁ (m + 2)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  have hz : k.gammaExtended (K.ofWhole_extendable f₀ hf₀ _) (K.ofWhole_extendable f₁ hf₁ _) =
      0 := by
    apply P.sameSigns.absoluteComparison_injective_of_free
      (K.isotropy_eq_bot_of_free (fun u _ ↦ P.free u) _) (K.isZero_skeletonObj_zero hB)
      P.eq_zero_of_card_zsmul
    rw [P.absolute_gamma hf₀ hf₁ k, hd, sub_self, zero_smul, map_zero, K.absoluteComparison_zero]
  obtain ⟨F, hF, hFk⟩ := (k.gammaExtended_zero_iff P.connected (fun u _ ↦ P.free u) _ _).1 hz
  let j : C(I × U, I × K.skeletonLT (m + 3)) :=
    ⟨fun p ↦ (p.1, ⟨p.2, P.dim_le (mem_univ _)⟩), by fun_prop⟩
  refine ⟨F.toContinuousMap.comp j, fun w t u ↦ hF w t ⟨u, P.dim_le (mem_univ _)⟩, fun u ↦ ?_,
    fun u ↦ ?_, fun t b hb ↦ (hFk t ⟨b, hb⟩).trans (hk t ⟨b, hb⟩)⟩
  · exact F.map_zero_left _
  · exact F.map_one_left _

end HopfPair

end TopComb
