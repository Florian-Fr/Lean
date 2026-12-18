module

public import TopComb.CompactLie.WeylMorse
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import TauCeti.Topology.Covering.Proper
public import TopComb.CompactLie.LieBridge

/-!
# The Euler characteristics of `G/T` and `G/N(T)`

For a maximal torus `T` of a compact Lie group `G`, with normalizer `N = N(T)`:

* `TopComb.exists_isMorse_quotient_maximalTorus`: `G/T` carries a Morse function whose critical
  points are the cosets `nT`, `n ∈ N`, all of even index;
* `TopComb.eulerChar_quotient_maximalTorus`: `χ(G/T) = ord(N/T)`;
* `TopComb.isCoveringMap_quotientMapOfLE_normalizer`: `G/T → G/N` is a covering map whose fibres
  have `ord(N/T)` points;
* `TopComb.eulerChar_quotient_normalizer`: `χ(G/N) = 1`.

This is Bredon, *Introduction to Compact Transformation Groups*, Proposition 0.6.3 (p. 27). The
proof of `χ(G/T) = ord(N/T)` goes through the Morse function `gT ↦ B(Ad g X, X)` of
`TopComb.isMorse_weylHeight`, for an invariant inner product `B` and a generic `X ∈ Lie(T)`:
its critical points are the elements of the Weyl group `N/T` and their indices are even, so the
alternating count of critical points is `ord(N/T)`. The value `χ(G/N) = 1` then follows from the
multiplicativity of the Euler characteristic in the finite covering `G/T → G/N`.
-/

@[expose] public section

open TauCeti TauCeti.Lie Function Set Topology
open scoped ContDiff Manifold

namespace TopComb

/-! ### Cosets of the normalizer -/

section WeylCoset

variable {G : Type*} [Group G]

/-- **The Weyl group in `G ⧸ K`, translated by `g`**: the function `N(K)/K → G/K`, `nK ↦ gnK`. -/
def weylCosetMap (K : Subgroup G) (g : G) : K.normalizerQuotient → G ⧸ K :=
  Quotient.map' (fun n ↦ g * (n : G)) fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using h

/-- `weylCosetMap K g` sends `nK` to `gnK`. -/
theorem weylCosetMap_mk (K : Subgroup G) (g : G) (n : Subgroup.normalizer (K : Set G)) :
    weylCosetMap K g (n : K.normalizerQuotient) = ((g * n : G) : G ⧸ K) :=
  rfl

/-- The translated Weyl group embeds in `G ⧸ K`. -/
theorem injective_weylCosetMap (K : Subgroup G) (g : G) : Injective (weylCosetMap K g) := by
  intro a b hab
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [weylCosetMap_mk, weylCosetMap_mk, QuotientGroup.eq] at hab
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa [mul_assoc] using hab

/-- **The fibres of `G/K → G/N(K)`** are the translates of the Weyl group. -/
theorem range_weylCosetMap (K : Subgroup G) (g : G) :
    range (weylCosetMap K g) =
      Subgroup.quotientMapOfLE (Subgroup.le_normalizer (H := K)) ⁻¹'
        {(g : G ⧸ Subgroup.normalizer (K : Set G))} := by
  ext x
  induction x using QuotientGroup.induction_on with | H h => ?_
  simp only [mem_range, mem_preimage, Subgroup.quotientMapOfLE_apply_mk, mem_singleton_iff,
    QuotientGroup.eq]
  constructor
  · rintro ⟨w, hw⟩
    induction w using QuotientGroup.induction_on with | H n => ?_
    rw [weylCosetMap_mk, QuotientGroup.eq] at hw
    have hn := Subgroup.le_normalizer (H := K) hw
    have h' := mul_mem (inv_mem hn) (inv_mem n.2)
    simpa [mul_assoc] using h'
  · intro hh
    refine ⟨((⟨g⁻¹ * h, by simpa using inv_mem hh⟩ : Subgroup.normalizer (K : Set G)) :
      K.normalizerQuotient), ?_⟩
    rw [weylCosetMap_mk]
    simp

/-- The fibres of `G/K → G/N(K)` have `ord(N(K)/K)` points. -/
theorem card_preimage_quotientMapOfLE_normalizer (K : Subgroup G) (b : G ⧸ Subgroup.normalizer
    (K : Set G)) :
    Nat.card (Subgroup.quotientMapOfLE (Subgroup.le_normalizer (H := K)) ⁻¹' {b}) =
      Nat.card K.normalizerQuotient := by
  induction b using QuotientGroup.induction_on with | H g => ?_
  rw [← range_weylCosetMap K g]
  exact (Nat.card_congr (Equiv.ofInjective _ (injective_weylCosetMap K g))).symm

end WeylCoset

/-! ### The Morse function on `G/T` -/

section Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {T : Subgroup G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **A Morse function on `G/T` with the Weyl group as critical set.** For a maximal torus `T` of a
compact Lie group `G`, the homogeneous space `G ⧸ T` carries a Morse function whose critical points
are the cosets `nT`, `n ∈ N(T)`, all of even Morse index. It is `gT ↦ B (Ad g X) X`
(`TopComb.weylHeight`), for an `Ad`-invariant inner product `B` on the Lie algebra and `X ∈ Lie(T)`
with `exp X` a topological generator of `T`. -/
theorem exists_isMorse_quotient_maximalTorus (hT : IsMaximalTorus T) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
    ∃ f : G ⧸ T → ℝ, IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I T) f ∧
      criticalPoints 𝓘(ℝ, Subgroup.QuotientModelSpace I T) f = range (weylCosetMap T 1) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, Subgroup.QuotientModelSpace I T) f,
        Even (manifoldMorseIndex 𝓘(ℝ, Subgroup.QuotientModelSpace I T) f x) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
  obtain ⟨X, hX, hgen⟩ := exists_forall_commute_lieExp (I := I) hT
  obtain ⟨B, hBs, hBp, hBi⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hB := lieInvariant_of_isInvariantForm hBi
  have hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z := fun g Y Z ↦ by
    rw [← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
    exact hBi.apply g Y Z
  have hcrit : criticalPoints 𝓘(ℝ, Subgroup.QuotientModelSpace I T) (weylHeight B X T) =
      range (weylCosetMap T 1) := by
    ext q
    induction q using QuotientGroup.induction_on with | H g => ?_
    rw [mk_mem_criticalPoints_weylHeight_iff hT hX hgen hBp hB hBAd, range_weylCosetMap]
    simp [Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq]
  refine ⟨weylHeight B X T, isMorse_weylHeight hT hX hgen hBs hBp hB hBAd, hcrit, fun x hx ↦ ?_⟩
  rw [hcrit] at hx
  obtain ⟨w, rfl⟩ := hx
  induction w using QuotientGroup.induction_on with | H n => ?_
  rw [weylCosetMap_mk, one_mul]
  exact even_manifoldMorseIndex_weylHeight hT hX hgen hBs hBp hB hBAd n.2

variable (I) in
include I in
omit [T2Space G] in
/-- `G ⧸ K` has finite CW type, for a closed subgroup `K` of a compact Lie group with boundaryless
model. -/
private theorem finiteCWType_quotient_aux {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    FiniteCWType (G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hK
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (K : Set G) := hK
  exact FiniteCWType.of_isManifold (G ⧸ K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)

variable (I) in
include I in
/-- `χ(G/T) = ord(N/T)` for a compact Lie group with boundaryless model. -/
private theorem eulerChar_quotient_maximalTorus_aux (hT : IsMaximalTorus T) :
    haveI := finiteCWType_quotient_aux I hT.isTorus.isClosed
    eulerChar (G ⧸ T) = Nat.card T.normalizerQuotient := by
  have := finiteCWType_quotient_aux I hT.isTorus.isClosed
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hT.isTorus.isClosed
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (T : Set G) := hT.isTorus.isClosed
  obtain ⟨f, hf, hcrit, heven⟩ := exists_isMorse_quotient_maximalTorus (I := I) hT
  have hfin := hf.finite_criticalPoints
  rw [← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hfin le_rfl,
    Finset.sum_congr rfl fun x hx ↦ (heven x (hfin.mem_toFinset.1 hx)).neg_one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin,
    ← Nat.card_coe_set_eq, hcrit,
    ← Nat.card_congr (Equiv.ofInjective _ (injective_weylCosetMap T 1))]

end Morse

/-! ### The Euler characteristics -/

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {T : Subgroup G}

include I

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Homogeneous spaces of compact Lie groups have finite CW type**: `G ⧸ K` is homotopy
equivalent to a finite CW complex, for a closed subgroup `K` of a compact Lie group `G`. -/
theorem finiteCWType_quotient {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    FiniteCWType (G ⧸ K) := by
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_of_lieGroup I G
  have : LieGroup (𝓡 d) ∞ G := hL
  exact finiteCWType_quotient_aux (𝓡 d) hK

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- A maximal torus of a Lie group is closed. -/
theorem isClosed_of_isMaximalTorus (hT : IsMaximalTorus T) : IsClosed (T : Set G) :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  hT.isTorus.isClosed

/-- **`χ(G/T) = ord(N/T)`.** For a maximal torus `T` of a compact Lie group `G`, the Euler
characteristic of `G ⧸ T` is the order of the Weyl group `N(T)/T`.
Bredon, *Introduction to Compact Transformation Groups*, Proposition 0.6.3 (p. 27). -/
theorem eulerChar_quotient_maximalTorus (hT : IsMaximalTorus T) :
    haveI := finiteCWType_quotient I (isClosed_of_isMaximalTorus I hT)
    eulerChar (G ⧸ T) = Nat.card T.normalizerQuotient := by
  obtain ⟨_, d, _, hL⟩ := isFiniteDimRealLieGroup_of_lieGroup I G
  have : LieGroup (𝓡 d) ∞ G := hL
  exact eulerChar_quotient_maximalTorus_aux (𝓡 d) hT

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The normalizer of a maximal torus of a Lie group is closed. -/
theorem isClosed_normalizer_of_isMaximalTorus (hT : IsMaximalTorus T) :
    IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  Subgroup.isClosed_normalizer (isClosed_of_isMaximalTorus I hT)

/-- **`G/T → G/N(T)` is a covering map**, for a maximal torus `T` of a compact Lie group `G`. Its
fibres are the translates of the finite Weyl group `N(T)/T`
(`TopComb.card_preimage_quotientMapOfLE_normalizer`). -/
theorem isCoveringMap_quotientMapOfLE_normalizer (hT : IsMaximalTorus T) :
    IsCoveringMap (Subgroup.quotientMapOfLE (Subgroup.le_normalizer (H := T))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (T : Set G) := hT.isTorus.isClosed
  have : IsClosed (Subgroup.normalizer (T : Set G) : Set G) :=
    isClosed_normalizer_of_isMaximalTorus I hT
  set p := Subgroup.quotientMapOfLE (Subgroup.le_normalizer (H := T))
  have hcont : Continuous p := continuous_id.quotient_map' _
  have hopen : IsOpenMap p := by
    intro U hU
    have hpU : p '' U = (QuotientGroup.mk : G → G ⧸ Subgroup.normalizer (T : Set G)) ''
        ((QuotientGroup.mk : G → G ⧸ T) ⁻¹' U) := by
      rw [← image_preimage_eq U QuotientGroup.mk_surjective, ← image_comp,
        preimage_image_preimage]
      rfl
    rw [hpU]
    exact QuotientGroup.isOpenMap_coe _ (hU.preimage QuotientGroup.continuous_mk)
  -- A neighbourhood `V` of `1` with `V⁻¹ V ∩ N(T) ⊆ T`, as `T` is open in `N(T)`.
  obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 (hT.isOpen_subgroupOf_normalizer (I := I))
  have h1t : (1 : G) ∈ t := by
    have h1 : (1 : Subgroup.normalizer (T : Set G)) ∈
        (T.subgroupOf (Subgroup.normalizer (T : Set G)) : Set _) := one_mem _
    rw [← hteq] at h1
    exact h1
  obtain ⟨u, v, hu, hv, h1u, h1v, huv⟩ := isOpen_prod_iff.1
    (ht.preimage (continuous_fst.inv.mul continuous_snd)) 1 1 (by simpa using h1t)
  have hV : ∀ a ∈ u ∩ v, ∀ b ∈ u ∩ v, a⁻¹ * b ∈ Subgroup.normalizer (T : Set G) →
      a⁻¹ * b ∈ T := fun a ha b hb hn ↦ by
    have hmem : (⟨a⁻¹ * b, hn⟩ : Subgroup.normalizer (T : Set G)) ∈ Subtype.val ⁻¹' t :=
      huv (a := (a, b)) ⟨ha.1, hb.2⟩
    rw [hteq] at hmem
    exact hmem
  have hloc : IsLocalHomeomorph p := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    induction x using QuotientGroup.induction_on with | H g => ?_
    have hUo : IsOpen ((QuotientGroup.mk : G → G ⧸ T) '' ((g * ·) '' (u ∩ v))) :=
      QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_left g _ (hu.inter hv))
    refine ⟨_, hUo.mem_nhds ⟨g, ⟨1, ⟨h1u, h1v⟩, mul_one g⟩, rfl⟩, ?_⟩
    refine .of_continuous_injective_isOpenMap (hcont.comp continuous_subtype_val) ?_ ?_
    · rintro ⟨_, _, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, _, ⟨b, hb, rfl⟩, rfl⟩ hab
      have hab' : ((g * a : G) : G ⧸ Subgroup.normalizer (T : Set G)) = (g * b : G) := hab
      rw [QuotientGroup.eq] at hab'
      refine Subtype.ext (QuotientGroup.eq.2 ?_)
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hab' ⊢
      exact hV a ha b hb hab'
    · intro W hW
      rw [domRestrict_eq, image_comp]
      exact hopen _ (hUo.isOpenMap_subtype_val W hW)
  exact hloc.isCoveringMap_of_isProperMap hcont.isProperMap

/-- **`χ(G/N(T)) = 1`.** For a maximal torus `T` of a compact Lie group `G`, the Euler
characteristic of `G ⧸ N(T)` is `1`: the covering `G/T → G/N(T)` has `ord(N(T)/T)` sheets and
`χ(G/T) = ord(N(T)/T)`.
Bredon, *Introduction to Compact Transformation Groups*, Proposition 0.6.3 (p. 27). -/
theorem eulerChar_quotient_normalizer (hT : IsMaximalTorus T) :
    haveI := finiteCWType_quotient I (isClosed_normalizer_of_isMaximalTorus I hT)
    eulerChar (G ⧸ Subgroup.normalizer (T : Set G)) = 1 := by
  have := finiteCWType_quotient I (isClosed_normalizer_of_isMaximalTorus I hT)
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite T.normalizerQuotient := hT.finite_normalizerQuotient (I := I)
  have hp := isCoveringMap_quotientMapOfLE_normalizer I hT
  have hfin : ∀ b, Finite (Subgroup.quotientMapOfLE (Subgroup.le_normalizer (H := T)) ⁻¹' {b}) :=
    fun b ↦ by
      induction b using QuotientGroup.induction_on with | H g => ?_
      rw [← range_weylCosetMap T g]
      infer_instance
  have h := eulerChar_eq_mul_of_isCoveringMap hp hfin
    (card_preimage_quotientMapOfLE_normalizer T)
  rw [eulerChar_quotient_maximalTorus I hT] at h
  have hpos : (Nat.card T.normalizerQuotient : ℤ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  exact (mul_left_cancel₀ hpos (h.symm.trans (mul_one _).symm))

end Euler

end TopComb
