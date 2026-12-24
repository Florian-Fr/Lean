module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.Gram
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.NearbySubgroups
public import TopComb.TransformationGroups.SecondClassificationBridge
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# The coset space `N ⧸ S` of `U_{n-2} ⊆ U_{n-1}` is a sphere

Let `K` be `ℂ` or `ℍ`, `n = r + 2`, `H = U_{n-2}(K)` and `L = U_{n-1}(K)`. For the classification of
the `U_n(K)`-spaces with orbit types `U_n/L` over the boundary and `U_n/H` in the interior (Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), Corollary V.6.2, p. 257) we
need the homogeneous space `N ⧸ S` with `N = N(H)/H` and `S = (N(H) ∩ N(L))/H`:

* `TopComb.UnitaryKnot.boundaryHomeomorph`: `N ⧸ S` is the unit sphere of `ℝ ⊕ K`, of dimension
  `2` for `K = ℂ` and `4` for `K = ℍ`, by `n S ↦ hopf(n e₀)`;
* `TopComb.UnitaryKnot.pathConnectedSpace_normalizerQuotient`: `N` is path connected;
* `TopComb.UnitaryKnot.isPreconnected_fixedPointsNormalizer`: `(U_n/L)^H` is connected.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix

namespace TopComb

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ}

variable (K r) in
/-- The normalizer `N(H)` of `H = U_{n-2}(K)`. -/
abbrev Nor : Subgroup (Un K r) := Subgroup.normalizer (stabTwo K r : Set (Un K r))

variable (K r) in
/-- The coset space `N ⧸ S`. -/
abbrev NorQuot : Type :=
  NormalizerQuotient (stabTwo K r) ⧸ normalizerInfQuotient (stabTwo_le_one (K := K) (r := r))

/-- The coordinates of `n e₀` for `n ∈ N(H)`. -/
def firstCoord (A : Un K r) : K × K := (A.1 (Sum.inl 0) (Sum.inl 0), A.1 (Sum.inl 1) (Sum.inl 0))

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem continuous_firstCoord : Continuous (firstCoord : Un K r → K × K) := by
  have h : ∀ i j, Continuous fun A : Un K r => A.1 i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtype_val
  exact (h _ _).prodMk (h _ _)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem mulVec_baseVec (A : Un K r) (k : Fin 2) (i : Fin 2 ⊕ Fin r) :
    (A.1 *ᵥ baseVec K r k) i = A.1 i (Sum.inl k) := by
  rw [baseVec, mulVec_single_one]
  rfl

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem mem_vecStab_mulVec {A B : Un K r} {v : Vec K r} :
    B ∈ vecStab (A.1 *ᵥ v) ↔ A⁻¹ * B * A ∈ vecStab v := by
  rw [← vecStab_map_conj, Subgroup.mem_map]
  constructor
  · rintro ⟨C, hC, rfl⟩
    simpa [mul_assoc] using hC
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- Elements of `N(H)` carry `e₀` into `K²`. -/
theorem mulVec_baseVec_zero (n : Nor K r) :
    n.1.1 *ᵥ baseVec K r 0 = twoVec (firstCoord n.1) := by
  have h : stabTwo K r ≤ vecStab (n.1.1 *ᵥ baseVec K r 0) := fun B hB =>
    mem_vecStab_mulVec.2 ((Subgroup.mem_normalizer_iff''.1 n.2 B).1 hB).1
  rw [eq_twoVec h, mulVec_baseVec, mulVec_baseVec]
  rfl

theorem firstCoord_mem (n : Nor K r) : firstCoord n.1 ∈ TwoSphere K := by
  have h := normSq_mulVec n.1 (baseVec K r 0)
  rw [mulVec_baseVec_zero, normSq_twoVec, baseVec, normSq_single] at h
  change ‖(firstCoord n.1).1‖ ^ 2 + ‖(firstCoord n.1).2‖ ^ 2 = 1
  rw [h, norm_one, one_pow]

theorem baseVec_mul_eq {v : Vec K r} (h : stabOne K r ≤ vecStab v) :
    v = fun i => baseVec K r 0 i * v (Sum.inl 0) := by
  funext i
  by_cases hi : i = Sum.inl 0
  · subst hi
    simp [baseVec]
  · rw [stabOne_le_iff.1 h i hi, baseVec, Pi.single_eq_of_ne hi, zero_mul]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem mem_normalizer_stabOne_iff {A : Un K r} :
    A ∈ Subgroup.normalizer (stabOne K r : Set (Un K r)) ↔
      vecStab (A.1 *ᵥ baseVec K r 0) = stabOne K r := by
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro h
    ext B
    rw [mem_vecStab_mulVec]
    exact (h B).symm
  · intro h B
    rw [← h]
    exact mem_vecStab_mulVec.trans (by rw [h]; rfl)

/-- **`n` and `n'` have the same class in `N ⧸ S` exactly when `hopf(n e₀) = hopf(n' e₀)`.** -/
theorem inv_mul_mem_normalizer_iff (n n' : Nor K r) :
    n.1⁻¹ * n'.1 ∈ Subgroup.normalizer (stabOne K r : Set (Un K r)) ↔
      hopf (firstCoord n.1) = hopf (firstCoord n'.1) := by
  constructor
  · intro h
    have h1 := baseVec_mul_eq (mem_normalizer_stabOne_iff.1 h).ge
    set c := ((n.1⁻¹ * n'.1).1 *ᵥ baseVec K r 0) (Sum.inl 0) with hc
    have h2 : n'.1.1 *ᵥ baseVec K r 0 = fun i => (n.1.1 *ᵥ baseVec K r 0) i * c := by
      rw [← mulVec_mul_right, ← h1, ← mul_mulVec, mul_inv_cancel_left]
    rw [mulVec_baseVec_zero, mulVec_baseVec_zero] at h2
    have h3 : firstCoord n'.1 = ((firstCoord n.1).1 * c, (firstCoord n.1).2 * c) :=
      Prod.ext (congrFun h2 (Sum.inl 0)) (congrFun h2 (Sum.inl 1))
    have h4 : ‖c‖ = 1 := by
      have h5 := firstCoord_mem n'
      have h6 : ‖(firstCoord n.1).1‖ ^ 2 + ‖(firstCoord n.1).2‖ ^ 2 = 1 := firstCoord_mem n
      rw [h3] at h5
      change ‖_ * c‖ ^ 2 + ‖_ * c‖ ^ 2 = 1 at h5
      rw [norm_mul, norm_mul, mul_pow, mul_pow, ← add_mul, h6, one_mul] at h5
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h5
    rw [h3, hopf_mul_right _ h4]
  · intro h
    obtain ⟨c, hc, h1⟩ := eq_mul_of_hopf_eq (firstCoord_mem n) (firstCoord_mem n') h
    have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
    have h2 : n'.1.1 *ᵥ baseVec K r 0 = fun i => (n.1.1 *ᵥ baseVec K r 0) i * c := by
      rw [mulVec_baseVec_zero, mulVec_baseVec_zero, h1]
      funext i
      rcases i with i | i
      · fin_cases i <;> rfl
      · exact (zero_mul c).symm
    rw [mem_normalizer_stabOne_iff, mul_mulVec, h2, mulVec_mul_right, vecStab_mul_right _ hc0,
      ← mul_mulVec, inv_mul_cancel]
    exact congrArg vecStab (one_mulVec _)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem stabTwo_le_normalizer_stabOne :
    stabTwo K r ≤ Subgroup.normalizer (stabOne K r : Set (Un K r)) :=
  stabTwo_le_one.trans Subgroup.le_normalizer

/-- The class in `N ⧸ S` of an element of `N(H)`. -/
def norMk (n : Nor K r) : NorQuot K r :=
  ((n : NormalizerQuotient (stabTwo K r)) : NorQuot K r)

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem continuous_norMk : Continuous (norMk : Nor K r → NorQuot K r) :=
  continuous_quotient_mk'.comp continuous_quotient_mk'

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem norMk_surjective : Surjective (norMk : Nor K r → NorQuot K r) :=
  (QuotientGroup.mk_surjective (s := normalizerInfQuotient stabTwo_le_one)).comp
    (QuotientGroup.mk_surjective (s := (stabTwo K r).subgroupOf (Nor K r)))

theorem norMk_eq_iff {n n' : Nor K r} :
    norMk n = norMk n' ↔ hopf (firstCoord n.1) = hopf (firstCoord n'.1) := by
  rw [← inv_mul_mem_normalizer_iff, norMk, norMk, QuotientGroup.eq, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, mem_normalizerInfQuotient]
  constructor
  · rintro ⟨m, hm, h⟩
    have h1 : (m⁻¹ * (n⁻¹ * n') : Nor K r).1 ∈ stabTwo K r := by
      rw [← Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq.1 h
    have h2 := Subgroup.mul_mem _ hm (stabTwo_le_normalizer_stabOne h1)
    simpa [mul_assoc] using h2
  · exact fun h => ⟨n⁻¹ * n', h, rfl⟩

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem mem_nor_iff {A : Un K r} :
    A ∈ Nor K r ↔ vecStab (A.1 *ᵥ baseVec K r 0) ⊓ vecStab (A.1 *ᵥ baseVec K r 1) =
      stabTwo K r := by
  rw [Subgroup.mem_normalizer_iff'']
  constructor
  · intro h
    ext B
    rw [Subgroup.mem_inf, mem_vecStab_mulVec, mem_vecStab_mulVec]
    exact (h B).symm
  · intro h B
    rw [← h]
    refine ((Subgroup.mem_inf.trans (mem_vecStab_mulVec.and mem_vecStab_mulVec))).trans ?_
    rw [h]
    rfl

/-- Unitary maps preserving `K²` and fixing its complement normalize `H`. -/
theorem exists_nor_firstCoord {x : K × K} (hx : x ∈ TwoSphere K) :
    ∃ n : Nor K r, firstCoord n.1 = x := by
  have hn : normSq (baseVec K r 0) = normSq (twoVec x : Vec K r) := by
    rw [baseVec, normSq_single, normSq_twoVec, norm_one, one_pow]
    exact hx.symm
  obtain ⟨A, hA, hA'⟩ := exists_unitary_mulVec_eq hn
  have hfix : ∀ j : Fin r, A.1 *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inr j) 1 := fun j =>
    hA' _ (by simp [baseVec, twoVec])
  have hinv : ∀ j : Fin r, (A⁻¹).1 *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inr j) 1 :=
    fun j => by
      conv_lhs => rw [← hfix j]
      rw [← mul_mulVec, inv_mul_cancel]
      exact one_mulVec _
  have hA2 : ∀ k (j : Fin r), (A.1 *ᵥ baseVec K r k) (Sum.inr j) = 0 := fun k j => by
    rw [mulVec_baseVec]
    have h1 := congrFun (hinv j) (Sum.inl k)
    rw [mulVec_single_one] at h1
    have h2 : (A⁻¹).1 (Sum.inl k) (Sum.inr j) = 0 := by simpa using h1
    exact star_eq_zero.1 (show star (A.1 (Sum.inr j) (Sum.inl k)) = 0 from h2)
  have hle : ∀ B ∈ stabTwo K r, A⁻¹ * B * A ∈ stabTwo K r := fun B hB =>
    ⟨mem_vecStab_mulVec.1 (stabTwo_le_iff.2 (hA2 0) hB),
      mem_vecStab_mulVec.1 (stabTwo_le_iff.2 (hA2 1) hB)⟩
  have hA3 : ∀ k (j : Fin r), ((A⁻¹).1 *ᵥ baseVec K r k) (Sum.inr j) = 0 := fun k j => by
    rw [mulVec_baseVec]
    have h1 := congrFun (hfix j) (Sum.inl k)
    rw [mulVec_single_one] at h1
    have h2 : A.1 (Sum.inl k) (Sum.inr j) = 0 := by simpa using h1
    change star (A.1 (Sum.inl k) (Sum.inr j)) = 0
    rw [h2, star_zero]
  have hle' : ∀ B ∈ stabTwo K r, A * B * A⁻¹ ∈ stabTwo K r := fun B hB => by
    have h1 := mem_vecStab_mulVec.1 (stabTwo_le_iff.2 (hA3 0) hB)
    have h2 := mem_vecStab_mulVec.1 (stabTwo_le_iff.2 (hA3 1) hB)
    rw [inv_inv] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨⟨A, Subgroup.mem_normalizer_iff''.2 fun B => ⟨hle B, fun h => ?_⟩⟩, ?_⟩
  · simpa [mul_assoc] using hle' _ h
  · change firstCoord A = x
    have h1 := congrFun hA (Sum.inl 0)
    have h2 := congrFun hA (Sum.inl 1)
    rw [mulVec_baseVec] at h1 h2
    exact Prod.ext h1 h2

instance compactSpace_nor : CompactSpace (Nor K r) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer isClosed_stabTwo).isCompact

/-- `hopf(n e₀)` as a point of the sphere. -/
def norHopf (n : Nor K r) : sphere (0 : ESpace K) 1 :=
  ⟨hopf (firstCoord n.1), mem_sphere_zero_iff_norm.2 (norm_hopf_of_mem (firstCoord_mem n))⟩

theorem continuous_norHopf : Continuous (norHopf : Nor K r → sphere (0 : ESpace K) 1) :=
  (continuous_hopf.comp (continuous_firstCoord.comp continuous_subtype_val)).subtype_mk _

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem isQuotientMap_norMk :
    IsQuotientMap (⟨norMk, continuous_norMk⟩ : C(Nor K r, NorQuot K r)) :=
  (QuotientGroup.isQuotientMap_mk _).comp (QuotientGroup.isQuotientMap_mk _)

variable (K r) in
/-- The map `n S ↦ hopf(n e₀)` from `N ⧸ S` to the sphere. -/
def norSphereMap : C(NorQuot K r, sphere (0 : ESpace K) 1) :=
  isQuotientMap_norMk.lift ⟨norHopf, continuous_norHopf⟩ fun _ _ h =>
    Subtype.ext (norMk_eq_iff.1 h)

theorem norSphereMap_norMk (n : Nor K r) : norSphereMap K r (norMk n) = norHopf n :=
  ContinuousMap.congr_fun (isQuotientMap_norMk.lift_comp ⟨norHopf, continuous_norHopf⟩ fun _ _ h =>
    Subtype.ext (norMk_eq_iff.1 h)) n

theorem bijective_norSphereMap : Bijective (norSphereMap K r) := by
  refine ⟨fun a b h => ?_, fun w => ?_⟩
  · obtain ⟨n, rfl⟩ := norMk_surjective a
    obtain ⟨m, rfl⟩ := norMk_surjective b
    rw [norSphereMap_norMk, norSphereMap_norMk] at h
    exact norMk_eq_iff.2 (congrArg Subtype.val h)
  · obtain ⟨x, hx, hxw⟩ := exists_hopf_eq (mem_sphere_zero_iff_norm.1 w.2)
    obtain ⟨n, hn⟩ := exists_nor_firstCoord (r := r) hx
    refine ⟨norMk n, (norSphereMap_norMk n).trans (Subtype.ext ?_)⟩
    change hopf (firstCoord n.1) = w
    rw [hn, hxw]

variable (K r) in
/-- **`N ⧸ S` is the unit sphere of `ℝ ⊕ K`**, by `n S ↦ hopf(n e₀)`. For `K = ℂ` it is the
`2`-sphere and for `K = ℍ` the `4`-sphere. -/
def boundaryHomeomorph : NorQuot K r ≃ₜ sphere (0 : ESpace K) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_norSphereMap)
    (norSphereMap K r).continuous

theorem coe_boundaryHomeomorph_norMk (n : Nor K r) :
    (boundaryHomeomorph K r (norMk n) : ESpace K) = hopf (firstCoord n.1) :=
  congrArg Subtype.val (norSphereMap_norMk n)

/-! ### Connectedness -/

theorem one_lt_rank : 1 < Module.rank ℝ K := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast UnitaryScalars.two_le (K := K)

variable (K) in
theorem finrank_eSpace : Module.finrank ℝ (ESpace K) = Module.finrank ℝ K + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × K)).finrank_eq, Module.finrank_prod, Module.finrank_self,
    add_comm]

variable (K) in
theorem one_lt_rank_eSpace : 1 < Module.rank ℝ (ESpace K) := by
  rw [← Module.finrank_eq_rank, finrank_eSpace]
  have := UnitaryScalars.two_le (K := K)
  exact_mod_cast (by omega : 1 < Module.finrank ℝ K + 1)

instance pathConnectedSpace_eSphere : PathConnectedSpace (sphere (0 : ESpace K) 1) :=
  isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (one_lt_rank_eSpace K) 0 zero_le_one)

/-- The unit sphere of `K²` is connected. -/
theorem isPreconnected_twoSphere : IsPreconnected (TwoSphere K) := by
  have hr : 1 < Module.rank ℝ (WithLp 2 (K × K)) := by
    rw [← Module.finrank_eq_rank, (WithLp.linearEquiv 2 ℝ (K × K)).finrank_eq,
      Module.finrank_prod]
    have := UnitaryScalars.two_le (K := K)
    exact_mod_cast (by omega : 1 < Module.finrank ℝ K + Module.finrank ℝ K)
  have h := ((isPathConnected_sphere hr 0 zero_le_one).isConnected.isPreconnected).image
    (WithLp.ofLp (p := 2) (V := K × K)) (WithLp.prod_continuous_ofLp 2 K K).continuousOn
  convert h using 1
  ext x
  have hx : ‖WithLp.toLp 2 x‖ = 1 ↔ x ∈ TwoSphere K := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  exact ⟨fun h => ⟨WithLp.toLp 2 x, mem_sphere_zero_iff_norm.2 (hx.2 h), rfl⟩, by
    rintro ⟨y, hy, rfl⟩
    exact hx.1 (mem_sphere_zero_iff_norm.1 hy)⟩

/-- **`(U_n/U_{n-1})^{U_{n-2}}` is connected**: it is the unit sphere of `K²` (Bredon,
*Introduction to Compact Transformation Groups*, p. 252). -/
theorem isPreconnected_fixedPointsNormalizer :
    IsPreconnected (fixedPointsNormalizer (stabTwo K r) (stabOne K r) :
      Set (Un K r ⧸ stabOne K r)) := by
  have hq : IsQuotientMap (QuotientGroup.mk : Un K r → Un K r ⧸ stabOne K r) :=
    QuotientGroup.isQuotientMap_mk _
  have hc : Continuous fun A : Un K r => A.1 *ᵥ baseVec K r 0 := by fun_prop
  let f : C(Un K r ⧸ stabOne K r, Vec K r) := ⟨Quotient.lift (fun A : Un K r =>
      A.1 *ᵥ baseVec K r 0) fun A B h => by
        have h1 : A⁻¹ * B ∈ stabOne K r := QuotientGroup.leftRel_apply.1 h
        have h2 : (A⁻¹ * B).1 *ᵥ baseVec K r 0 = baseVec K r 0 := h1
        change A.1 *ᵥ baseVec K r 0 = B.1 *ᵥ baseVec K r 0
        conv_lhs => rw [← h2]
        rw [← mul_mulVec, mul_inv_cancel_left],
    hc.quotient_lift _⟩
  have hf : ∀ A : Un K r, f (A : Un K r ⧸ stabOne K r) = A.1 *ᵥ baseVec K r 0 := fun _ => rfl
  have hinj : Injective f := by
    intro a b h
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective b
    rw [hf, hf] at h
    rw [QuotientGroup.eq]
    change (A⁻¹ * B).1 *ᵥ baseVec K r 0 = baseVec K r 0
    rw [mul_mulVec, ← h, ← mul_mulVec, inv_mul_cancel]
    exact one_mulVec _
  have h1 : IsPreconnected ((twoVec : K × K → Vec K r) '' TwoSphere K) :=
    isPreconnected_twoSphere.image _ continuous_twoVec.continuousOn
  convert h1.preimage_of_isClosedMap hinj f.continuous.isClosedMap ?_ using 1
  · ext a
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    refine (mem_fixedPointsNormalizer_mk_iff A).trans ?_
    rw [mem_preimage, hf]
    have h2 : (∀ k ∈ stabTwo K r, A⁻¹ * k * A ∈ stabOne K r) ↔
        stabTwo K r ≤ vecStab (A.1 *ᵥ baseVec K r 0) :=
      forall₂_congr fun k _ => mem_vecStab_mulVec.symm
    rw [h2]
    constructor
    · intro h
      refine ⟨_, ?_, (eq_twoVec h).symm⟩
      have h3 := normSq_mulVec A (baseVec K r 0)
      rw [eq_twoVec h, normSq_twoVec, baseVec, normSq_single, norm_one, one_pow] at h3
      exact h3
    · rintro ⟨x, -, hx⟩
      rw [← hx]
      exact stabTwo_le_twoVec x
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := exists_nor_firstCoord (r := r) hx
    exact ⟨(n.1 : Un K r ⧸ stabOne K r), by rw [hf, mulVec_baseVec_zero, hn]⟩

theorem diagU_mem_nor (k : Fin 2) (q : sphere (0 : K) 1) : diagU (Sum.inl k) q ∈ Nor K r := by
  have hq : (q : K) ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.1 q.2
    simp [h] at this
  have h : ∀ j : Fin 2, vecStab ((diagU (Sum.inl k) q).1 *ᵥ baseVec K r j) =
      vecStab (baseVec K r j) := fun j => by
    by_cases hj : j = k
    · subst hj
      rw [← vecStab_mul_right (baseVec K r j) hq]
      congr 1
      funext i
      rw [diagU_mulVec]
      by_cases hi : i = Sum.inl j
      · subst hi
        simp [baseVec]
      · simp [baseVec, hi]
    · rw [mem_vecStab.1 (diagU_mem (fun h => hj (Sum.inl_injective h)) q)]
  rw [mem_nor_iff, h, h]
  rfl

/-- The elements of `S` are the classes of the diagonal matrices with entries in `K²`. -/
theorem exists_diagU_eq {n : Nor K r}
    (hn : n.1 ∈ Subgroup.normalizer (stabOne K r : Set (Un K r))) :
    ∃ c d : sphere (0 : K) 1, (diagU (Sum.inl 0) c * diagU (Sum.inl 1) d)⁻¹ * n.1 ∈
      stabTwo K r := by
  have h0 := baseVec_mul_eq (mem_normalizer_stabOne_iff.1 hn).ge
  set c := (n.1.1 *ᵥ baseVec K r 0) (Sum.inl 0)
  have hcn : ‖c‖ = 1 := by
    have h1 := normSq_mulVec n.1 (baseVec K r 0)
    have h2 : (fun i => baseVec K r 0 i * c) = Pi.single (Sum.inl 0) c := by
      funext i
      by_cases hi : i = Sum.inl 0
      · subst hi
        simp [baseVec]
      · simp [baseVec, hi]
    rw [h0, h2, baseVec, normSq_single, normSq_single, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (h1.trans (one_pow 2))
  have hle1 : stabTwo K r ≤ vecStab (n.1.1 *ᵥ baseVec K r 1) := fun B hB =>
    mem_vecStab_mulVec.2 ((Subgroup.mem_normalizer_iff''.1 n.2 B).1 hB).2
  have h1 := eq_twoVec hle1
  set d := (n.1.1 *ᵥ baseVec K r 1) (Sum.inl 1) with hd
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  have horth : (n.1.1 *ᵥ baseVec K r 1) (Sum.inl 0) = 0 := by
    have h2 := star_mulVec_dotProduct n.1 (baseVec K r 0) (baseVec K r 1)
    have h3 : star (baseVec K r 0) ⬝ᵥ baseVec K r 1 = 0 := by simp [baseVec]
    have h4 : (fun i => baseVec K r 0 i * c) = twoVec (c, 0) := by
      rw [baseVec_zero]
      funext i
      rcases i with i | i
      · fin_cases i <;> simp [twoVec]
      · simp [twoVec]
    rw [h3, h0, h4, dotProduct_twoVec, star_zero, zero_mul, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (star_ne_zero.2 hc0)
  rw [horth] at h1
  have hdn : ‖d‖ = 1 := by
    have h2 := normSq_mulVec n.1 (baseVec K r 1)
    rw [h1, normSq_twoVec, baseVec, normSq_single, norm_zero, norm_one] at h2
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg d) two_ne_zero).1 ?_
    simpa using h2
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hcn⟩, ⟨d, mem_sphere_zero_iff_norm.2 hdn⟩, ?_⟩
  set D := diagU (Sum.inl 0) (⟨c, mem_sphere_zero_iff_norm.2 hcn⟩ : sphere (0 : K) 1) *
    diagU (r := r) (Sum.inl 1) ⟨d, mem_sphere_zero_iff_norm.2 hdn⟩ with hD
  have hinv : ∀ k, n.1.1 *ᵥ baseVec K r k = D.1 *ᵥ baseVec K r k →
      D⁻¹ * n.1 ∈ vecStab (baseVec K r k) := fun k h => by
    rw [mem_vecStab, mul_mulVec, h, ← mul_mulVec, inv_mul_cancel]
    exact one_mulVec _
  refine ⟨hinv 0 ?_, hinv 1 ?_⟩
  · rw [h0, hD, mul_mulVec]
    funext i
    rw [diagU_mulVec, diagU_mulVec, baseVec_zero]
    rcases i with i | i
    · fin_cases i <;> simp [twoVec]
    · simp [twoVec]
  · rw [h1, hD, mul_mulVec]
    funext i
    rw [diagU_mulVec, diagU_mulVec, baseVec_one]
    rcases i with i | i
    · fin_cases i <;> simp [twoVec]
    · simp [twoVec]

theorem continuous_diagU (k : Fin 2 ⊕ Fin r) :
    Continuous (diagU k : sphere (0 : K) 1 → Un K r) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
  by_cases h : i = k
  · simpa only [h, ite_true] using continuous_subtype_val
  · simpa only [h, ite_false] using continuous_const

/-- The subgroup `S = (N(H) ∩ N(L))/H` is connected. -/
theorem preconnectedSpace_normalizerInfQuotient :
    PreconnectedSpace (normalizerInfQuotient (stabTwo_le_one (K := K) (r := r))) := by
  have : PreconnectedSpace (sphere (0 : K) 1) := isPreconnected_iff_preconnectedSpace.1
    (isPathConnected_sphere one_lt_rank 0 zero_le_one).isConnected.isPreconnected
  let D : sphere (0 : K) 1 × sphere (0 : K) 1 → Nor K r := fun p =>
    ⟨diagU (Sum.inl 0) p.1 * diagU (Sum.inl 1) p.2,
      Subgroup.mul_mem _ (diagU_mem_nor 0 _) (diagU_mem_nor 1 _)⟩
  have hD : Continuous D := (((continuous_diagU _).comp continuous_fst).mul
    ((continuous_diagU _).comp continuous_snd)).subtype_mk _
  have hDL : ∀ p, (D p).1 ∈ Subgroup.normalizer (stabOne K r : Set (Un K r)) := fun p => by
    have h1 : hopf (firstCoord (1 : Nor K r).1) = hopf (firstCoord (D p).1) := by
      have h2 : firstCoord (D p).1 = (1 * (p.1 : K), 0 * (p.1 : K)) := by
        have h3 : ∀ i, (D p).1.1 i (Sum.inl 0) = (if i = Sum.inl 0 then (p.1 : K) else 1) *
            baseVec K r 0 i := fun i => by
          rw [← mulVec_baseVec]
          change ((diagU (Sum.inl 0) p.1 * diagU (Sum.inl 1) p.2).1 *ᵥ _) i = _
          rw [mul_mulVec, mem_vecStab.1 (diagU_mem (by simp) p.2), diagU_mulVec]
        exact Prod.ext ((h3 _).trans (by simp [baseVec])) ((h3 _).trans (by simp [baseVec]))
      have h4 : firstCoord (1 : Nor K r).1 = (1, 0) := by simp [firstCoord]
      rw [h2, h4]
      exact (hopf_mul_right (1, 0) (mem_sphere_zero_iff_norm.1 p.1.2)).symm
    simpa using (inv_mul_mem_normalizer_iff 1 (D p)).2 h1
  let f : sphere (0 : K) 1 × sphere (0 : K) 1 →
      normalizerInfQuotient (stabTwo_le_one (K := K) (r := r)) := fun p =>
    ⟨(D p : NormalizerQuotient (stabTwo K r)), (mem_normalizerInfQuotient _).2 ⟨D p, hDL p, rfl⟩⟩
  have hf : Continuous f := (continuous_quotient_mk'.comp hD).subtype_mk _
  suffices hs : Surjective f from ⟨by rw [← hs.range_eq]; exact isPreconnected_range hf⟩
  rintro ⟨x, hx⟩
  obtain ⟨n, hn, rfl⟩ := (mem_normalizerInfQuotient _).1 hx
  obtain ⟨c, d, h⟩ := exists_diagU_eq hn
  exact ⟨(c, d), Subtype.ext (QuotientGroup.eq.2 h)⟩

/-- **The group `N = N(H)/H ≅ U₂(K)` is path connected.** -/
instance pathConnectedSpace_normalizerQuotient :
    PathConnectedSpace (NormalizerQuotient (stabTwo K r)) := by
  have := preconnectedSpace_normalizerInfQuotient (K := K) (r := r)
  have : PreconnectedSpace (NorQuot K r) :=
    ⟨by rw [← (boundaryHomeomorph K r).symm.range_eq_univ]
        exact isPreconnected_range (boundaryHomeomorph K r).symm.continuous⟩
  have h1 := Subgroup.connectedSpace_of_quotient
    (normalizerInfQuotient (stabTwo_le_one (K := K) (r := r)))
  have h2 : LocallyPathConnectedSpace (Nor K r) := by
    have hL := isFiniteDimRealLieGroup_subgroup_of_isClosed
      (isFiniteDimRealLieGroup_unitary K (Fin 2 ⊕ Fin r)) _
      (Subgroup.isClosed_normalizer (isClosed_stabTwo (K := K) (r := r)))
    exact locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hL
  have h3 : LocallyPathConnectedSpace (NormalizerQuotient (stabTwo K r)) :=
    (QuotientGroup.isQuotientMap_mk _).locallyPathConnectedSpace
  exact pathConnectedSpace_iff_connectedSpace.2 h1

end UnitaryKnot

end TopComb
