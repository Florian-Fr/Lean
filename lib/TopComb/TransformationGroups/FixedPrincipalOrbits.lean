module

public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.PrincipalOrbitOrientation
public import TopComb.TransformationGroups.ToralFixedSets
public import TopComb.TransformationGroups.ToralFinitistic
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.Cech.FixedSetCorollaries
public import TopComb.Cech.TorusDensity

/-!
# Principal orbits of the normalizer of a maximal torus

The last step of the proof of Theorem IV.5.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 192: for a locally smooth action of a compact
Lie group `G` on `X` with `X/G` connected, principal isotropy group `H` and a maximal torus `T`
of `H`, the homeomorphism `X₀^T/N(T) ≅ X/G` (`TopComb.fixedOrbitHomeomorph`) takes the principal
orbits of `N(T)` on `X₀^T` onto the principal orbits of `G`.

* `dense_pow_prime_eq_one`: the elements of prime order are dense in a torus `Tᵏ`;
* `forall_smul_eq_of_isTorus`: if a torus `T ⊆ K` fixes exactly one point `v` of a principal
  orbit `K(v)` of an orthogonal representation of the compact Lie group `K`, then `K(v) = {v}`.
  The orbit `K/K_v` is orientable (Theorem IV.3.11, `TopComb.isOrientable_orbit_orthogonal`),
  and an element of prime order of `T` with the fixed points of `T` contradicts Corollary IV.2.3
  (`TopComb.Cech.fixedPoints_ne_singleton`);
* `isPrincipalOrbit_of_isPrincipalOrbit_normalizer`, `isPrincipalOrbit_normalizer_iff`: a point
  of `X₀^T` lies on a principal orbit of `N(T)` exactly when it lies on a principal orbit of `G`;
* `image_fixedOrbitHomeomorph_principal`: the homeomorphism of Theorem IV.5.2 takes the set of
  principal `N(T)`-orbits onto the set of principal `G`-orbits.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace TauCeti.Lie

namespace TopComb

/-! ### Elements of prime order in a torus -/

section Density

/-- **Elements of prime order are dense in a torus** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.5.2, p. 192): the elements `g` of `Tᵏ` with `g ^ p = 1`
for some prime `p` are dense. They are the images of the points `j / p` of `ℝᵏ`, `j ∈ ℤᵏ`. -/
theorem dense_pow_prime_eq_one (k : ℕ) :
    Dense {g : Fin k → Circle | ∃ p : ℕ, p.Prime ∧ g ^ p = 1} := by
  let E : (Fin k → ℝ) → Fin k → Circle := fun θ i => Circle.exp (2 * Real.pi * θ i)
  have hE : Continuous E := continuous_pi fun i => Circle.exp.continuous.comp
    (continuous_const.mul (continuous_apply i))
  have hEs : Function.Surjective E := fun g => by
    choose θ hθ using fun i => Circle.exp_surjective (g i)
    exact ⟨fun i => θ i / (2 * Real.pi), funext fun i => by
      simp only [E]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact hθ i⟩
  have hD : Dense
      {θ : Fin k → ℝ | ∃ p : ℕ, p.Prime ∧ ∃ j : Fin k → ℤ, θ = fun i => (j i : ℝ) / p} := by
    refine Metric.dense_iff.2 fun θ r hr => ?_
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (⌈1 / r⌉₊ + 1)
    have hpr : 1 / r < p := by
      have := Nat.le_ceil (1 / r)
      have : (⌈1 / r⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp1
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hrp : 1 / (p : ℝ) < r := by
      rw [div_lt_iff₀ hp0]
      rw [div_lt_iff₀ hr] at hpr
      linarith
    refine ⟨fun i => (⌊θ i * p⌋ : ℤ) / p, ?_, p, hp, fun i => ⌊θ i * p⌋, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    have h1 : ((⌊θ i * p⌋ : ℤ) : ℝ) ≤ θ i * p := Int.floor_le _
    have h2 : θ i * p < ((⌊θ i * p⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((⌊θ i * p⌋ : ℤ) : ℝ) / p ≤ θ i := by rwa [div_le_iff₀ hp0]
    have h4 : θ i - 1 / p < ((⌊θ i * p⌋ : ℤ) : ℝ) / p := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp0]
      exact h2
    constructor <;> linarith
  refine (hEs.denseRange.dense_image hE hD).mono ?_
  rintro _ ⟨_, ⟨p, hp, j, rfl⟩, rfl⟩
  refine ⟨p, hp, funext fun i => ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [E, Pi.pow_apply, Pi.one_apply]
  rw [← Circle.exp_natCast_mul,
    show (p : ℝ) * (2 * Real.pi * (j i / p)) = 2 * Real.pi * j i by field_simp]
  exact Circle.exp_two_pi_mul_int (j i)

end Density

/-! ### An orbit with a single fixed point of a torus -/

section Orbit

/-- **A principal orbit of a representation with one fixed point of a torus is a point**
(Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem IV.5.2, p. 192). Let
the compact Lie group `K` act on `ℝᵐ` through a continuous orthogonal representation, let `K(v)`
be a principal orbit, and let `T` be a torus of `K` fixing `v` such that `v` is the only point of
`K(v)` fixed by `T`. Then `K(v) = {v}`. Otherwise `K(v) ≅ K/K_v` is a compact manifold of positive
dimension, orientable by Theorem IV.3.11; an element `t` of prime order of `T` lying in no proper
isotropy group of `T` on `K(v)` has the single fixed point `v`, contradicting Corollary IV.2.3.
In dimension zero the connected group `T` fixes every point of the finite set `K(v)`. -/
theorem forall_smul_eq_of_isTorus_of_type {K : Type} [Group K] [TopologicalSpace K]
    [CompactSpace K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : letI := orthogonalMulAction ρ; IsPrincipalOrbit K v)
    {T : Subgroup K} (hT : IsTorus T)
    (hTv : letI := orthogonalMulAction ρ; T ≤ stabilizer K v)
    (hfix : letI := orthogonalMulAction ρ
      ∀ k : K, (∀ t ∈ T, t • k • v = k • v) → k • v = v) :
    letI := orthogonalMulAction ρ
    ∀ k : K, k • v = v := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have := hK.isTopologicalGroup
  have := hK.t2Space
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := not_forall.1 hne
  set L := stabilizer K v
  have hLc : IsClosed (L : Set K) := isClosed_stabilizer_of_continuousSMul v
  have : IsClosed (L : Set K) := hLc
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hK hLc
  obtain ⟨-, hY2⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := K ⧸ L) fun q => ⟨b, hb q⟩
  have hmk : ∀ k : K, (QuotientGroup.mk k : K ⧸ L) = QuotientGroup.mk 1 ↔ k • v = v := by
    intro k
    rw [QuotientGroup.eq, mul_one, inv_mem_iff]
    exact mem_stabilizer_iff
  have hne1 : (QuotientGroup.mk k₀ : K ⧸ L) ≠ QuotientGroup.mk 1 := fun h => hk₀ ((hmk k₀).1 h)
  -- the fixed points of `T` on `K/K_v`
  have hfixY : ∀ q : K ⧸ L, (∀ t : T, t • q = q) → q = QuotientGroup.mk 1 := by
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H k =>
      refine (hmk k).2 (hfix k fun t ht => ?_)
      have h := hq ⟨t, ht⟩
      change (QuotientGroup.mk (t * k) : K ⧸ L) = QuotientGroup.mk k at h
      have h' : ((t * k)⁻¹ * k) • v = v := QuotientGroup.eq.1 h
      calc t • k • v = (t * k) • v := (mul_smul _ _ _).symm
        _ = (t * k) • (((t * k)⁻¹ * k) • v) := by rw [h']
        _ = k • v := by rw [smul_smul, mul_inv_cancel_left]
  have h1fix : ∀ t : T, t • (QuotientGroup.mk 1 : K ⧸ L) = QuotientGroup.mk 1 := fun t => by
    change (QuotientGroup.mk ((t : K) * 1) : K ⧸ L) = QuotientGroup.mk 1
    rw [mul_one]
    exact (hmk t).2 (hTv t.2)
  -- the torus `T`
  have hTc : IsClosed (T : Set K) := hT.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hK T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  have hY := isLocallySmooth_quotient (G := K) hLc
  have hYT := hY.subgroup hK T hTc
  by_cases hb0 : b = 0
  · -- `K/K_v` is discrete, and the connected group `T` fixes each of its points
    subst hb0
    have : DiscreteTopology (K ⧸ L) := by
      refine discreteTopology_iff_isOpen_singleton.2 fun q => ?_
      obtain ⟨φ, hφ, hq⟩ := hb q
      have : range φ = {q} := by
        obtain ⟨u, rfl⟩ := hq
        refine Set.ext fun z => ⟨?_, fun hz => hz ▸ ⟨u, rfl⟩⟩
        rintro ⟨u', rfl⟩
        rw [Subsingleton.elim u' u]
        rfl
      exact this ▸ hφ.isOpen_range
    refine hne1 (hfixY _ fun t => ?_)
    have hc : Continuous fun s : T => ((s : K) • (QuotientGroup.mk k₀ : K ⧸ L)) :=
      continuous_smul.comp (continuous_subtype_val.prodMk continuous_const)
    have := (hc.isConst_of_preconnectedSpace) t 1
    simp only [OneMemClass.coe_one, one_smul] at this
    exact this
  -- an element of prime order of `T` with the fixed points of `T`
  have hfinT : (range fun q : K ⧸ L => stabilizer T q).Finite := by
    have h := hYT.finite_image_orbitTypeOf hTL isCompact_univ
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
    refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
    refine h.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
  have hdense : Dense (e ⁻¹' {g : Fin n → Circle | ∃ p : ℕ, p.Prime ∧ g ^ p = 1}) :=
    (dense_pow_prime_eq_one n).preimage e.toHomeomorph.isOpenMap
  obtain ⟨g, ⟨p, hp, hgp⟩, hTg⟩ := Cech.exists_fixedPoints_eq_zpowers hfinT hdense
  have : Fact p.Prime := ⟨hp⟩
  have hgp' : g ^ p = 1 := e.injective (by rw [map_pow, hgp, map_one])
  have hFix : fixedPoints (Subgroup.zpowers g) (K ⧸ L) = {QuotientGroup.mk 1} := by
    rw [← hTg]
    exact Set.ext fun q => ⟨hfixY q, fun hq => hq ▸ h1fix⟩
  by_cases hg1 : g = 1
  · subst hg1
    have hmem : (QuotientGroup.mk k₀ : K ⧸ L) ∈ fixedPoints (Subgroup.zpowers (1 : T)) (K ⧸ L) :=
      fun z => by
        obtain ⟨z, hz⟩ := z
        rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hz
        subst hz
        exact one_smul _ _
    rw [hFix] at hmem
    exact hne1 hmem
  have hord : orderOf g = p := orderOf_eq_prime hgp' hg1
  have hcard : Nat.card (Subgroup.zpowers g) = p := (Nat.card_zpowers g).trans hord
  have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have hZc : IsClosed ((Subgroup.zpowers g : Subgroup T) : Set T) := (Set.toFinite _).isClosed
  have hlin := (hYT.subgroup hTL (Subgroup.zpowers g) hZc).hasLinearFixedCells
  have hM : Cech.IsLocallyEuclidean b (K ⧸ L) := Cech.isLocallyEuclidean_iff.2 hb
  have ho : Cech.IsOrientable (ZMod p) b (K ⧸ L) := by
    have hbO := hM.homeomorph (quotientStabilizerHomeomorphOrbit v)
    have hoO := isOrientable_orbit_orthogonal hK ρ hρ ℤ hv hbO
    exact (hoO.of_homeomorph (quotientStabilizerHomeomorphOrbit v)).zmod p hM
  exact Cech.fixedPoints_ne_singleton hcard (g := ⟨g, Subgroup.mem_zpowers g⟩)
    (fun z => by
      obtain ⟨_, j, rfl⟩ := z
      exact ⟨j, Subtype.ext (by simp)⟩)
    hlin (Nat.pos_of_ne_zero hb0) hM ho _ hFix

/-- **A principal orbit of a representation with one fixed point of a torus is a point** (Bredon,
*Introduction to Compact Transformation Groups*, proof of Theorem IV.5.2, p. 192), for a compact
Lie group `K` in any universe: the statement for the image `ρ(K) ⊆ O(m)`
(`forall_smul_eq_of_isTorus_of_type`), which has the same orbits, principal orbits and torus
fixed points. -/
theorem forall_smul_eq_of_isTorus {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : letI := orthogonalMulAction ρ; IsPrincipalOrbit K v)
    {T : Subgroup K} (hT : IsTorus T)
    (hTv : letI := orthogonalMulAction ρ; T ≤ stabilizer K v)
    (hfix : letI := orthogonalMulAction ρ
      ∀ k : K, (∀ t ∈ T, t • k • v = k • v) → k • v = v) :
    letI := orthogonalMulAction ρ
    ∀ k : K, k • v = v := by
  let _ := orthogonalMulAction ρ
  let ρ' : ρ.range →* Matrix.orthogonalGroup (Fin m) ℝ := ρ.range.subtype
  let _ : MulAction ρ.range (EuclideanSpace ℝ (Fin m)) := orthogonalMulAction ρ'
  let f : K →* ρ.range := ρ.rangeRestrict
  have hf : Continuous f := hρ.subtype_mk _
  have hfs : Function.Surjective f := ρ.rangeRestrict_surjective
  have hcpt : IsCompact (ρ.range : Set (Matrix.orthogonalGroup (Fin m) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact isCompact_range hρ
  have : CompactSpace ρ.range := isCompact_iff_compactSpace.mp hcpt
  have hK' := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_orthogonalGroup m) ρ.range hcpt.isClosed
  have hv' : IsPrincipalOrbit ρ.range v := by
    refine ⟨⟨v, rfl⟩, fun y => ?_⟩
    obtain ⟨g, hg⟩ := hv.2 y
    refine ⟨f g, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := hfs a
    have hk : k ∈ stabilizer K v := ha
    have h := hg ⟨k, hk, rfl⟩
    have he : (MulAut.conj (f g)).toMonoidHom (f k) = f (g * k * g⁻¹) := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
    rw [he]
    exact h
  have hfix' : ∀ k' : ρ.range, (∀ t' ∈ T.map f,
      orthogonalOp ρ' t' (orthogonalOp ρ' k' v) = orthogonalOp ρ' k' v) →
      orthogonalOp ρ' k' v = v := by
    intro k' h
    obtain ⟨k, rfl⟩ := hfs k'
    exact hfix k fun t ht => h (f t) ⟨t, ht, rfl⟩
  intro k
  exact forall_smul_eq_of_isTorus_of_type hK' ρ' continuous_subtype_val hv' (hT.map f hf)
    (by rintro _ ⟨t, ht, rfl⟩; exact hTv ht) hfix' (f k)

end Orbit

/-! ### Principal orbits of `N(T)` on `X₀^T` -/

section Principal

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T2Space X]

/-- **Principal `N(T)`-orbits lie on principal `G`-orbits** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem IV.5.2, p. 192). Let a compact Lie group `G` act locally
smoothly on `X` with `X/G` connected and principal isotropy group `H`, and let `T` be a maximal
torus of `H`. A point of `X₀^T` on a principal orbit of `N(T)` lies on a principal orbit of `G`.
Moving `x` along `G(x) ∩ X₀^T = N(T)(x)`, we may assume that `H = G_y` for a point `y` of a
linear slice at `x`; then `K = G_x` contains `H`, and `N(T) ∩ K = N(T) ∩ H` since `N(T)(x)` is
principal. The orbit `K/H` of the slice representation then has the single fixed point `eH` under
`T`, so it is a point (`forall_smul_eq_of_isTorus`) and `G_x = H`. -/
theorem isPrincipalOrbit_of_isPrincipalOrbit_normalizer
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T)
    {x : principalFixedComponents G H T X}
    (hx : IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x) :
    IsPrincipalOrbit G (x : X) := by
  have := hG.isTopologicalGroup
  set N := Subgroup.normalizer (T : Set G)
  -- a linear slice at `x` and a point `y₀` of it with `G_{y₀}` conjugate to `H`
  set K₀ := stabilizer G (x : X)
  obtain ⟨S, hSlin⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, h0⟩ := hSlin.exists_zero
  let _ := orthogonalMulAction ρ
  have hK₀ := isFiniteDimRealLieGroup_stabilizer hG (x : X)
  have : CompactSpace K₀ := compactSpace_stabilizer _
  obtain ⟨H₁, hH₁, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK₀ hρ
  obtain ⟨w, hw⟩ := hH₁.1
  have hP := isPrincipalIsotropy_map_subtype_of_isLinearSlice ρ e hG hX hSlin.1 hρ he H₁
    hH₁
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (hH.mk_eq hP)
  have hconj : ∀ a ∈ H, ∃ k : K₀, k ∈ H₁ ∧ (k : G) = g * a * g⁻¹ := by
    intro a ha
    have : g * a * g⁻¹ ∈ H₁.map K₀.subtype := hg ▸ ⟨a, ha, rfl⟩
    obtain ⟨k, hk, hke⟩ := this
    exact ⟨k, hk, hke⟩
  have hconj' : ∀ k : K₀, k ∈ H₁ → ∃ a ∈ H, g * a * g⁻¹ = k := by
    intro k hk
    have : (k : G) ∈ H.map (MulAut.conj g).toMonoidHom := hg.symm ▸ ⟨k, hk, rfl⟩
    obtain ⟨a, ha, hae⟩ := this
    exact ⟨a, ha, hae⟩
  -- the line through `x` and `y₀` in the slice, translated by `g⁻¹`, lies in `X^T`
  let L : ℝ → X := fun s => g⁻¹ • (e.symm (s • w) : X)
  have hLc : Continuous L := (continuous_const_smul _).comp
    (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.smul continuous_const)))
  have hLT : range L ⊆ (fixedSubMulAction T X : Set X) := by
    rintro _ ⟨s, rfl⟩ t ht
    obtain ⟨k, hk, hke⟩ := hconj t (hT.le ht)
    have hkw : orthogonalOp ρ k w = w := by
      have : k ∈ stabilizer K₀ w := hw ▸ hk
      exact this
    have h1 : (k : G) • (e.symm (s • w) : X) = e.symm (s • w) := by
      rw [← he, map_smul, hkw]
    change t • g⁻¹ • (e.symm (s • w) : X) = g⁻¹ • (e.symm (s • w) : X)
    rw [hke] at h1
    calc t • g⁻¹ • (e.symm (s • w) : X) = g⁻¹ • (g * t * g⁻¹) • (e.symm (s • w) : X) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = g⁻¹ • (e.symm (s • w) : X) := by rw [h1]
  have hL0 : L 0 = g⁻¹ • (x : X) := by
    simp only [L, zero_smul]
    rw [← h0, e.symm_apply_apply]
  have hy₀ : stabilizer G (e.symm w : X) = H₁.map K₀.subtype := by
    rw [stabilizer_eq_map_of_linearSlice hSlin.1 ρ e he, e.apply_symm_apply, hw]
  have hL1 : stabilizer G (L 1) = H := by
    simp only [L, one_smul]
    rw [stabilizer_smul_eq_stabilizer_map_conj, hy₀, ← hg, map_conj_map_conj, inv_mul_cancel,
      map_conj_one]
  have hx'T : g⁻¹ • (x : X) ∈ fixedSubMulAction T X := hLT ⟨0, hL0⟩
  have hx' : g⁻¹ • (x : X) ∈ principalFixedComponents G H T X := by
    refine ⟨hx'T, L 1, (isPreconnected_range hLc).subset_connectedComponentIn ⟨0, hL0⟩ hLT
      ⟨1, rfl⟩, ?_⟩
    change OrbitType.mk _ = _
    rw [hL1]
  set x' : principalFixedComponents G H T X := ⟨g⁻¹ • (x : X), hx'⟩
  have hHx' : ∀ a ∈ H, a • (x' : X) = x' := by
    intro a ha
    obtain ⟨k, -, hke⟩ := hconj a ha
    have hk : (g * a * g⁻¹) • (x : X) = x := hke ▸ k.2
    change a • g⁻¹ • (x : X) = g⁻¹ • (x : X)
    calc a • g⁻¹ • (x : X) = g⁻¹ • (g * a * g⁻¹) • (x : X) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = g⁻¹ • (x : X) := by rw [hk]
  -- `x'` lies on the orbit `N(T)(x)`, so `N(T)_{x'} = N(T) ∩ H`
  obtain ⟨n, hn⟩ : ∃ n : N, n • x = x' := by
    have h := fixedOrbitMap_injective hG hX hH hT (a₁ := Quotient.mk _ x')
      (a₂ := Quotient.mk _ x) (by
        rw [fixedOrbitMap_mk, fixedOrbitMap_mk]
        exact Quotient.sound ⟨g⁻¹, rfl⟩)
    exact Quotient.exact h
  have hx'N : IsPrincipalOrbit N x' := by
    rw [← hn]
    unfold IsPrincipalOrbit
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact hx.map_conj n
  have hNc := Subgroup.isClosed_normalizer (hT.isClosed hG)
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc.isCompact
  have hprinN := isPrincipalIsotropy_principalFixedComponents hG hX hH hT
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hx'N.mk_eq hprinN)
  have hHNc : IsClosed ((H.subgroupOf N : Subgroup N) : Set N) :=
    hH.isClosed.preimage continuous_subtype_val
  have hstab : stabilizer N x' = H.subgroupOf N := eq_of_le_of_map_conj_eq hHNc
    (fun b hb => Subtype.ext (hHx' b hb)) ha
  have hNx' : ∀ b ∈ N, b • (x' : X) = x' → b ∈ H := by
    intro b hb hbx
    have : (⟨b, hb⟩ : N) ∈ stabilizer N x' := Subtype.ext hbx
    rw [hstab] at this
    exact this
  -- the slice representation at `x`
  have hTg : T.map (MulAut.conj g).toMonoidHom ≤ K₀ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, -, hke⟩ := hconj t (hT.le ht)
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hke]
    exact k.2
  have hT₀ : IsTorus ((T.map (MulAut.conj g).toMonoidHom).subgroupOf K₀) :=
    (hT.isTorus.map _ (continuous_conj_toMonoidHom g)).subgroupOf hTg
  have hv : IsPrincipalOrbit K₀ w := by
    unfold IsPrincipalOrbit
    rw [hw]
    exact hH₁
  have hTv : (T.map (MulAut.conj g).toMonoidHom).subgroupOf K₀ ≤ stabilizer K₀ w := by
    rintro k ⟨t, ht, hte⟩
    obtain ⟨k', hk', hke⟩ := hconj t (hT.le ht)
    have : k' = k := Subtype.ext (hke.trans hte)
    rw [hw, ← this]
    exact hk'
  have hall := forall_smul_eq_of_isTorus ρ hρ hv hT₀ hTv (fun k hk => by
    set c := g⁻¹ * (k : G) * g
    have hle : T.map (MulAut.conj c⁻¹).toMonoidHom ≤ H := by
      rintro _ ⟨t, ht, rfl⟩
      have ht₀ : g * t * g⁻¹ ∈ K₀ := hTg ⟨t, ht, rfl⟩
      have h1 := hk ⟨g * t * g⁻¹, ht₀⟩ ⟨t, ht, rfl⟩
      have h2 : (k⁻¹ * ⟨g * t * g⁻¹, ht₀⟩ * k) ∈ stabilizer K₀ w := by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]
      rw [hw] at h2
      obtain ⟨b, hb, hbe⟩ := hconj' _ h2
      have hb' : b = c⁻¹ * t * c⁻¹⁻¹ := by
        have hbe' : g * b * g⁻¹ = (k : G)⁻¹ * (g * t * g⁻¹) * k := by
          rw [hbe]
          rfl
        calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
          _ = c⁻¹ * t * c⁻¹⁻¹ := by rw [hbe']; simp only [c]; group
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hb']
      exact hb
    obtain ⟨b, hb, hbN⟩ := hT.exists_mem_mul_mem_normalizer hG hH.isClosed hle
    have hcx : c • (x' : X) = x' := by
      change (g⁻¹ * (k : G) * g) • g⁻¹ • (x : X) = g⁻¹ • (x : X)
      rw [smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← smul_smul,
        show (k : G) • (x : X) = x from k.2]
    have hcb : c * b ∈ H := hNx' _ hbN (by rw [mul_smul, hHx' b hb, hcx])
    have hc : c ∈ H := (Subgroup.mul_mem_cancel_right H hb).1 hcb
    obtain ⟨k', hk', hke⟩ := hconj c hc
    have : k' = k := Subtype.ext (by rw [hke]; simp only [c]; group)
    rw [← this]
    have : k' ∈ stabilizer K₀ w := hw ▸ hk'
    exact this)
  -- so `G_x = H₁ = g H g⁻¹`
  have hK₀eq : stabilizer G (x : X) = H.map (MulAut.conj g).toMonoidHom := by
    rw [hg]
    have : H₁ = ⊤ := by
      rw [← hw]
      exact eq_top_iff.2 fun k _ => hall k
    rw [this, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  unfold IsPrincipalOrbit
  rw [hK₀eq]
  exact hH.map_conj g

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X]
  [T2Space X] in
/-- **Principal orbits along an orbit**: `G(g x)` is principal exactly when `G(x)` is. -/
theorem isPrincipalOrbit_smul_iff (g : G) {y : X} :
    IsPrincipalOrbit G (g • y) ↔ IsPrincipalOrbit G y := by
  unfold IsPrincipalOrbit
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  refine ⟨fun h => ?_, fun h => h.map_conj g⟩
  have := h.map_conj g⁻¹
  rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at this

/-- **Principal orbits of `N(T)` and of `G`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.5.2, p. 191). In the situation of Theorem IV.5.2, a point of `X₀^T` lies on a
principal orbit of `N(T)` on `X₀^T` exactly when it lies on a principal orbit of `G`. -/
theorem isPrincipalOrbit_normalizer_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T)
    (x : principalFixedComponents G H T X) :
    IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x ↔ IsPrincipalOrbit G (x : X) :=
  ⟨isPrincipalOrbit_of_isPrincipalOrbit_normalizer hG hX hH hT,
    isPrincipalOrbit_of_isPrincipalOrbit hG hX hH hT⟩

/-- **The homeomorphism `X₀^T/N(T) ≅ X/G` matches the principal orbits** (Bredon, *Introduction
to Compact Transformation Groups*, Theorem IV.5.2, p. 191): it takes the set of principal orbits
of `N(T)` on `X₀^T` onto the set of principal orbits of `G` on `X`. -/
theorem image_fixedOrbitHomeomorph_principal (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [PreconnectedSpace (orbitRel.Quotient G X)] {H T : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (hT : IsMaximalTorusOf H T) :
    fixedOrbitHomeomorph hG hX hH hT ''
        {q | ∃ x : principalFixedComponents G H T X, Quotient.mk _ x = q ∧
          IsPrincipalOrbit (Subgroup.normalizer (T : Set G)) x} =
      {q | ∃ y : X, Quotient.mk _ y = q ∧ IsPrincipalOrbit G y} := by
  ext q
  constructor
  · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩
    exact ⟨x, (fixedOrbitHomeomorph_mk hG hX hH hT x).symm,
      (isPrincipalOrbit_normalizer_iff hG hX hH hT x).1 hx⟩
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨q', hq'⟩ := (fixedOrbitHomeomorph hG hX hH hT).surjective (Quotient.mk _ y)
    induction q' using Quotient.inductionOn with
    | h x =>
      rw [fixedOrbitHomeomorph_mk] at hq'
      obtain ⟨g, hg⟩ := Quotient.exact hq'
      have hx : IsPrincipalOrbit G (x : X) := by
        rw [← show g • y = (x : X) from hg]
        exact (isPrincipalOrbit_smul_iff g).2 hy
      exact ⟨Quotient.mk _ x, ⟨x, rfl, (isPrincipalOrbit_normalizer_iff hG hX hH hT x).2 hx⟩,
        hq'⟩

end Principal

end TopComb
