module

public import TopComb.TransformationGroups.CylinderBundle
public import TopComb.TransformationGroups.SliceTheorem
public import TopComb.TransformationGroups.MaximalRankOrbits

/-!
# The isotropy group of the cross sections of the bundle of mapping cylinders

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
the Tube Theorem V.4.2 (p. 243): the subgroup `H ⊆ K` with cross sections over the sets `I × U`
with isotropy groups `H` and `K` is determined up to conjugation by `N(K)`, and over a connected
base `B` one choice of `H` serves for every point of `B`.

* `TopComb.exists_isOpen_fixed_subset_orbit_normalizer`: the orbits of `N(H)` on `(G/K)^H` are
  open in `(G/K)^H` (from Corollary II.5.7).
* `TopComb.exists_mem_normalizer_map_conj_eq`: an equivariant homeomorphism `M_π ≅ M_{π'}` over
  `I` of the mapping cylinders of `π : G/H → G/K` and `π' : G/H' → G/K` gives `n ∈ N(K)` with
  `n H' n⁻¹ = H`.
* `TopComb.BundleChart.fiberHomeomorph`: the homeomorphism of the fibers of two charts at a point.
* `TopComb.HasCylinderSectionsAt.exists_mem_normalizer`: cross sections with isotropy groups
  `H, K` and `H', K` near the same point give `n ∈ N(K)` with `n H' n⁻¹ = H`.
* `TopComb.hasCylinderSections_of_preconnectedSpace`: if every point of a connected base has cross
  sections with isotropy groups `H_b` and `K` near it, then one `H` serves for all points.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval TauCeti TauCeti.MappingCylinder

open scoped TopComb.CompactOpenHomeomorph Manifold ContDiff

namespace TopComb

open MappingCylinder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-! ### Fixed cosets -/

/-- **The orbits of `N(H)` on `(G/K)^H` are open** in `(G/K)^H`, for closed subgroups `H`, `K` of
a compact Lie group `G` (Bredon, *Introduction to Compact Transformation Groups*, Corollary II.5.7
(p. 87): there are finitely many orbits, each compact). -/
theorem exists_isOpen_fixed_subset_orbit_normalizer
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (q : G ⧸ K)
    (hq : q ∈ fixedPointsNormalizer H K) :
    ∃ O : Set (G ⧸ K), IsOpen O ∧ q ∈ O ∧ ∀ q' ∈ O, q' ∈ fixedPointsNormalizer H K →
      ∃ n ∈ Subgroup.normalizer (H : Set G), n • q = q' := by
  set N := Subgroup.normalizer (H : Set G)
  set F := fixedPointsNormalizer H K
  have hfin : Finite (orbitRel.Quotient N F) := by
    obtain ⟨-, d, cs, hL⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hL
    exact finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) hH hK
  have : IsClosed (K : Set G) := hK
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  let x : F := ⟨q, hq⟩
  let C : Set (G ⧸ K) := ⋃ o : {o : orbitRel.Quotient N F // o ≠ Quotient.mk _ x},
    range fun n : N => (n : G) • ((o.1.out : F) : G ⧸ K)
  have hC : IsClosed C := (isCompact_iUnion fun o =>
    isCompact_range (continuous_subtype_val.smul continuous_const)).isClosed
  have hmk : ∀ (n : N) (y : F), (Quotient.mk (orbitRel N F) (n • y)) = Quotient.mk _ y :=
    fun n y => Quotient.sound ⟨n, rfl⟩
  refine ⟨Cᶜ, hC.isOpen_compl, fun hqC => ?_, fun q' hq'O hq' => ?_⟩
  · obtain ⟨o, n, hn⟩ := mem_iUnion.1 hqC
    have hx : n • o.1.out = x := Subtype.ext hn
    exact o.2 (((Quotient.out_eq o.1).symm.trans (hmk n _).symm).trans (congrArg _ hx))
  · let y : F := ⟨q', hq'⟩
    by_cases hxy : Quotient.mk (orbitRel N F) y = Quotient.mk _ x
    · obtain ⟨n, hn⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hxy))
      exact ⟨n, n.2, congrArg Subtype.val hn⟩
    · obtain ⟨m, hm⟩ := mem_orbit_iff.1 (orbitRel_apply.1
        (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel N F) y)).symm))
      refine (hq'O (mem_iUnion.2 ⟨⟨_, hxy⟩, m, ?_⟩)).elim
      change ((m • (Quotient.mk (orbitRel N F) y).out : F) : G ⧸ K) = q'
      rw [hm]

/-! ### Equivalent mapping cylinders -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The isotropy group of the coset `g L` is `g L g⁻¹`. -/
theorem stabilizer_coe_quotient (L : Subgroup G) (g : G) :
    stabilizer G (g : G ⧸ L) = L.map (MulAut.conj g).toMonoidHom := by
  have : (g : G ⧸ L) = g • ((1 : G) : G ⧸ L) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  rw [this, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- An element `g` with `g L g⁻¹ = L` normalizes `L`. -/
theorem mem_normalizer_of_map_conj_eq_self {L : Subgroup G} {g : G}
    (h : L.map (MulAut.conj g).toMonoidHom = L) : g ∈ Subgroup.normalizer (L : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · intro hk
    rw [← h, mem_map_conj_iff]
    simpa [mul_assoc] using hk
  · intro hk
    rw [← h, mem_map_conj_iff] at hk
    simpa [mul_assoc] using hk

/-- A point of `I` different from `1` arbitrarily close to `1`. -/
theorem exists_ne_one_mem_of_mem_nhds {S : Set I} (hS : S ∈ 𝓝 (1 : I)) : ∃ t ∈ S, t ≠ 1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  have h0 : (0 : ℝ) ≤ max 0 (1 - δ / 2) := le_max_left _ _
  have h1 : max 0 (1 - δ / 2) ≤ (1 : ℝ) := max_le zero_le_one (by linarith)
  have hlt : max 0 (1 - δ / 2) < (1 : ℝ) := max_lt zero_lt_one (by linarith)
  refine ⟨⟨_, h0, h1⟩, hball ?_, fun h => hlt.ne (congrArg Subtype.val h)⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  change max 0 (1 - δ / 2) - 1 < δ ∧ 1 - max 0 (1 - δ / 2) < δ
  constructor
  · linarith
  · linarith [le_max_right 0 (1 - δ / 2)]

section Equivalent

variable {H H' K : Subgroup G} (hHK : H ≤ K) (hH'K : H' ≤ K)

set_option quotPrecheck false in
local notation "π₁" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "π₂" => (cosetProjection hH'K).toContinuousMap
set_option quotPrecheck false in
local notation "pr₂" => TauCeti.MappingCylinder.proj (cosetProjection hH'K).toContinuousMap

/-- **Equivalent mapping cylinders** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem V.4.2 (p. 243)). Let `G` be a compact Lie group, `H, H' ⊆ K` closed subgroups,
and `ψ : M_π ≅ M_{π'}` an equivariant homeomorphism over `I` of the mapping cylinders of the
projections `π : G/H → G/K` and `π' : G/H' → G/K`. Then `H = n H' n⁻¹` for some `n ∈ N(K)`. -/
theorem exists_mem_normalizer_map_conj_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G))
    (ψ : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap ≃ₜ
      TauCeti.MappingCylinder (cosetProjection hH'K).toContinuousMap)
    (hψG : ∀ (g : G) m, ψ (g • m) = g • ψ m)
    (hψh : ∀ m, height (cosetProjection hH'K).toContinuousMap (ψ m) =
      height (cosetProjection hHK).toContinuousMap m) :
    ∃ n ∈ Subgroup.normalizer (K : Set G), H'.map (MulAut.conj n).toMonoidHom = H := by
  have hstab : ∀ m, stabilizer G (ψ m) = stabilizer G m := fun m => by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hψG, ψ.injective.eq_iff]
  -- The image of the base point `K`.
  obtain ⟨t₁, g₁, h₁⟩ := exists_mkCyl_eq hH'K (ψ (mkBase π₁ ((1 : G) : G ⧸ K)))
  have ht₁ : t₁ = 1 := by
    have := hψh (mkBase π₁ ((1 : G) : G ⧸ K))
    rwa [← h₁, height_mkCyl, height_mkBase] at this
  subst ht₁
  rw [mkCyl_one] at h₁
  have hg₁K : K.map (MulAut.conj g₁).toMonoidHom = K := by
    have := hstab (mkBase π₁ ((1 : G) : G ⧸ K))
    rw [← h₁, stabilizer_mkBase, stabilizer_mkBase, stabilizer_quotient] at this
    rwa [← stabilizer_coe_quotient]
  have hg₁N := mem_normalizer_of_map_conj_eq_self hg₁K
  -- The path `t ↦ proj ψ([t, H])` in `G/K`.
  let γ : C(I, G ⧸ K) := (pr₂).comp ((⟨ψ, ψ.continuous⟩ : C(_, _)).comp
    ((mkCyl π₁).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I ((1 : G) : G ⧸ H)))))
  have hγ1 : γ 1 = (g₁ : G ⧸ K) := by
    change pr₂ (ψ (mkCyl π₁ (1, ((1 : G) : G ⧸ H)))) = _
    rw [mkCyl_one]
    change pr₂ (ψ (mkBase π₁ ((1 : G) : G ⧸ K))) = _
    rw [← h₁, proj_mkBase]
    rfl
  have hF : ∀ x : G, (x : G ⧸ K) ∈ fixedPointsNormalizer H K ↔ ∀ h ∈ H, x⁻¹ * h * x ∈ K :=
    mem_fixedPointsNormalizer_mk_iff
  have hg₁F : (g₁ : G ⧸ K) ∈ fixedPointsNormalizer H K := (hF g₁).2 fun h hh => by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg₁N) h).1 (hHK hh)
    simpa using this
  obtain ⟨O, hO, hg₁O, hOF⟩ := exists_isOpen_fixed_subset_orbit_normalizer hG hH hK _ hg₁F
  obtain ⟨t, htO, ht1⟩ := exists_ne_one_mem_of_mem_nhds
    (γ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (hγ1 ▸ hg₁O)))
  have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
  -- `ψ([t, H]) = [t, x H']`.
  obtain ⟨t', x, hx⟩ := exists_mkCyl_eq hH'K (ψ (mkCyl π₁ (t, ((1 : G) : G ⧸ H))))
  have ht' : t' = t := by
    have := hψh (mkCyl π₁ (t, ((1 : G) : G ⧸ H)))
    rwa [← hx, height_mkCyl, height_mkCyl] at this
  subst ht'
  have hHx : H'.map (MulAut.conj x).toMonoidHom = H := by
    have := hstab (mkCyl π₁ (t', ((1 : G) : G ⧸ H)))
    rwa [← hx, stabilizer_mkCyl hH'K hlt, stabilizer_mkCyl hHK hlt, stabilizer_quotient,
      stabilizer_coe_quotient] at this
  have hγt : γ t' = (x : G ⧸ K) := by
    change pr₂ (ψ (mkCyl π₁ (t', ((1 : G) : G ⧸ H)))) = _
    rw [← hx, proj_mkCyl]
    rfl
  have hxF : (x : G ⧸ K) ∈ fixedPointsNormalizer H K := (hF x).2 fun h hh => by
    rw [← hHx, mem_map_conj_iff] at hh
    exact hH'K hh
  obtain ⟨n, hn, hnx⟩ := hOF _ (hγt ▸ htO) hxF
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hnx
  refine ⟨g₁ * ((n * g₁)⁻¹ * x), Subgroup.mul_mem _ hg₁N (Subgroup.le_normalizer hnx), ?_⟩
  ext h
  rw [mem_map_conj_iff]
  have hnH := map_conj_eq_of_mem_normalizer (Subgroup.inv_mem _ hn)
  rw [← hnH, mem_map_conj_iff, ← hHx, mem_map_conj_iff]
  constructor <;> intro hh <;> convert hh using 1 <;> group

end Equivalent

/-! ### Comparison of charts over a point -/

section FiberHomeomorph

variable {X B F F' : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace F'] {p : X → B}

/-- A point of a chart over `b` lies over the base of every chart containing `b`. -/
theorem BundleChart.proj_apply_mem (φ : BundleChart F p) (φ' : BundleChart F' p) {b : B}
    (hb : b ∈ φ.base) (hb' : b ∈ φ'.base) (m : F) : p (φ (m, ⟨b, hb⟩)) ∈ φ'.base :=
  (φ.proj_apply (m, ⟨b, hb⟩)).symm ▸ hb'

/-- The homeomorphism `m ↦ pr₁ φ'⁻¹(φ(m, b))` of the fibers of two charts at a point `b` of both
bases. -/
def BundleChart.fiberHomeomorph (φ : BundleChart F p) (φ' : BundleChart F' p) {b : B}
    (hb : b ∈ φ.base) (hb' : b ∈ φ'.base) : F ≃ₜ F' where
  toFun m := (φ'.inv (φ (m, ⟨b, hb⟩)) (φ.proj_apply_mem φ' hb hb' m)).1
  invFun m := (φ.inv (φ' (m, ⟨b, hb'⟩)) (φ'.proj_apply_mem φ hb' hb m)).1
  left_inv m := congrArg Prod.fst ((φ.inv_eq_iff _).2
    (φ'.apply_inv_fst _ _ ⟨b, hb'⟩ (φ.proj_apply (m, ⟨b, hb⟩)).symm).symm)
  right_inv m := congrArg Prod.fst ((φ'.inv_eq_iff _).2
    (φ.apply_inv_fst _ _ ⟨b, hb⟩ (φ'.proj_apply (m, ⟨b, hb'⟩)).symm).symm)
  continuous_toFun := continuous_fst.comp (φ'.continuous_inv.comp
    (f := fun m => (⟨φ (m, ⟨b, hb⟩), φ.proj_apply_mem φ' hb hb' m⟩ : ↥(p ⁻¹' φ'.base)))
    ((φ.continuous_apply.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
  continuous_invFun := continuous_fst.comp (φ.continuous_inv.comp
    (f := fun m => (⟨φ' (m, ⟨b, hb'⟩), φ'.proj_apply_mem φ hb' hb m⟩ : ↥(p ⁻¹' φ.base)))
    ((φ'.continuous_apply.comp (continuous_id.prodMk continuous_const)).subtype_mk _))

/-- `φ'(ψ(m), b) = φ(m, b)` for the homeomorphism `ψ` of the fibers at `b`. -/
theorem BundleChart.apply_fiberHomeomorph (φ : BundleChart F p) (φ' : BundleChart F' p)
    {b : B} (hb : b ∈ φ.base) (hb' : b ∈ φ'.base) (m : F) :
    φ' (φ.fiberHomeomorph φ' hb hb' m, ⟨b, hb'⟩) = φ (m, ⟨b, hb⟩) :=
  φ'.apply_inv_fst _ _ ⟨b, hb'⟩ (φ.proj_apply (m, ⟨b, hb⟩)).symm

end FiberHomeomorph

/-! ### One subgroup for a connected base -/

section Uniform

variable {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [MulAction G W]
  {θ : I × B → OrbitType G} (s : SpaceOver θ W)

/-- **Cross sections near a point** with isotropy groups `H` and `K`: an open neighborhood `U` of
`b` with a cross section `c : I × U → W` of the projection whose isotropy groups are `K` over
`0 × U` and `H` over `(0, 1] × U`. -/
def HasCylinderSectionsAt (H K : Subgroup G) (b : B) : Prop :=
  ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : C(I × U, W),
    (∀ z : I × U, s.proj (c z) = (z.1, (z.2 : B))) ∧
    (∀ z : I × U, z.1 ≠ 0 → stabilizer G (c z) = H) ∧ ∀ u, stabilizer G (c (0, u)) = K

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Local cross sections are cross sections near every point. -/
theorem hasCylinderSections_iff {H K : Subgroup G} :
    HasCylinderSections H K s ↔ ∀ b, HasCylinderSectionsAt s H K b :=
  Iff.rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Cross sections near `b` are cross sections near every point of their domain. -/
theorem HasCylinderSectionsAt.eventually {H K : Subgroup G} {b : B}
    (h : HasCylinderSectionsAt s H K b) : ∀ᶠ b' in 𝓝 b, HasCylinderSectionsAt s H K b' := by
  obtain ⟨U, hU, hb, hc⟩ := h
  exact Filter.eventually_of_mem (hU.mem_nhds hb) fun b' hb' => ⟨U, hU, hb', hc⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Translating cross sections by `n ∈ N(K)` replaces `H` by `n H n⁻¹`. -/
theorem HasCylinderSectionsAt.smul [ContinuousConstSMul G W] {H K : Subgroup G} {b : B}
    (h : HasCylinderSectionsAt s H K b) {n : G} (hn : n ∈ Subgroup.normalizer (K : Set G)) :
    HasCylinderSectionsAt s (H.map (MulAut.conj n).toMonoidHom) K b := by
  obtain ⟨U, hU, hb, c, hcs, hcH, hcK⟩ := h
  refine ⟨U, hU, hb, ⟨fun z => n • c z, (continuous_const_smul n).comp c.continuous⟩,
    fun z => ?_, fun z hz => ?_, fun u => ?_⟩
  · change s.proj (n • c z) = _
    rw [s.proj_smul, hcs]
  · change stabilizer G (n • c z) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, hcH z hz]
  · change stabilizer G (n • c (0, u)) = _
    rw [stabilizer_smul_eq_stabilizer_map_conj, hcK u, map_conj_eq_of_mem_normalizer hn]

variable [ContinuousSMul G W] [T2Space W]

/-- **Uniqueness of the subgroup up to `N(K)`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243)). Let `G` be a compact Lie group and `W` a Hausdorff
`G`-space over `I × B`. If cross sections with isotropy groups `H, K` and `H', K` exist near the
same point `b`, then `H = n H' n⁻¹` for some `n ∈ N(K)`. -/
theorem HasCylinderSectionsAt.exists_mem_normalizer
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H H' K : Subgroup G} (hHK : H ≤ K)
    (hH'K : H' ≤ K) (hH : IsClosed (H : Set G)) (hH' : IsClosed (H' : Set G))
    (hK : IsClosed (K : Set G)) {b : B} (h : HasCylinderSectionsAt s H K b)
    (h' : HasCylinderSectionsAt s H' K b) :
    ∃ n ∈ Subgroup.normalizer (K : Set G), H'.map (MulAut.conj n).toMonoidHom = H := by
  obtain ⟨U, hU, hb, c, hcs, hcH, hcK⟩ := h
  obtain ⟨U', hU', hb', c', hcs', hcH', hcK'⟩ := h'
  obtain ⟨φ, ⟨hφG, hφh⟩, hφU⟩ := exists_mem_cylinderCharts hHK s hH hK hU c hcs hcH hcK
  obtain ⟨φ', ⟨hφ'G, hφ'h⟩, hφ'U⟩ := exists_mem_cylinderCharts hH'K s hH' hK hU' c' hcs' hcH' hcK'
  have hbφ : b ∈ φ.base := hφU ▸ hb
  have hbφ' : b ∈ φ'.base := hφ'U ▸ hb'
  let ψ := φ.fiberHomeomorph φ' hbφ hbφ'
  have hψ : ∀ m, φ' (ψ m, ⟨b, hbφ'⟩) = φ (m, ⟨b, hbφ⟩) := φ.apply_fiberHomeomorph φ' hbφ hbφ'
  refine exists_mem_normalizer_map_conj_eq hHK hH'K hG hH hK ψ (fun g m => ?_) (fun m => ?_)
  · refine congrArg Prod.fst (φ'.apply_injective
      (?_ : φ' (ψ (g • m), ⟨b, hbφ'⟩) = φ' (g • ψ m, ⟨b, hbφ'⟩)))
    rw [hψ, hφG, hφ'G, hψ]
  · have h1 := hφ'h (ψ m) ⟨b, hbφ'⟩
    rw [hψ, hφh] at h1
    exact symm_inj.1 h1.symm

/-- **One subgroup for a connected base** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243)). Let `G` be a compact Lie group, `K` a closed subgroup
and `W` a Hausdorff `G`-space over `I × B` with `B` connected. Suppose every point of `B` has
cross sections near it with isotropy groups `H_b, K` for some closed `H_b ⊆ K`. If `H ⊆ K` is one
of these subgroups, then `W` has cross sections with isotropy groups `H, K` near every point. -/
theorem hasCylinderSections_of_preconnectedSpace [PreconnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : Subgroup G} (hHK : H ≤ K)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hloc : ∀ b : B, ∃ H' : Subgroup G, H' ≤ K ∧ IsClosed (H' : Set G) ∧
      HasCylinderSectionsAt s H' K b)
    {b₀ : B} (h₀ : HasCylinderSectionsAt s H K b₀) : HasCylinderSections H K s := by
  set S := {b | HasCylinderSectionsAt s H K b}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun b hb => hb.eventually
  have hSc : IsClosed S := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun b hb => ?_)
    obtain ⟨H', hH'K, hH', h'⟩ := hloc b
    filter_upwards [h'.eventually] with b' hb' hb'S
    obtain ⟨n, hn, hnH⟩ :=
      HasCylinderSectionsAt.exists_mem_normalizer s hG hHK hH'K hH hH' hK hb'S hb'
    have h'' := h'.smul s hn
    rw [hnH] at h''
    exact hb h''
  have hSu := IsClopen.eq_univ ⟨hSc, hS⟩ ⟨b₀, h₀⟩
  exact fun b => (hSu.symm ▸ mem_univ b : b ∈ S)

end Uniform

end TopComb
