module

public import TopComb.TransformationGroups.TubeTheoremSectionsLift
public import TopComb.TransformationGroups.CylinderBundleSubgroup

/-!
# Local cross sections for the tube theorem

The local cross sections in the proof of the tube theorem (Theorem V.4.2 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 243). Let `G` be a
compact Lie group and `W` a Hausdorff `G`-space over `I × B` (`TopComb.SpaceOver`) whose orbits
over `0 × B` have type `G/K` and whose other orbits have type `G/H`. Near every point `b ∈ B` there
are cross sections `I × U → W` whose isotropy groups are `K` over `0 × U` and a conjugate `H' ⊆ K`
of `H` elsewhere (`TopComb.exists_hasCylinderSectionsAt`); for `B` connected one `H'` works for
all of `B` (`TopComb.exists_hasCylinderSections`).

The proof follows the book. Let `w` be a point over `(0, b)` with `G_w = K` and `T` a slice at
`w`.

* Over `(0, t₁) × U` the `K`-orbit type of the points of `T` is locally constant
  (`TopComb.exists_nhds_stabilizer_eq_smul`: near `a`, a `K`-slice at `a` meets the orbits, and its
  points have isotropy groups inside `G_a` and conjugate to `G_a`, hence equal to `G_a`), so it is
  constant over `(0, t₁) × U₂` (`TopComb.exists_nhds_forall_stabilizer_eq_smul`).
* There is a cross section in `T` over `t₀ × U₃` with isotropy groups `H' = G_{a₀}`, from a local
  trivialization of the part of `T` over `(0, t₁) × U₂` (`TopComb.exists_levelSection`).
* The covering homotopy theorem for `K` moves it to cross sections in `T` over `(0, t₁) × U₃`,
  which extend over `0 × U₃` by the `K`-fixed points of `T` (`TopComb.exists_sliceSection`).
* The covering homotopy theorem for `G` moves the cross section over `t₀ × U₃` to `[t₀, 1] × U₃`.

The paracompactness hypothesis on `B` (and the homotopy type of a CW complex) is replaced by
`I × B` hereditarily paracompact, the hypothesis of the covering homotopy theorem
(`TopComb.exists_covering_homotopy`); `B` need not be locally connected.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function unitInterval Pointwise

namespace TopComb

/-! ### Isotropy groups up to conjugation by `K` -/

section Conj

variable {G : Type*} [Group G] {W : Type*} [MulAction G W] {K : Subgroup G}

/-- Isotropy groups conjugate by elements of `K`: transitivity. -/
theorem stabilizer_eq_smul_trans {x y z : W}
    (hxy : ∃ k ∈ K, stabilizer G y = stabilizer G (k • x))
    (hyz : ∃ k ∈ K, stabilizer G z = stabilizer G (k • y)) :
    ∃ k ∈ K, stabilizer G z = stabilizer G (k • x) := by
  obtain ⟨k, hk, h1⟩ := hxy
  obtain ⟨k', hk', h2⟩ := hyz
  refine ⟨k' * k, K.mul_mem hk' hk, ?_⟩
  rw [h2, stabilizer_smul_eq_stabilizer_map_conj, h1, ← stabilizer_smul_eq_stabilizer_map_conj,
    smul_smul]

/-- Isotropy groups conjugate by elements of `K`: symmetry. -/
theorem stabilizer_eq_smul_symm {x y : W} (h : ∃ k ∈ K, stabilizer G y = stabilizer G (k • x)) :
    ∃ k ∈ K, stabilizer G x = stabilizer G (k • y) := by
  obtain ⟨k, hk, h1⟩ := h
  refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
  rw [stabilizer_smul_eq_stabilizer_map_conj, h1, ← stabilizer_smul_eq_stabilizer_map_conj,
    inv_smul_smul]

end Conj

theorem unitInterval_ne_zero_of_pos {t : I} (h : 0 < (t : ℝ)) : t ≠ 0 := fun ht => by
  rw [ht] at h
  exact lt_irrefl _ h

theorem coe_projIcc_unitInterval {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ((projIcc 0 1 zero_le_one r : I) : ℝ) = r := by
  rw [projIcc_of_mem _ ⟨h0, h1⟩]

/-! ### The part of a slice over a set of `I × B` -/

section Slice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  {B : Type*} [TopologicalSpace B] {ω : I × B → OrbitType G} (s : SpaceOver ω W)
  {w : W} {T : SubMulAction (stabilizer G w) W}

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- Points of a slice at `w` with the same image in the base lie in one `G_w`-orbit. -/
theorem exists_smul_eq_of_mem_slice (hT : IsSlice G w (T : Set W)) {x x' : W} (hx : x ∈ T)
    (hx' : x' ∈ T) (h : s.proj x = s.proj x') : ∃ k ∈ stabilizer G w, k • x = x' := by
  obtain ⟨g, hg⟩ := s.exists_smul_eq_of_proj_eq h
  exact ⟨g, hT.mem_stabilizer hx (hg ▸ hx'), hg⟩

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- The isotropy groups at points of a slice at `w` lie in `G_w`. -/
theorem stabilizer_le_of_mem_slice (hT : IsSlice G w (T : Set W)) {x : W} (hx : x ∈ T) :
    stabilizer G x ≤ stabilizer G w := fun g hg =>
  hT.mem_stabilizer hx (by rw [mem_stabilizer_iff.1 hg]; exact hx)

omit [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W] [T2Space W] in
/-- Points of a slice at `w` with the same intersection of their isotropy groups with `G_w` have
the same isotropy groups. -/
theorem stabilizer_eq_of_comap_eq (hT : IsSlice G w (T : Set W)) {x y : W} (hx : x ∈ T)
    (hy : y ∈ T) (h : (stabilizer G x).comap (stabilizer G w).subtype =
      (stabilizer G y).comap (stabilizer G w).subtype) : stabilizer G x = stabilizer G y := by
  ext g
  constructor
  · intro hg
    have : (⟨g, stabilizer_le_of_mem_slice hT hx hg⟩ : stabilizer G w) ∈
        (stabilizer G x).comap (stabilizer G w).subtype := hg
    rw [h] at this
    exact this
  · intro hg
    have : (⟨g, stabilizer_le_of_mem_slice hT hy hg⟩ : stabilizer G w) ∈
        (stabilizer G y).comap (stabilizer G w).subtype := hg
    rw [← h] at this
    exact this

omit [CompactSpace G] [T2Space W] in
/-- The projection to the base restricted to a slice is an open map. -/
theorem isOpenMap_proj_slice (hT : IsSlice G w (T : Set W)) :
    IsOpenMap fun x : T => s.proj x := by
  have h1 := (IsSlice.isOpenEmbedding_orbitQuotientMap T hT).1.isOpenMap
  have h2 := isOpenMap_quotient_mk'_mul (Γ := stabilizer G w) (T := T)
  exact s.homeo.isOpenMap.comp (h1.comp h2)

omit [CompactSpace G] [T2Space W] in
/-- The projection to the base restricted to the orbit space of a slice is an embedding. -/
theorem isInducing_proj_slice (hT : IsSlice G w (T : Set W)) :
    IsInducing (s.homeo ∘ orbitQuotientMap (stabilizer G w) T) :=
  s.homeo.isInducing.comp (IsSlice.isOpenEmbedding_orbitQuotientMap T hT).1.isInducing

/-- The part `T ∩ p⁻¹(R)` of `T` over a set `R ⊆ I × B`. -/
def sliceOverBase (T : SubMulAction (stabilizer G w) W) (R : Set (I × B)) :
    SubMulAction (stabilizer G w) W :=
  sliceOver T (s.homeo ⁻¹' R)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W]
  [T2Space W] in
theorem mem_sliceOverBase {R : Set (I × B)} {x : W} :
    x ∈ sliceOverBase s T R ↔ x ∈ T ∧ s.proj x ∈ R :=
  Iff.rfl

/-- **The orbit space of the part of a slice over `R`**: `(T ∩ p⁻¹(R)) / G_w ≅ R` when every point
of `R` is the image of a point of `T`. -/
def sliceOverBaseHomeomorph (hT : IsSlice G w (T : Set W)) {R : Set (I × B)}
    (hR : R ⊆ s.proj '' T) :
    orbitRel.Quotient (stabilizer G w) (sliceOverBase s T R) ≃ₜ R :=
  (hT.sliceOverOrbitHomeomorph T (A := s.homeo ⁻¹' R) fun q hq => by
    obtain ⟨x, hx, hxq⟩ := hR hq
    exact ⟨x, hx, s.homeo.injective hxq⟩).trans (s.homeo.subtype fun _ => Iff.rfl)

omit [CompactSpace G] [T2Space W] in
theorem sliceOverBaseHomeomorph_mk (hT : IsSlice G w (T : Set W)) {R : Set (I × B)}
    (hR : R ⊆ s.proj '' T) (x : sliceOverBase s T R) :
    (sliceOverBaseHomeomorph s hT hR (Quotient.mk _ x) : I × B) = s.proj x :=
  rfl

/-! ### The `K`-orbit types on a slice -/

variable [CompletelyRegularSpace W]

/-- **Locally constant `K`-orbit types** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243)). Let `T` be a slice at `w`, `K = G_w`, and let the
orbits over `(0, 1] × B` have type `G/H`. Near the image of a point `a ∈ T` over `(0, 1] × B`, the
isotropy groups of the points of `T` over `(0, 1] × B` are conjugate to `G_a` by elements of `K`:
a `K`-slice at `a` meets the orbits near `a`, and its points have isotropy groups inside `G_a` and
conjugate to `G_a` in `G`, hence equal to `G_a`. -/
theorem exists_nhds_stabilizer_eq_smul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H)
    (hT : IsSlice G w (T : Set W)) {a : W} (ha : a ∈ T) (ha0 : (s.proj a).1 ≠ 0) :
    ∃ V : Set (I × B), IsOpen V ∧ s.proj a ∈ V ∧ ∀ a' ∈ T, s.proj a' ∈ V → (s.proj a').1 ≠ 0 →
      ∃ k ∈ stabilizer G w, stabilizer G a' = stabilizer G (k • a) := by
  have hK : IsClosed (stabilizer G w : Set G) := isClosed_stabilizer_of_continuousSMul w
  obtain ⟨Sg, hSg⟩ := exists_isSlice_of_isClosed_subgroup hG (stabilizer G w) hK a
  set N : Set W := (univ : Set (stabilizer G w)) • Sg
  have hN : IsOpen N := isOpen_univ_smul_of_isSlice hSg
  refine ⟨(fun x : T => s.proj x) '' {x : T | (x : W) ∈ N},
    isOpenMap_proj_slice s hT _ (hN.preimage continuous_subtype_val), ⟨⟨a, ha⟩, ?_, rfl⟩, ?_⟩
  · exact mem_univ_smul_iff.2 ⟨1, by rw [inv_one, one_smul]; exact hSg.mem⟩
  rintro a' ha' ⟨x, hxN, hxa'⟩ ha'0
  obtain ⟨k₁, hk₁⟩ := mem_univ_smul_iff.1 (show (x : W) ∈ N from hxN)
  set y₁ := k₁⁻¹ • (x : W)
  have hy₁T : y₁ ∈ T := T.smul_mem k₁⁻¹ x.2
  have hle : stabilizer G y₁ ≤ stabilizer G a := fun g hg => by
    have hgK : g ∈ stabilizer G w := stabilizer_le_of_mem_slice hT hy₁T hg
    have : (⟨g, hgK⟩ : stabilizer G w) ∈ stabilizer (stabilizer G w) a := hSg.mem_stabilizer hk₁
      (by change g • y₁ ∈ Sg; rw [mem_stabilizer_iff.1 hg]; exact hk₁)
    exact this
  have hy₁x : s.proj y₁ = s.proj x := s.proj_smul _ _
  have htype : OrbitType.mk (stabilizer G a) = OrbitType.mk (stabilizer G y₁) := by
    rw [← orbitTypeOf, ← orbitTypeOf, s.orbitTypeOf_eq, s.orbitTypeOf_eq, hy₁x, hH _ ha0]
    change s.proj x = s.proj a' at hxa'
    rw [hxa', hH _ ha'0]
  obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 htype
  have hy₁a : stabilizer G a = stabilizer G y₁ :=
    eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul y₁) hle hc
  obtain ⟨g, hgK, hga'⟩ := exists_smul_eq_of_mem_slice s hT x.2 ha' hxa'
  refine ⟨g * k₁, (stabilizer G w).mul_mem hgK k₁.2, ?_⟩
  have hx : (x : W) = (k₁ : G) • y₁ := by
    change (x : W) = (k₁ : G) • (k₁⁻¹ : stabilizer G w) • (x : W)
    rw [Subgroup.smul_def, smul_smul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
      one_smul]
  rw [← hga', hx, smul_smul, stabilizer_smul_eq_stabilizer_map_conj (g * k₁) y₁,
    stabilizer_smul_eq_stabilizer_map_conj (g * k₁) a, hy₁a]

/-- **Constant `K`-orbit types over a box** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243)). Let `T` be a slice at `w`, `K = G_w`, with every point
of `[0, t₁) × U₁` the image of a point of `T`, and let `a₀ ∈ T` lie over `(t₀, b)` with
`0 < t₀ < t₁`. Then for a neighborhood `U₂` of `b` the isotropy groups of the points of `T` over
`(0, t₁) × U₂` are conjugate to `G_{a₀}` by elements of `K`: the relation is locally constant along
each interval `(0, t₁) × {u}`. -/
theorem exists_nhds_forall_stabilizer_eq_smul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H)
    (hT : IsSlice G w (T : Set W)) {t₁ : ℝ} (ht₁ : t₁ ≤ 1) {U₁ : Set B} (hU₁ : IsOpen U₁)
    (hbox : ∀ z : I × B, (z.1 : ℝ) < t₁ → z.2 ∈ U₁ → ∃ x ∈ T, s.proj x = z)
    {a₀ : W} (ha₀ : a₀ ∈ T) (ha₀0 : 0 < ((s.proj a₀).1 : ℝ)) (ha₀1 : ((s.proj a₀).1 : ℝ) < t₁)
    (hb : (s.proj a₀).2 ∈ U₁) :
    ∃ U₂ : Set B, IsOpen U₂ ∧ (s.proj a₀).2 ∈ U₂ ∧ U₂ ⊆ U₁ ∧
      ∀ a ∈ T, 0 < ((s.proj a).1 : ℝ) → ((s.proj a).1 : ℝ) < t₁ → (s.proj a).2 ∈ U₂ →
        ∃ k ∈ stabilizer G w, stabilizer G a = stabilizer G (k • a₀) := by
  set t₀ := (s.proj a₀).1
  obtain ⟨V₀, hV₀, ha₀V₀, hV₀'⟩ :=
    exists_nhds_stabilizer_eq_smul s hG hH hT ha₀ (unitInterval_ne_zero_of_pos ha₀0)
  refine ⟨U₁ ∩ (fun u => (t₀, u)) ⁻¹' V₀,
    hU₁.inter (hV₀.preimage (continuous_const.prodMk continuous_id)), ⟨hb, ha₀V₀⟩,
    inter_subset_left, ?_⟩
  rintro a ha hpos hlt ⟨hu₁, hu₀⟩
  set u := (s.proj a).2
  obtain ⟨x₀, hx₀T, hx₀⟩ := hbox (t₀, u) ha₀1 hu₁
  have h1 : ∃ k ∈ stabilizer G w, stabilizer G x₀ = stabilizer G (k • a₀) :=
    hV₀' x₀ hx₀T (by rw [hx₀]; exact hu₀)
      (by rw [hx₀]; exact unitInterval_ne_zero_of_pos ha₀0)
  let P : ℝ → ℝ → Prop := fun r r' => ∀ x ∈ T, ∀ x' ∈ T,
    s.proj x = (projIcc 0 1 zero_le_one r, u) → s.proj x' = (projIcc 0 1 zero_le_one r', u) →
      ∃ k ∈ stabilizer G w, stabilizer G x' = stabilizer G (k • x)
  have hmemI : ∀ r ∈ Ioo 0 t₁, ((projIcc 0 1 zero_le_one r : I) : ℝ) = r := fun r hr =>
    coe_projIcc_unitInterval hr.1.le (hr.2.le.trans ht₁)
  have hP : P t₀ (s.proj a).1 := by
    refine isPreconnected_Ioo.induction₂ P (fun r hr => ?_) (fun r r' r'' _ hr' _ h1 h2 => ?_)
      (fun r r' _ _ h => ?_) ⟨ha₀0, ha₀1⟩ ⟨hpos, hlt⟩
    · obtain ⟨x₁, hx₁T, hx₁⟩ := hbox (projIcc 0 1 zero_le_one r, u)
        (by rw [hmemI r hr]; exact hr.2) hu₁
      obtain ⟨V₁, hV₁, hx₁V₁, hV₁'⟩ := exists_nhds_stabilizer_eq_smul s hG hH hT hx₁T
        (by rw [hx₁]; exact unitInterval_ne_zero_of_pos (by rw [hmemI r hr]; exact hr.1))
      have hcont : Continuous fun r' : ℝ => ((projIcc 0 1 zero_le_one r', u) : I × B) :=
        continuous_projIcc.prodMk continuous_const
      have hev : ∀ᶠ r' in 𝓝 r, (projIcc 0 1 zero_le_one r', u) ∈ V₁ :=
        hcont.continuousAt.preimage_mem_nhds (hV₁.mem_nhds (hx₁ ▸ hx₁V₁))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r' hr' hr'I
      intro x hxT x' hx'T hx hx'
      obtain ⟨k, hk, hkx⟩ := exists_smul_eq_of_mem_slice s hT hx₁T hxT (hx₁.trans hx.symm)
      have h2 := hV₁' x' hx'T (by rw [hx']; exact hr')
        (by rw [hx']; exact unitInterval_ne_zero_of_pos (by rw [hmemI r' hr'I]; exact hr'I.1))
      exact stabilizer_eq_smul_trans (stabilizer_eq_smul_symm ⟨k, hk, by rw [hkx]⟩) h2
    · intro x hxT x'' hx''T hx hx''
      obtain ⟨x', hx'T, hx'⟩ := hbox (projIcc 0 1 zero_le_one r', u)
        (by rw [hmemI r' hr']; exact hr'.2) hu₁
      exact stabilizer_eq_smul_trans (h1 x hxT x' hx'T hx hx') (h2 x' hx'T x'' hx''T hx' hx'')
    · intro x hxT x' hx'T hx hx'
      exact stabilizer_eq_smul_symm (h x' hx'T x hxT hx' hx)
  exact stabilizer_eq_smul_trans h1
    (hP x₀ hx₀T a ha (by rw [hx₀, projIcc_val]) (by rw [projIcc_val]))

/-- **A cross section over a level** (Bredon, *Introduction to Compact Transformation Groups*, proof
of Theorem V.4.2 (p. 243)). In the situation of `TopComb.exists_nhds_forall_stabilizer_eq_smul`, the
part of `T` over `(0, t₁) × U₂` is a `K`-space with one orbit type, so it is locally trivial
(Theorem II.5.8); this gives a cross section in `T` over `t₀ × U₃`, `U₃` a neighborhood of `b`, with
isotropy groups `G_{a₀}`. -/
theorem exists_levelSection (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hT : IsSlice G w (T : Set W)) {t₁ : ℝ} {U₂ : Set B} (hU₂ : IsOpen U₂)
    (hbox : ∀ z : I × B, (z.1 : ℝ) < t₁ → z.2 ∈ U₂ → ∃ x ∈ T, s.proj x = z)
    {a₀ : W} (ha₀ : a₀ ∈ T) (ha₀0 : 0 < ((s.proj a₀).1 : ℝ)) (ha₀1 : ((s.proj a₀).1 : ℝ) < t₁)
    (hb : (s.proj a₀).2 ∈ U₂)
    (hconj : ∀ a ∈ T, 0 < ((s.proj a).1 : ℝ) → ((s.proj a).1 : ℝ) < t₁ → (s.proj a).2 ∈ U₂ →
      ∃ k ∈ stabilizer G w, stabilizer G a = stabilizer G (k • a₀)) :
    ∃ U₃ : Set B, IsOpen U₃ ∧ (s.proj a₀).2 ∈ U₃ ∧ U₃ ⊆ U₂ ∧ ∃ c : C(U₃, W), ∀ u,
      c u ∈ T ∧ s.proj (c u) = ((s.proj a₀).1, (u : B)) ∧
        stabilizer G (c u) = stabilizer G a₀ := by
  set t₀ := (s.proj a₀).1
  set R : Set (I × B) := {z | 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < t₁ ∧ z.2 ∈ U₂}
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (hU₂.preimage continuous_snd))
  have hR : R ⊆ s.proj '' T := fun z hz => hbox z hz.2.1 hz.2.2
  set Z := sliceOverBase s T R
  have hZT : (Z : Set W) ⊆ T := fun x hx => ((mem_sliceOverBase s).1 hx).1
  set κ := sliceOverBaseHomeomorph s hT hR
  have ha₀Z : a₀ ∈ Z := (mem_sliceOverBase s).2 ⟨ha₀, ha₀0, ha₀1, hb⟩
  have := compactSpace_stabilizer (G := G) w
  set H'' := stabilizer (stabilizer G w) (⟨a₀, ha₀Z⟩ : Z)
  have hstabZ : ∀ x : Z, (stabilizer (stabilizer G w) x).map (stabilizer G w).subtype =
      stabilizer G (x : W) := map_subtype_stabilizer_of_isSlice hT hZT
  have hX : ∀ x : Z, IsOrbitOfType (orbit (stabilizer G w) x) H'' := by
    intro x
    obtain ⟨hxT, hxR⟩ := (mem_sliceOverBase s).1 x.2
    obtain ⟨k, hk, hkx⟩ := hconj x hxT hxR.1 hxR.2.1 hxR.2.2
    refine ⟨x, rfl, ⟨k, hk⟩, Subgroup.map_injective (stabilizer G w).subtype_injective ?_⟩
    have h0 : H''.map (stabilizer G w).subtype = stabilizer G a₀ := hstabZ ⟨a₀, ha₀Z⟩
    rw [hstabZ, hkx, stabilizer_smul_eq_stabilizer_map_conj, ← h0, Subgroup.map_map,
      Subgroup.map_map]
    congr 1
  have hslice : ∀ x : Z, ∃ S : Set Z, IsSlice (stabilizer G w) x S := fun x =>
    exists_isSlice_of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_stabilizer hG w) x
  set q := κ.symm ⟨s.proj a₀, ha₀0, ha₀1, hb⟩
  obtain ⟨A₀, φ, hA₀, hqA₀, hφπ, hφG⟩ := exists_localTrivialization_of_isSlice hX hslice q
  set V : Set (I × B) := Subtype.val '' (κ '' A₀)
  have hV : IsOpen V := hRo.isOpenMap_subtype_val _ (κ.isOpenMap _ hA₀)
  set U₃ := (fun u => (t₀, u)) ⁻¹' V
  have hmem : ∀ u : U₃, ((t₀, (u : B)) : I × B) ∈ R := fun u => by
    obtain ⟨z, _, hz⟩ := u.2
    have := z.2
    rw [hz] at this
    exact this
  have hmemA : ∀ u : U₃, κ.symm ⟨(t₀, u), hmem u⟩ ∈ A₀ := fun u => by
    obtain ⟨z, ⟨q', hq', rfl⟩, hz⟩ := u.2
    have : (⟨(t₀, (u : B)), hmem u⟩ : R) = κ q' := Subtype.ext hz.symm
    rw [this, κ.symm_apply_apply]
    exact hq'
  refine ⟨U₃, hV.preimage (continuous_const.prodMk continuous_id),
    ⟨κ q, ⟨q, hqA₀, rfl⟩, by rw [κ.apply_symm_apply]⟩, fun u hu => ?_, ?_⟩
  · obtain ⟨z, _, hz⟩ := hu
    have := z.2
    rw [hz] at this
    exact this.2.2
  refine ⟨⟨fun u => ((φ (QuotientGroup.mk 1, ⟨κ.symm ⟨(t₀, u), hmem u⟩, hmemA u⟩) : Z) : W),
    continuous_subtype_val.comp (continuous_subtype_val.comp (φ.continuous.comp
      (continuous_const.prodMk ((κ.symm.continuous.comp ((continuous_const.prodMk
        continuous_subtype_val).subtype_mk hmem)).subtype_mk hmemA))))⟩, fun u => ?_⟩
  set p : (stabilizer G w ⧸ H'') × A₀ :=
    (QuotientGroup.mk 1, ⟨κ.symm ⟨(t₀, u), hmem u⟩, hmemA u⟩)
  change ((φ p : Z) : W) ∈ T ∧ s.proj ((φ p : Z) : W) = (t₀, (u : B)) ∧
    stabilizer G ((φ p : Z) : W) = stabilizer G a₀
  have hxT : ((φ p : Z) : W) ∈ T := hZT (φ p : Z).2
  have hproj : s.proj ((φ p : Z) : W) = (t₀, (u : B)) := by
    have h1 := congrArg (fun q => (κ q : I × B)) (hφπ p)
    simp only [p, κ.apply_symm_apply] at h1
    exact h1
  refine ⟨hxT, hproj, ?_⟩
  have hle : stabilizer G a₀ ≤ stabilizer G ((φ p : Z) : W) := fun g hg => by
    have hgK := stabilizer_le_of_mem_slice hT ha₀ hg
    have hgH : (⟨g, hgK⟩ : stabilizer G w) ∈ H'' :=
      mem_stabilizer_iff.2 (Subtype.ext (mem_stabilizer_iff.1 hg))
    have h1 := hφG ⟨g, hgK⟩ p
    have hp1 : (⟨g, hgK⟩ : stabilizer G w) • p.1 = p.1 := by
      change (⟨g, hgK⟩ : stabilizer G w) • (QuotientGroup.mk 1 : stabilizer G w ⧸ H'') =
        QuotientGroup.mk 1
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by rw [mul_one]; exact H''.inv_mem hgH)
    rw [hp1] at h1
    exact mem_stabilizer_iff.2 (congrArg Subtype.val h1).symm
  have hpos : 0 < ((s.proj ((φ p : Z) : W)).1 : ℝ) := by rw [hproj]; exact ha₀0
  have hlt : ((s.proj ((φ p : Z) : W)).1 : ℝ) < t₁ := by rw [hproj]; exact ha₀1
  have hu₂ : (s.proj ((φ p : Z) : W)).2 ∈ U₂ := by rw [hproj]; exact (hmem u).2.2
  obtain ⟨k, hk, hkx⟩ := hconj _ hxT hpos hlt hu₂
  refine eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul a₀) hle (a := k⁻¹) ?_
  rw [hkx, ← stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul]

theorem convexComb_mem_Ioo {p q a b : ℝ} (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) (r : I) :
    (1 - (r : ℝ)) * a + r * b ∈ Ioo p q := by
  simpa only [smul_eq_mul] using
    convex_Ioo p q ha hb (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 (r : ℝ))

omit [CompletelyRegularSpace W] in
/-- **Cross sections in a slice over `[0, t₁) × U`** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.4.2 (p. 243)). Let `T` be a slice at `w`, `K = G_w`,
with the orbits over `0 × B` of type `G/K`, every point of `[0, t₁) × U` the image of a point of
`T`, and the isotropy groups of the points of `T` over `(0, t₁) × U` conjugate to `G_{a₀}` by
elements of `K`. A cross section `c₀` in `T` over `t₀ × U` with isotropy groups `G_{a₀}` gives a
cross section over `[0, t₁) × U` with isotropy groups `G_{a₀}` over `(0, t₁) × U` and `K` over `0 ×
U`: over `(0, t₁) × U` by the covering homotopy theorem for `K` (`TopComb.exists_section_lift`), and
over `0 × U` by the `K`-fixed points of `T` (`TopComb.continuousAt_of_mem_fixedPoints`). -/
theorem exists_sliceSection (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space B]
    (hBp : HereditarilyParacompact (I × B))
    (hK : ∀ u, ω (0, u) = OrbitType.mk (stabilizer G w)) (hT : IsSlice G w (T : Set W))
    {t₁ : ℝ} (ht₁ : t₁ ≤ 1) {U : Set B} (hU : IsOpen U)
    (hbox : ∀ z : I × B, (z.1 : ℝ) < t₁ → z.2 ∈ U → ∃ x ∈ T, s.proj x = z)
    {t₀ : I} (ht₀ : 0 < (t₀ : ℝ)) (ht₀₁ : (t₀ : ℝ) < t₁) {a₀ : W} (ha₀ : a₀ ∈ T)
    (c₀ : C(U, W)) (hc₀ : ∀ u, c₀ u ∈ T ∧ s.proj (c₀ u) = (t₀, (u : B)) ∧
      stabilizer G (c₀ u) = stabilizer G a₀)
    (hconj : ∀ a ∈ T, 0 < ((s.proj a).1 : ℝ) → ((s.proj a).1 : ℝ) < t₁ → (s.proj a).2 ∈ U →
      ∃ k ∈ stabilizer G w, stabilizer G a = stabilizer G (k • a₀)) :
    ∃ c : C({z : I × B // (z.1 : ℝ) < t₁ ∧ z.2 ∈ U}, W), ∀ z, c z ∈ T ∧ s.proj (c z) = z ∧
      ((z : I × B).1 ≠ 0 → stabilizer G (c z) = stabilizer G a₀) ∧
      ((z : I × B).1 = 0 → stabilizer G (c z) = stabilizer G w) := by
  have hKL := isFiniteDimRealLieGroup_stabilizer hG w
  have := compactSpace_stabilizer (G := G) w
  set R : Set (I × B) := {z | 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < t₁ ∧ z.2 ∈ U}
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (hU.preimage continuous_snd))
  have hR : R ⊆ s.proj '' T := fun z hz => hbox z hz.2.1 hz.2.2
  set Z := sliceOverBase s T R
  have hZT : (Z : Set W) ⊆ T := fun x hx => ((mem_sliceOverBase s).1 hx).1
  set κ := sliceOverBaseHomeomorph s hT hR
  set H'' : Subgroup (stabilizer G w) := (stabilizer G a₀).comap (stabilizer G w).subtype
  have hH''c : IsClosed (H'' : Set (stabilizer G w)) :=
    (isClosed_stabilizer_of_continuousSMul a₀).preimage continuous_subtype_val
  have hstabK : ∀ x : Z, stabilizer (stabilizer G w) x =
      (stabilizer G (x : W)).comap (stabilizer G w).subtype := fun x => by
    ext k
    exact Subtype.ext_iff
  have hY : HereditarilyParacompact R := hBp.subtype hRo
  have hmemZ : ∀ y : R, c₀ ⟨(y : I × B).2, y.2.2.2⟩ ∈ Z := fun y =>
    (mem_sliceOverBase s).2 ⟨(hc₀ _).1, by rw [(hc₀ _).2.1]; exact ⟨ht₀, ht₀₁, y.2.2.2⟩⟩
  let σ₀ : C(R, Z) := ⟨fun y => ⟨c₀ ⟨(y : I × B).2, y.2.2.2⟩, hmemZ y⟩,
    (c₀.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hσ₀ : ∀ y, stabilizer (stabilizer G w) (σ₀ y) = H'' := fun y => by
    rw [hstabK]
    exact congrArg _ (hc₀ _).2.2
  let lev : R × I → ℝ := fun p => (1 - (p.2 : ℝ)) * t₀ + p.2 * ((p.1 : I × B).1 : ℝ)
  have hlevc : Continuous lev :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_fst))))
  have hlevI : ∀ p, lev p ∈ Ioo 0 t₁ := fun p =>
    convexComb_mem_Ioo ⟨ht₀, ht₀₁⟩ ⟨p.1.2.1, p.1.2.2.1⟩ p.2
  have hlev : ∀ p : R × I, ((projIcc 0 1 zero_le_one (lev p), (p.1 : I × B).2) : I × B) ∈ R :=
    fun p => by
    refine ⟨?_, ?_, p.1.2.2.2⟩ <;>
      rw [coe_projIcc_unitInterval (hlevI p).1.le ((hlevI p).2.trans_le ht₁).le]
    exacts [(hlevI p).1, (hlevI p).2]
  let h : C(R × I, orbitRel.Quotient (stabilizer G w) Z) :=
    ⟨fun p => κ.symm ⟨_, hlev p⟩, κ.symm.continuous.comp (Continuous.subtype_mk
      ((continuous_projIcc.comp hlevc).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) _)⟩
  have hκ : ∀ x : Z, (κ (Quotient.mk _ x) : I × B) = s.proj x := fun x => rfl
  have h0 : ∀ y, h (y, 0) = Quotient.mk _ (σ₀ y) := fun y => by
    refine κ.symm_apply_eq.2 (Subtype.ext ?_)
    rw [hκ]
    change ((projIcc 0 1 zero_le_one ((1 - ((0 : I) : ℝ)) * t₀ + ((0 : I) : ℝ) * _),
      (y : I × B).2) : I × B) = s.proj (c₀ _)
    rw [(hc₀ _).2.1, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
  have htype : ∀ y t, orbitStructure (stabilizer G w) (h (y, t)) = OrbitType.mk H'' := by
    intro y t
    obtain ⟨x, hx⟩ := Quotient.exists_rep (h (y, t))
    rw [← hx, orbitStructure_mk]
    obtain ⟨hxT, hxR⟩ := (mem_sliceOverBase s).1 x.2
    obtain ⟨k, hk, hkx⟩ := hconj x hxT hxR.1 hxR.2.1 hxR.2.2
    have hx' : stabilizer G (((⟨k, hk⟩⁻¹ : stabilizer G w) • x : Z) : W) =
        stabilizer G a₀ := by
      change stabilizer G (k⁻¹ • (x : W)) = stabilizer G a₀
      rw [stabilizer_smul_eq_stabilizer_map_conj, hkx,
        ← stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul]
    rw [← orbitTypeOf_smul (g := (⟨k, hk⟩⁻¹ : stabilizer G w)) (x := x), orbitTypeOf, hstabK, hx']
  obtain ⟨cL, hcLmk, hcLstab, -⟩ := exists_section_lift hKL hH''c hY σ₀ hσ₀ h h0 htype
  set cK : R → W := fun y => (cL (y, 1) : W)
  have hcKc : Continuous cK :=
    continuous_subtype_val.comp (cL.continuous.comp (continuous_id.prodMk continuous_const))
  have hcKT : ∀ y, cK y ∈ T := fun y => hZT (cL (y, 1)).2
  have hcKproj : ∀ y, s.proj (cK y) = y := fun y => by
    have h1 := congrArg (fun q => (κ q : I × B)) (hcLmk y 1)
    simp only [h, ContinuousMap.coe_mk, κ.apply_symm_apply] at h1
    rw [hκ] at h1
    change s.proj (cL (y, 1) : W) = y
    rw [h1]
    simp only [lev, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, projIcc_val]
  have hcKstab : ∀ y, stabilizer G (cK y) = stabilizer G a₀ := fun y =>
    stabilizer_eq_of_comap_eq hT (hcKT y) ha₀ (by rw [← hstabK, hcLstab])
  have ht₁ : 0 < t₁ := ht₀.trans ht₀₁
  have hfix : ∀ u ∈ U, ∃ x ∈ T, s.proj x = (0, u) ∧ stabilizer G x = stabilizer G w := by
    intro u hu
    obtain ⟨x, hxT, hx⟩ := hbox (0, u) ht₁ hu
    refine ⟨x, hxT, hx, ?_⟩
    have htyp : OrbitType.mk (stabilizer G w) = OrbitType.mk (stabilizer G x) := by
      rw [← hK u, ← hx, ← s.orbitTypeOf_eq x]
      rfl
    obtain ⟨c, hc⟩ := orbitType_mk_eq_mk_iff.1 htyp
    exact (eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul x)
      (stabilizer_le_of_mem_slice hT hxT) hc).symm
  set D := {z : I × B // (z.1 : ℝ) < t₁ ∧ z.2 ∈ U}
  let cf : D → W := fun z => if hz : 0 < ((z : I × B).1 : ℝ) then cK ⟨z.1, hz, z.2.1, z.2.2⟩
    else (hfix _ z.2.2).choose
  have hzero : ∀ z : D, ¬ 0 < ((z : I × B).1 : ℝ) → (z : I × B) = (0, (z : I × B).2) :=
    fun z hz => Prod.ext (Subtype.ext (le_antisymm (not_lt.1 hz) (z : I × B).1.2.1)) rfl
  have hcfT : ∀ z, cf z ∈ T := fun z => by
    by_cases hz : 0 < ((z : I × B).1 : ℝ)
    · simp only [cf, dite_eq_left hz]; exact hcKT _
    · simp only [cf, dite_eq_right hz]; exact (hfix _ z.2.2).choose_spec.1
  have hcfproj : ∀ z, s.proj (cf z) = z := fun z => by
    by_cases hz : 0 < ((z : I × B).1 : ℝ)
    · simp only [cf, dite_eq_left hz]; exact hcKproj _
    · simp only [cf, dite_eq_right hz]
      rw [(hfix _ z.2.2).choose_spec.2.1, ← hzero z hz]
  have hcfc : Continuous cf := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : 0 < ((z : I × B).1 : ℝ)
    · set O : Set D := {z | 0 < ((z : I × B).1 : ℝ)}
      have hO : IsOpen O := isOpen_lt continuous_const
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      have hon : ContinuousOn cf O := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        have : O.domRestrict cf = fun z : O => cK ⟨(z : D).1, z.2, (z : D).2.1, (z : D).2.2⟩ :=
          funext fun z => dite_eq_left z.2
        rw [this]
        exact hcKc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      exact hon.continuousAt (hO.mem_nhds hz)
    · let f : D → T := fun z => ⟨cf z, hcfT z⟩
      have hf : ContinuousAt (fun z => Quotient.mk (orbitRel (stabilizer G w) T) (f z)) z := by
        rw [(isInducing_proj_slice s hT).continuousAt_iff]
        have : (s.homeo ∘ orbitQuotientMap (stabilizer G w) T) ∘
            (fun z => Quotient.mk (orbitRel (stabilizer G w) T) (f z)) = Subtype.val :=
          funext fun z => hcfproj z
        rw [this]
        exact continuous_subtype_val.continuousAt
      have hfz : f z ∈ fixedPoints (stabilizer G w) T := fun k => by
        refine Subtype.ext ?_
        change (k : G) • cf z = cf z
        have hk : (k : G) ∈ stabilizer G (cf z) := by
          simp only [cf, dite_eq_right hz]
          rw [(hfix _ z.2.2).choose_spec.2.2]
          exact k.2
        exact hk
      exact continuous_subtype_val.continuousAt.comp (continuousAt_of_mem_fixedPoints hf hfz)
  refine ⟨⟨cf, hcfc⟩, fun z => ⟨hcfT z, hcfproj z, fun hz => ?_, fun hz => ?_⟩⟩
  · have hz' : 0 < ((z : I × B).1 : ℝ) :=
      lt_of_le_of_ne (z : I × B).1.2.1 fun h => hz (Subtype.ext h.symm)
    change stabilizer G (cf z) = _
    simp only [cf, dite_eq_left hz']
    exact hcKstab _
  · have hz' : ¬ 0 < ((z : I × B).1 : ℝ) := by rw [hz]; exact lt_irrefl _
    change stabilizer G (cf z) = _
    simp only [cf, dite_eq_right hz']
    exact (hfix _ z.2.2).choose_spec.2.2

end Slice

/-! ### The cross sections -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  {B : Type*} [TopologicalSpace B] [T2Space B] {ω : I × B → OrbitType G} (s : SpaceOver ω W)

/-- **Local cross sections for the tube theorem** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.4.2 (p. 243)). Let `G` be a compact Lie group and `W` a
Hausdorff `G`-space over `I × B`, `I × B` hereditarily paracompact, whose orbits over `0 × B` have
type `G/K` and whose other orbits have type `G/H`. Then `K` is closed, and near every point `b` of
`B` there are cross sections `I × U → W` whose isotropy groups are `K` over `0 × U` and a closed
subgroup `H' ⊆ K` of type `G/H` over `(0, 1] × U`. -/
theorem exists_hasCylinderSectionsAt (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hBp : HereditarilyParacompact (I × B)) {H K : Subgroup G}
    (hK : ∀ u, ω (0, u) = OrbitType.mk K) (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H)
    (b : B) :
    IsClosed (K : Set G) ∧ ∃ H' : Subgroup G, H' ≤ K ∧ IsClosed (H' : Set G) ∧
      OrbitType.mk H' = OrbitType.mk H ∧ HasCylinderSectionsAt s H' K b := by
  have : ParacompactSpace (I × B) := hBp.paracompactSpace
  have : ParacompactSpace (orbitRel.Quotient G W) := s.homeo.isClosedEmbedding.paracompactSpace
  have : CompletelyRegularSpace W := completelyRegularSpace_of_orbitRel_quotient (G := G)
  obtain ⟨w₀, hw₀⟩ := Quotient.exists_rep (s.homeo.symm (0, b))
  have hw₀p : s.proj w₀ = (0, b) := by
    change s.homeo (Quotient.mk _ w₀) = _
    rw [hw₀, Homeomorph.apply_symm_apply]
  have htyp : OrbitType.mk (stabilizer G w₀) = OrbitType.mk K := by
    rw [← orbitTypeOf, s.orbitTypeOf_eq, hw₀p, hK]
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 htyp
  obtain ⟨w, rfl⟩ : ∃ w, w = a • w₀ := ⟨_, rfl⟩
  have hwp : s.proj (a • w₀) = (0, b) := by rw [s.proj_smul, hw₀p]
  have hw : stabilizer G (a • w₀) = K := by rw [stabilizer_smul_eq_stabilizer_map_conj, ha]
  subst hw
  refine ⟨isClosed_stabilizer_of_continuousSMul _, ?_⟩
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG (a • w₀)
  set T := subMulActionOfSMulSubset (stabilizer G (a • w₀)) S hS.2.1.subset
  have hT : IsSlice G (a • w₀) (T : Set W) := hS
  -- a box `[0, t₁) × U₁` of points over `T`
  have hO := (isOpenMap_proj_slice s hT).isOpen_range
  have h0b : ((0, b) : I × B) ∈ range (fun x : T => s.proj (x : W)) := ⟨⟨_, hT.mem⟩, hwp⟩
  obtain ⟨u₁, hu₁, v₁, hv₁, huv⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds h0b)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu₁
  obtain ⟨U₁, hU₁v, hU₁o, hbU₁⟩ := mem_nhds_iff.1 hv₁
  set t₁ := min ε 1
  have hbox : ∀ z : I × B, (z.1 : ℝ) < t₁ → z.2 ∈ U₁ → ∃ x ∈ T, s.proj x = z := by
    intro z hz1 hz2
    have hz1' : z.1 ∈ Metric.ball (0 : I) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg z.1.2.1]
      exact hz1.trans_le (min_le_left _ _)
    obtain ⟨x, hx⟩ := huv ⟨hball hz1', hU₁v hz2⟩
    exact ⟨x, x.2, hx⟩
  have ht₁ : 0 < t₁ := lt_min hε one_pos
  have ht₁1 : t₁ ≤ 1 := min_le_right _ _
  set t₀ : I := projIcc 0 1 zero_le_one (t₁ / 2)
  have ht₀ : (t₀ : ℝ) = t₁ / 2 := coe_projIcc_unitInterval (by positivity) (by linarith)
  have ht₀0 : 0 < (t₀ : ℝ) := by rw [ht₀]; positivity
  have ht₀1 : (t₀ : ℝ) < t₁ := by rw [ht₀]; linarith
  have ht₀1' : (t₀ : ℝ) < 1 := ht₀1.trans_le ht₁1
  have ht₀ne : t₀ ≠ 0 := unitInterval_ne_zero_of_pos ht₀0
  obtain ⟨a₀, ha₀T, ha₀p⟩ := hbox (t₀, b) ht₀1 hbU₁
  have hHa₀ : OrbitType.mk (stabilizer G a₀) = OrbitType.mk H := by
    rw [← orbitTypeOf, s.orbitTypeOf_eq, ha₀p, hH _ ht₀ne]
  -- constant `K`-orbit types, a cross section over `t₀ × U₃`, and over `[0, t₁) × U₃`
  obtain ⟨U₂, hU₂o, hbU₂, hU₂U₁, hconj₂⟩ := exists_nhds_forall_stabilizer_eq_smul s hG hH hT
    ht₁1 hU₁o hbox ha₀T (by rw [ha₀p]; exact ht₀0) (by rw [ha₀p]; exact ht₀1)
    (by rw [ha₀p]; exact hbU₁)
  obtain ⟨U₃, hU₃o, hbU₃, hU₃U₂, c₀, hc₀⟩ := exists_levelSection s hG hT hU₂o
    (fun z h1 h2 => hbox z h1 (hU₂U₁ h2)) ha₀T (by rw [ha₀p]; exact ht₀0)
    (by rw [ha₀p]; exact ht₀1) hbU₂ hconj₂
  simp only [ha₀p] at hbU₃ hc₀
  obtain ⟨c₁, hc₁⟩ := exists_sliceSection s hG hBp hK hT ht₁1 hU₃o
    (fun z h1 h2 => hbox z h1 (hU₂U₁ (hU₃U₂ h2))) ht₀0 ht₀1 ha₀T c₀ hc₀
    (fun a ha h1 h2 h3 => hconj₂ a ha h1 h2 (hU₃U₂ h3))
  -- the covering homotopy theorem for `G` over `[t₀, 1] × U₃`
  set R : Set (I × B) := {z | 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < t₁ ∧ z.2 ∈ U₃}
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (hU₃o.preimage continuous_snd))
  have hY : HereditarilyParacompact R := hBp.subtype hRo
  let σG : C(R, W) := c₁.comp ⟨fun y => ⟨(t₀, (y : I × B).2), ht₀1, y.2.2.2⟩,
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hσG : ∀ y, stabilizer G (σG y) = stabilizer G a₀ := fun y => (hc₁ _).2.2.1 ht₀ne
  let levG : I → ℝ := fun r => (t₀ : ℝ) + r * (1 - t₀)
  have hlevG0 : ∀ r, 0 < levG r := fun r => by
    have := mul_nonneg r.2.1 (sub_nonneg.2 ht₀1'.le)
    simp only [levG]
    linarith
  have hlevG1 : ∀ r, levG r ≤ 1 := fun r => by
    have := mul_le_of_le_one_left (sub_nonneg.2 ht₀1'.le) r.2.2
    simp only [levG]
    linarith
  let hGh : C(R × I, orbitRel.Quotient G W) :=
    ⟨fun p => s.homeo.symm (projIcc 0 1 zero_le_one (levG p.2), (p.1 : I × B).2),
      s.homeo.symm.continuous.comp ((continuous_projIcc.comp (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))⟩
  have hGh0 : ∀ y, hGh (y, 0) = Quotient.mk _ (σG y) := fun y => by
    change s.homeo.symm _ = _
    rw [Homeomorph.symm_apply_eq]
    change _ = s.proj (c₁ ⟨(t₀, (y : I × B).2), ht₀1, y.2.2.2⟩)
    rw [(hc₁ _).2.1]
    simp only [levG, Set.Icc.coe_zero, zero_mul, add_zero, projIcc_val]
  have hGtype : ∀ y r, orbitStructure G (hGh (y, r)) = OrbitType.mk (stabilizer G a₀) := by
    intro y r
    have h1 := s.orbitStructure_homeo
      (s.homeo.symm (projIcc 0 1 zero_le_one (levG r), (y : I × B).2))
    rw [Homeomorph.apply_symm_apply] at h1
    change orbitStructure G (s.homeo.symm _) = _
    rw [← h1, hH _ (unitInterval_ne_zero_of_pos (by
      rw [coe_projIcc_unitInterval (hlevG0 r).le (hlevG1 r)]; exact hlevG0 r)), hHa₀]
  obtain ⟨cG, hcGmk, hcGstab, hcG0⟩ := exists_section_lift hG
    (isClosed_stabilizer_of_continuousSMul a₀) hY σG hσG hGh hGh0 hGtype
  have hcGproj : ∀ y r, s.proj (cG (y, r)) =
      (projIcc 0 1 zero_le_one (levG r), (y : I × B).2) := fun y r => by
    change s.homeo (Quotient.mk _ (cG (y, r))) = _
    rw [hcGmk]
    exact s.homeo.apply_symm_apply _
  -- gluing at level `t₀`
  have hU₃R : ∀ u : U₃, ((t₀, (u : B)) : I × B) ∈ R := fun u => ⟨ht₀0, ht₀1, u.2⟩
  have hmin : ∀ p : I × U₃, ((projIcc 0 1 zero_le_one (min (p.1 : ℝ) t₀) : I) : ℝ) =
      min (p.1 : ℝ) t₀ := fun p =>
    coe_projIcc_unitInterval (le_min p.1.2.1 ht₀0.le) ((min_le_right _ _).trans ht₀1'.le)
  have hmem₁ : ∀ p : I × U₃, ((projIcc 0 1 zero_le_one (min (p.1 : ℝ) t₀) : I) : ℝ) < t₁ ∧
      (p.2 : B) ∈ U₃ := fun p => ⟨by rw [hmin]; exact (min_le_right _ _).trans_lt ht₀1, p.2.2⟩
  let f₁ : I × U₃ → W := fun p => c₁ ⟨(projIcc 0 1 zero_le_one (min (p.1 : ℝ) t₀), p.2), hmem₁ p⟩
  let f₂ : I × U₃ → W := fun p => cG (⟨(t₀, p.2), hU₃R p.2⟩,
    projIcc 0 1 zero_le_one (((p.1 : ℝ) - t₀) / (1 - t₀)))
  have hf₁ : Continuous f₁ := c₁.continuous.comp (Continuous.subtype_mk ((continuous_projIcc.comp
    ((continuous_subtype_val.comp continuous_fst).min continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd)) _)
  have hf₂ : Continuous f₂ := cG.continuous.comp ((Continuous.subtype_mk (continuous_const.prodMk
    (continuous_subtype_val.comp continuous_snd)) _).prodMk (continuous_projIcc.comp
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _)))
  have hf₁₂ : ∀ p : I × U₃, (p.1 : ℝ) = t₀ → f₁ p = f₂ p := fun p hp => by
    have h1 : projIcc 0 1 zero_le_one (min (p.1 : ℝ) t₀) = t₀ :=
      Subtype.ext (by rw [hmin p, hp, min_self])
    have h2 : projIcc (0 : ℝ) 1 zero_le_one (((p.1 : ℝ) - t₀) / (1 - t₀)) = 0 :=
      projIcc_of_le_left _ (by rw [hp, sub_self, zero_div])
    simp only [f₁, f₂, h2, hcG0]
    exact congrArg c₁ (Subtype.ext (Prod.ext h1 rfl))
  refine ⟨stabilizer G a₀, stabilizer_le_of_mem_slice hT ha₀T,
    isClosed_stabilizer_of_continuousSMul a₀, hHa₀, U₃, hU₃o, hbU₃,
    ⟨fun p => if (p.1 : ℝ) ≤ t₀ then f₁ p else f₂ p,
      Continuous.if_le hf₁ hf₂ (continuous_subtype_val.comp continuous_fst) continuous_const
        hf₁₂⟩, fun z => ?_, fun z hz => ?_, fun u => ?_⟩
  · change s.proj (if (z.1 : ℝ) ≤ t₀ then f₁ z else f₂ z) = _
    split_ifs with h
    · rw [(hc₁ _).2.1]
      exact Prod.ext (Subtype.ext (by rw [hmin z, min_eq_left h])) rfl
    · rw [hcGproj]
      refine Prod.ext (Subtype.ext ?_) rfl
      have h0 : 0 ≤ ((z.1 : ℝ) - t₀) / (1 - t₀) :=
        div_nonneg (by linarith [not_le.1 h]) (by linarith)
      have h1 : ((z.1 : ℝ) - t₀) / (1 - t₀) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith [z.1.2.2])
      have hv : levG (projIcc 0 1 zero_le_one (((z.1 : ℝ) - t₀) / (1 - t₀))) = z.1 := by
        simp only [levG]
        rw [coe_projIcc_unitInterval h0 h1]
        field_simp
        ring
      rw [hv, projIcc_val]
  · change stabilizer G (if (z.1 : ℝ) ≤ t₀ then f₁ z else f₂ z) = _
    split_ifs with h
    · refine (hc₁ _).2.2.1 (unitInterval_ne_zero_of_pos ?_)
      rw [hmin]
      exact lt_min (lt_of_le_of_ne z.1.2.1 fun h' => hz (Subtype.ext h'.symm)) ht₀0
    · exact hcGstab _ _
  · change stabilizer G (if ((0 : I) : ℝ) ≤ t₀ then f₁ (0, u) else f₂ (0, u)) = _
    rw [ite_eq_left (show ((0 : I) : ℝ) ≤ t₀ from ht₀0.le)]
    refine (hc₁ _).2.2.2 (Subtype.ext ?_)
    change (((projIcc 0 1 zero_le_one (min ((0 : I) : ℝ) t₀)) : I) : ℝ) = 0
    rw [hmin (0, u)]
    exact min_eq_left ht₀0.le

/-- **One subgroup for the cross sections** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.4.2 (p. 243)). Let `G` be a compact Lie group and `W` a Hausdorff
`G`-space over `I × B`, `B` connected and `I × B` hereditarily paracompact, whose orbits over
`0 × B` have type `G/K` and whose other orbits have type `G/H`. Then `K` is closed and there is a
closed subgroup `H' ⊆ K` of type `G/H` such that near every point of `B` there are cross sections
`I × U → W` with isotropy groups `K` over `0 × U` and `H'` over `(0, 1] × U`. -/
theorem exists_hasCylinderSections [ConnectedSpace B]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hBp : HereditarilyParacompact (I × B))
    {H K : Subgroup G} (hK : ∀ u, ω (0, u) = OrbitType.mk K)
    (hH : ∀ z : I × B, z.1 ≠ 0 → ω z = OrbitType.mk H) :
    IsClosed (K : Set G) ∧ ∃ H' : Subgroup G, H' ≤ K ∧ IsClosed (H' : Set G) ∧
      OrbitType.mk H' = OrbitType.mk H ∧ HasCylinderSections H' K s := by
  obtain ⟨hKc, H', hH'K, hH'c, hH'H, h₀⟩ :=
    exists_hasCylinderSectionsAt s hG hBp hK hH (Classical.arbitrary B)
  refine ⟨hKc, H', hH'K, hH'c, hH'H,
    hasCylinderSections_of_preconnectedSpace s hG hH'K hH'c hKc (fun b => ?_) h₀⟩
  obtain ⟨-, H'', h1, h2, -, h3⟩ := exists_hasCylinderSectionsAt s hG hBp hK hH b
  exact ⟨H'', h1, h2, h3⟩

end Main

end TopComb
