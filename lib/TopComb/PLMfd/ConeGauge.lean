module

public import TopComb.PLMfd.Cone
public import TopComb.PLMfd.Polyhedron
public import TopComb.RegNbhd.SimplexCoord
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# The gauge of a cone

For a compact polyhedron `L` and a cone-injective apex `a`, every point of `coneSet a L` is
`t • y + (1 - t) • a` with a unique height `t`. This file shows the height is PL on the cone
(`TopComb.MW.isPLOn_coneGauge`). It is used in C4 to build a neighbourhood function of a point
whose small sublevel sets are rescaled copies of a given cone neighbourhood.

## Main results

* `TopComb.IsConeInjective.notMem_affineSpan`: the apex is off the affine span of every simplex of
  the base.
* `TopComb.coneGauge_eq`: the gauge reads the cone parameter.
* `TopComb.isPiecewiseAffineOn_coneGauge`: the gauge is piecewise affine on the cone.
-/

noncomputable section

open Set Geometry TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The apex is off the affine span of every simplex of the base** of an injective cone. -/
theorem IsConeInjective.notMem_affineSpan {a : E} {S : Set E} (hi : IsConeInjective a S)
    {σ : Finset E} (hσ : AffineIndependent ℝ ((↑) : σ → E)) (hne : σ.Nonempty)
    (hσS : convexHull ℝ (σ : Set E) ⊆ S) : a ∉ affineSpan ℝ (σ : Set E) := by
  intro ha
  classical
  set k := σ.card
  have hk : (0 : ℝ) < k := by exact_mod_cast hne.card_pos
  -- the centroid, with all coordinates `1 / k`
  let w : σ → ℝ := fun _ => 1 / k
  have hw1 : ∑ j, w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
    rfl
  obtain ⟨y₀, hy₀def⟩ : ∃ y, y = Finset.univ.affineCombination ℝ ((↑) : σ → E) w := ⟨_, rfl⟩
  have hc₀ : ∀ i, simplexCoord hσ i y₀ = 1 / k := fun i => by
    rw [hy₀def]
    exact simplexCoord_affineCombination hσ w hw1 i
  have hy₀span : y₀ ∈ affineSpan ℝ (σ : Set E) := by
    have := affineCombination_mem_affineSpan (s := Finset.univ) hw1 ((↑) : σ → E)
    rwa [range_coe_finset σ, ← hy₀def] at this
  have hy₀ : y₀ ∈ S :=
    hσS ((mem_convexHull_iff_simplexCoord hσ).2 ⟨hy₀span, fun i => by rw [hc₀]; positivity⟩)
  -- push `y₀` slightly away from `a`
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, |simplexCoord hσ i a| := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / (k * (B + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨y₁, hy₁def⟩ : ∃ y, y = AffineMap.lineMap a y₀ (1 + η) := ⟨_, rfl⟩
  have hc₁ : ∀ i, 0 ≤ simplexCoord hσ i y₁ := fun i => by
    rw [hy₁def, simplexCoord_lineMap, hc₀]
    have hai : simplexCoord hσ i a ≤ B := hBdef ▸
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |simplexCoord hσ j a|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hηB : η * B < 1 / k := by
      rw [hηdef, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) hk]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hai hη.le
    have h2 : 0 ≤ η * (1 / k) := by positivity
    have : simplexCoord hσ i a + (1 + η) * (1 / k - simplexCoord hσ i a) =
        1 / k + η * (1 / k) - η * simplexCoord hσ i a := by ring
    rw [this]
    linarith
  have hy₁span : y₁ ∈ affineSpan ℝ (σ : Set E) := hy₁def ▸ AffineMap.lineMap_mem _ ha hy₀span
  have hy₁ : y₁ ∈ S := hσS ((mem_convexHull_iff_simplexCoord hσ).2 ⟨hy₁span, hc₁⟩)
  -- two representations of `y₀`
  have hrep : (1 : ℝ) • y₀ + ((1 : ℝ) - 1) • a =
      (1 / (1 + η)) • y₁ + (1 - 1 / (1 + η)) • a := by
    rw [hy₁def, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have : (1 + η) ≠ 0 := by positivity
    match_scalars <;> field_simp
    ring
  rcases hi y₀ hy₀ y₁ hy₁ 1 ⟨zero_le_one, le_rfl⟩ (1 / (1 + η))
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩ hrep with ⟨h, -⟩ | ⟨h, -⟩
  · exact one_ne_zero h
  · rw [eq_div_iff (by positivity), one_mul] at h
    linarith

/-- The **gauge** of the cone `coneSet a L`: the cone parameter of a point (and `0` off the
cone). -/
def coneGauge (a : E) (L : Set E) (z : E) : ℝ :=
  open Classical in
  if h : ∃ y ∈ L, ∃ t ∈ Icc (0 : ℝ) 1, z = t • y + (1 - t) • a then h.choose_spec.2.choose else 0

/-- **The gauge reads the cone parameter.** -/
theorem coneGauge_eq {a : E} {L : Set E} (hi : IsConeInjective a L) {y : E}
    (hy : y ∈ L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : coneGauge a L (t • y + (1 - t) • a) = t := by
  have h : ∃ y' ∈ L, ∃ t' ∈ Icc (0 : ℝ) 1, t • y + (1 - t) • a = t' • y' + (1 - t') • a :=
    ⟨y, hy, t, ht, rfl⟩
  unfold coneGauge
  split_ifs
  obtain ⟨ht', heq⟩ := h.choose_spec.2.choose_spec
  rcases hi y hy _ h.choose_spec.1 t ht _ ht' heq with ⟨h0, h0'⟩ | ⟨htt, -⟩
  · exact h0'.trans h0.symm
  · exact htt.symm

/-- The cone on the simplex of `σ` is the simplex of `insert a σ`. -/
theorem convexHull_insert_eq_coneSet [DecidableEq E] {a : E} {σ : Finset E} (hne : σ.Nonempty) :
    convexHull ℝ ((insert a σ : Finset E) : Set E) = coneSet a (convexHull ℝ (σ : Set E)) := by
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hne)]
  ext z
  constructor
  · intro hz
    obtain ⟨_, rfl, y, hy, θ, μ, hθ, hμ, hθμ, rfl⟩ := mem_convexJoin.1 hz
    exact ⟨y, hy, μ, ⟨hμ, by linarith⟩, by rw [show θ = 1 - μ by linarith]; module⟩
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    exact mem_convexJoin.2 ⟨a, rfl, y, hy, 1 - t, t, sub_nonneg.2 ht1, ht0, by ring,
      by module⟩

variable [FiniteDimensional ℝ E]

/-- **The gauge is piecewise affine on the cone** over a compact polyhedron. -/
theorem isPiecewiseAffineOn_coneGauge {a : E} {L : Set E} (hL : IsCompactPolyhedron L)
    (ha : a ∉ L) (hi : IsConeInjective a L) :
    IsPiecewiseAffineOn (coneGauge a L) (coneSet a L) := by
  classical
  obtain ⟨K, hKf, hK⟩ := hL
  have : Finite K.faces := hKf.to_subtype
  have hσL : ∀ σ : K.faces, convexHull ℝ ((σ : Finset E) : Set E) ⊆ L := fun σ =>
    hK ▸ K.convexHull_subset_space σ.2
  have hne : ∀ σ : K.faces, (σ : Finset E).Nonempty := fun σ => K.nonempty_of_mem_faces σ.2
  have hind : ∀ σ : K.faces, AffineIndependent ℝ
      ((↑) : ((insert a (σ : Finset E) : Finset E) : Set E) → E) := fun σ => by
    have h1 := K.indep σ.2
    have h2 := hi.notMem_affineSpan h1 (hne σ) (hσL σ)
    rw [Finset.coe_insert]
    exact AffineIndepOn.id_insert (k := ℝ) h1 h2
  -- the affine pieces: `1 −` the barycentric coordinate of `a`
  let A : K.faces → (E →ᴬ[ℝ] ℝ) := fun σ =>
    ContinuousAffineMap.const ℝ E 1 - simplexCoord (hind σ) ⟨a, Finset.mem_insert_self _ _⟩
  refine isPiecewiseAffineOn_of_finite (C := fun σ : K.faces =>
    convexHull ℝ ((insert a (σ : Finset E) : Finset E) : Set E)) (A := A)
    (fun σ => (hind σ).isConvexPolyhedron_convexHull) ?_ ?_
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    rw [← hK] at hy
    obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
    refine mem_iUnion.2 ⟨⟨σ, hσ⟩, ?_⟩
    rw [convexHull_insert_eq_coneSet (K.nonempty_of_mem_faces hσ)]
    exact ⟨y, hyσ, t, ht, rfl⟩
  · rintro σ z ⟨⟨y, hy, t, ht, rfl⟩, hzσ⟩
    rw [convexHull_insert_eq_coneSet (hne σ)] at hzσ
    obtain ⟨y', hy', t', ht', heq⟩ := hzσ
    have hy'L := hσL σ hy'
    rw [heq, coneGauge_eq hi hy'L ht']
    -- the coordinate of `a` at `t' • y' + (1 - t') • a` is `1 - t'`
    have hca : simplexCoord (hind σ) ⟨a, Finset.mem_insert_self _ _⟩ y' = 0 :=
      simplexCoord_eq_zero_of_mem_affineSpan (hind σ) (Finset.subset_insert a _)
        (convexHull_subset_affineSpan _ hy') (fun h => ha (hσL σ (subset_convexHull ℝ _ h)))
    have hcomb : t' • y' + (1 - t') • a = AffineMap.lineMap a y' t' := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    simp only [A, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, hcomb, simplexCoord_lineMap, hca]
    rw [show simplexCoord (hind σ) ⟨a, Finset.mem_insert_self _ _⟩ a = 1 from
      simplexCoord_self (hind σ) ⟨a, Finset.mem_insert_self _ _⟩]
    ring

/-- The cone on a compact polyhedron is a compact polyhedron. -/
theorem isCompactPolyhedron_coneSet {a : E} {L : Set E} (hL : IsCompactPolyhedron L) :
    IsCompactPolyhedron (coneSet a L) := by
  classical
  obtain ⟨K, hKf, hK⟩ := hL
  have : Finite K.faces := hKf.to_subtype
  have heq : coneSet a L =
      ⋃ σ : K.faces, convexHull ℝ ((insert a (σ : Finset E) : Finset E) : Set E) := by
    ext z
    constructor
    · rintro ⟨y, hy, t, ht, rfl⟩
      rw [← hK] at hy
      obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
      refine mem_iUnion.2 ⟨⟨σ, hσ⟩, ?_⟩
      rw [convexHull_insert_eq_coneSet (K.nonempty_of_mem_faces hσ)]
      exact ⟨y, hyσ, t, ht, rfl⟩
    · intro hz
      obtain ⟨σ, hzσ⟩ := mem_iUnion.1 hz
      rw [convexHull_insert_eq_coneSet (K.nonempty_of_mem_faces σ.2)] at hzσ
      obtain ⟨y, hy, t, ht, rfl⟩ := hzσ
      exact ⟨y, hK ▸ K.convexHull_subset_space σ.2 hy, t, ht, rfl⟩
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun σ => isCompactPolyhedron_convexHull_finset _

/-- **Conical extension over a compact polyhedral base.** A PL homeomorphism `φ : S ≅ S'` from a
compact polyhedron extends radially to a PL homeomorphism of cones from cone-injective apexes,
`t • y + (1 - t) • a ↦ t • φ y + (1 - t) • a'`. Unlike `PLEquiv.exists_coneExtension`, `S` need
not be a sphere. -/
theorem PLEquiv.exists_coneExtension_of_isCompactPolyhedron {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Set E} {S' : Set F}
    (hS : IsCompactPolyhedron S) (φ : PLEquiv S S') {a : E} {a' : F} (haS : a ∉ S)
    (ha : IsConeInjective a S) (ha' : IsConeInjective a' S') :
    ∃ Φ : PLEquiv (coneSet a S) (coneSet a' S'), ∀ y (hy : y ∈ S), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ hx : t • y + (1 - t) • a ∈ coneSet a S,
        (Φ.toHomeomorph ⟨_, hx⟩ : F) = t • (φ.toHomeomorph ⟨y, hy⟩ : F) + (1 - t) • a' := by
  classical
  obtain ⟨f, -, hf, -, hfe, -⟩ := φ.exists_maps
  have hfS : ∀ y ∈ S, f y ∈ S' := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact Subtype.coe_prop _
  have hfinj : InjOn f S := fun y hy y' hy' hyy => by
    rw [hfe ⟨y, hy⟩, hfe ⟨y', hy'⟩] at hyy
    exact congrArg Subtype.val (φ.toHomeomorph.injective (Subtype.ext hyy))
  have hfsurj : ∀ x ∈ S', ∃ y ∈ S, f y = x := fun x hx =>
    ⟨_, (φ.toHomeomorph.symm ⟨x, hx⟩).2, by rw [hfe]; simp⟩
  set base := (fun y => y - a) '' S
  have hbase : IsCompact base := hS.isCompact.image (continuous_id.sub continuous_const)
  let f' : E → F := fun w => f (w + a)
  have hf' : TauCeti.IsPLOn f' base := by
    let T : E →ᴬ[ℝ] E :=
      (ContinuousLinearMap.id ℝ _).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ a
    refine (hf.comp (isPLOn_continuousAffineMap T base) ?_).congr fun w _ => rfl
    rintro _ ⟨y, hy, rfl⟩
    simpa [T] using hy
  let ψ : E → E × ℝ := fun z => (z - a, coneGauge a S z)
  let Φ : E → F := fun z => coneToJoin a' (coneMap ℝ f' (ψ z))
  have hΦ : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, Φ (t • y + (1 - t) • a) = t • f y + (1 - t) • a' := by
    intro y hy t ht
    have h1 : ψ (t • y + (1 - t) • a) = (t • (y - a), t) :=
      Prod.ext (by simp only [ψ]; module) (coneGauge_eq ha hy ht)
    simp only [Φ, h1, coneMap_smul, coneToJoin_apply, f', sub_add_cancel]
    rw [sub_smul, one_smul]
    abel
  have hψ : TauCeti.IsPLOn ψ (coneSet a S) := by
    let T : E →ᴬ[ℝ] E :=
      (ContinuousLinearMap.id ℝ E).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ a
    have h1 : TauCeti.IsPLOn (fun z => z - a) (coneSet a S) :=
      (isPLOn_continuousAffineMap T _).congr fun z _ => by simp [T]
    exact h1.prodMk (isPiecewiseAffineOn_coneGauge hS haS ha).isPLOn
  have hmaps : MapsTo ψ (coneSet a S) (base.cone ℝ) := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    have h1 : ψ (t • y + (1 - t) • a) = (t • (y - a), t) :=
      Prod.ext (by simp only [ψ]; module) (coneGauge_eq ha hy ht)
    rw [h1]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [zero_smul]
      exact Set.zero_mem_cone (𝕜 := ℝ) base
    · exact (Set.smul_mem_cone_iff (s := base) (y - a) ht0).2 (Set.mem_image_of_mem _ hy)
  have h2 : TauCeti.IsPLOn (coneMap ℝ f' ∘ ψ) (coneSet a S) :=
    (hf'.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hbase).coneMap.isPLOn.comp hψ
      hmaps
  have hΦpl : TauCeti.IsPLOn Φ (coneSet a S) :=
    (isPLOn_continuousAffineMap (coneToJoin a') univ).comp h2 (mapsTo_univ _ _)
  have hinj : InjOn Φ (coneSet a S) := by
    rintro _ ⟨y, hy, t, ht, rfl⟩ _ ⟨y', hy', t', ht', rfl⟩ hzz
    rw [hΦ y hy t ht, hΦ y' hy' t' ht'] at hzz
    rcases ha' _ (hfS y hy) _ (hfS y' hy') t ht t' ht' hzz with ⟨rfl, rfl⟩ | ⟨rfl, hyy⟩
    · simp
    · rw [hfinj hy hy' hyy]
  have himage : Φ '' coneSet a S = coneSet a' S' := by
    ext x
    constructor
    · rintro ⟨z, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨f y, hfS y hy, t, ht, hΦ y hy t ht⟩
    · rintro ⟨w, hw, t, ht, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hfsurj w hw
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hΦ y hy t ht⟩
  refine ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_coneSet hS) hΦpl hinj himage,
    fun y hy t ht hx => ?_⟩
  rw [PLEquiv.ofInjOn'_apply, ← hfe ⟨y, hy⟩]
  exact hΦ y hy t ht

end TopComb
