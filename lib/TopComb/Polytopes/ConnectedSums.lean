module

public import TopComb.Convex.ProjectiveSubspace
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.FacetGluing
public import TopComb.Polytopes.ProjectiveEquivalence
public import TopComb.Polytopes.SimpleVertices

/-!
# Connected sums of polytopes

Let `F` be a facet of the polytope `P`, and let `G` be a facet of a polytope `Q` that is
projectively equivalent to `F`. Then a projective transformation moves `Q` to a polytope that fits
together with `P` along `F`, and the union of the two polytopes is a **connected sum**.

* `TopComb.Polytopes.exists_isFacetGluing`: **every projective equivalence of `G` and `F` extends to
  an admissible projective transformation of `Q` whose image fits together with `P` along `F`.**
* `TopComb.Polytopes.exists_isFacetGluing_of_isSimplex`: two polytopes of the same dimension can be
  joined along facets that are simplices.
* `TopComb.Polytopes.IsConnectedSum P F Q v S`: the connected sum at a facet `F` of `P` and a vertex
  `v` of `Q`, that is cut off before the polytopes are joined.
* `TopComb.Polytopes.exists_isConnectedSum`: it exists if `F` is a simplex and `v` is simple.
* `TopComb.Polytopes.IsConnectedSum.fVector_add`: **its f-vector** is the sum of the two f-vectors,
  minus one for the vertex and minus one for the facet.

In the homogeneous coordinates of `E × ℝ` the transformation is `T + s • λ ⊗ (p, 1)`, where `T`
is the given map, `λ ≥ 0` is a linear form that defines the facet `G` of `Q`, the point `p` is
beyond the facet `F` of `P`, and `s` is a large number.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 8.41.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q G : Set E}

/-- Let `b ≥ 0` on the polytope `Q`, and let `a ≥ 0` at the points where `b` is zero. Then
`a + K b ≥ 0` on `Q` for some `K`. -/
theorem exists_forall_add_mul_nonneg (hQ : IsPolytope Q) (a b : E →ᵃ[ℝ] ℝ)
    (hb : ∀ x ∈ Q, 0 ≤ b x) (ha : ∀ x ∈ Q, b x = 0 → 0 ≤ a x) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Q, 0 ≤ a x + K * b x := by
  obtain ⟨S, hS⟩ := id hQ
  have hSQ : ∀ x ∈ S, x ∈ Q := fun x hx => hS ▸ subset_convexHull ℝ _ hx
  refine ⟨∑ x ∈ S, |a x| / b x, Finset.sum_nonneg fun x hx =>
    div_nonneg (abs_nonneg _) (hb x (hSQ x hx)), fun x hx => ?_⟩
  set K := ∑ x ∈ S, |a x| / b x with hK
  have h1 : Convex ℝ {x | 0 ≤ (a + K • b) x} :=
    (convex_Ici (0 : ℝ)).affine_preimage (a + K • b)
  have h2 : Q ⊆ {x | 0 ≤ (a + K • b) x} := by
    rw [← hS]
    refine convexHull_min (fun y hy => ?_) h1
    change 0 ≤ a y + K * b y
    rcases (hb y (hSQ y hy)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, add_zero]
      exact ha y (hSQ y hy) h0.symm
    · have h3 : |a y| / b y ≤ K := Finset.single_le_sum (f := fun x => |a x| / b x)
        (fun x hx => div_nonneg (abs_nonneg _) (hb x (hSQ x hx))) hy
      rw [div_le_iff₀ h0] at h3
      linarith [neg_abs_le (a y)]
  exact h2 hx

/-- For a point `y` of `Q` outside the facet `G`, the space spanned by `Q × {1}` is spanned by
`(y, 1)` and `G × {1}`. -/
theorem exists_eq_smul_add_of_mem_span (hG : IsFacet Q G) {y : E} (hy : y ∈ Q) (hyG : y ∉ G)
    [FiniteDimensional ℝ E] {z : E × ℝ}
    (hz : z ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' Q)) :
    ∃ a : ℝ, ∃ w ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' G),
      z = a • (y, (1 : ℝ)) + w := by
  have h1 : Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' Q) ≤
      Submodule.span ℝ (insert (y, (1 : ℝ)) ((fun x : E => (x, (1 : ℝ))) '' G)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← image_insert_eq (f := fun x : E => (x, (1 : ℝ)))]
    exact prod_one_mem_span_iff.2
      (affineSpan_insert_facet hG hy hyG ▸ subset_affineSpan ℝ Q hx)
  obtain ⟨a, w, hw, h⟩ := Submodule.mem_span_insert.1 (h1 hz)
  exact ⟨a, w, hw, h⟩

end Affine

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P F : Set E} {Q G : Set E'}

/-- **Extension of a projective equivalence of facets**: let `F` be a facet of the polytope `P`, let
`G` be a facet of the polytope `Q`, and let the projective map given by `T` be defined and injective
on `G` and map `G` onto `F`. Then there is a projective map, defined and injective on `Q`, that
agrees with it on `G` and maps `Q` to a polytope that fits together with `P` along `F`. -/
theorem exists_isFacetGluing (hP : IsPolytope P) (hQ : IsPolytope Q) (hF : IsFacet P F)
    (hG : IsFacet Q G) {T : E' × ℝ →ₗ[ℝ] E × ℝ} (hT : G ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) G) (hTG : projectiveMap T '' G = F) :
    ∃ T' : E' × ℝ →ₗ[ℝ] E × ℝ, Q ⊆ projectiveDomain T' ∧ InjOn (projectiveMap T') Q ∧
      (∀ x ∈ G, T' (x, 1) = T (x, 1)) ∧ IsFacetGluing P (projectiveMap T' '' Q) F := by
  classical
  have hPne : P.Nonempty := hF.2.1.mono hF.1.subset
  -- the linear form `lam` of the facet `G` of `Q`
  obtain ⟨g, hg, hGg⟩ := exists_affineMap_of_isFace hG.1
  obtain ⟨lam, hlam⟩ := exists_linearMap_apply_prod_one (-g)
  have hlam0 : ∀ x ∈ Q, 0 ≤ lam (x, 1) := fun x hx => by
    rw [hlam]
    exact neg_nonneg.2 (hg x hx)
  have hlamG : ∀ x ∈ Q, lam (x, 1) = 0 ↔ x ∈ G := fun x hx => by
    rw [hlam, hGg]
    exact neg_eq_zero.trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  -- the point `p` beyond `F`
  obtain ⟨p₀, hp₀⟩ := hF.2.1.intrinsicInterior (hP.of_isFace hF.1).convex
  obtain ⟨p, -, hp⟩ := exists_isBeyond hP hF.1 hp₀ Filter.univ_mem
  -- the inequalities of the facets of `P`
  obtain ⟨l, c, hlc, hPl⟩ := exists_facet_inequalities (P := P)
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hPne, hP⟩).isConvexPolyhedron
  have hle : ∀ H, ∀ p ∈ P, l H p ≤ c H := fun H p hp => (hPl.le hp).2 H
  have hpF : c ⟨F, hF⟩ < l ⟨F, hF⟩ p := hp.lt_apply (hle _) (hlc ⟨F, hF⟩ ▸ hF)
    fun p hp => ((hlc ⟨F, hF⟩).le hp).2
  have hpH : ∀ H : {H // IsFacet P H}, H.1 ≠ F → l H p < c H := fun H hH =>
    hp.apply_lt (hle H) (hlc H ▸ H.2) fun h' => hH (hF.eq_of_subset hP H.2.1 H.2.2.2.1
      fun p hp => (hlc H).ge ⟨hF.1.subset hp, h' p hp⟩).symm
  have : Finite {H // IsFacet P H} := (finite_facets hP).to_subtype
  have := Fintype.ofFinite {H // IsFacet P H}
  -- the homogeneous linear forms: the height, and the forms of the facets
  let φ : Option {H // IsFacet P H} → (E × ℝ →ₗ[ℝ] ℝ)
    | none => LinearMap.snd ℝ E ℝ
    | some H => (if H.1 = F then (1 : ℝ) else -1) • ((l H).toLinearMap ∘ₗ LinearMap.fst ℝ E ℝ -
        c H • LinearMap.snd ℝ E ℝ)
  have hφp : ∀ i, 0 < φ i (p, 1) := by
    rintro (_ | H)
    · exact one_pos
    · change 0 < (if H.1 = F then (1 : ℝ) else -1) * (l H p - c H * 1)
      split_ifs with h
      · obtain ⟨H, hH⟩ := H
        obtain rfl : H = F := h
        linarith
      · have := hpH H h
        linarith
  have hφF : ∀ i, ∀ x ∈ F, 0 ≤ φ i (x, 1) := by
    rintro (_ | H) x hx
    · exact zero_le_one
    · change 0 ≤ (if H.1 = F then (1 : ℝ) else -1) * (l H x - c H * 1)
      split_ifs with h
      · obtain ⟨H, hH⟩ := H
        obtain rfl : H = F := h
        have := ((hlc ⟨H, hF⟩).le hx).2
        linarith
      · have := hle H x (hF.1.subset hx)
        linarith
  -- the given map, followed by a projection to the span of `P × {1}`
  set W := Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' P) with hW
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let T₀ : E' × ℝ →ₗ[ℝ] E × ℝ := W.subtype ∘ₗ π ∘ₗ T
  have hT₀W : ∀ z, T₀ z ∈ W := fun z => (π (T z)).2
  have hTmem : ∀ x ∈ G, projectiveMap T x ∈ F := fun x hx => hTG ▸ mem_image_of_mem _ hx
  have hTx : ∀ x ∈ G, T (x, 1) = projectiveDenom T x • (projectiveMap T x, (1 : ℝ)) :=
    fun x hx => map_prod_one (hT hx).ne'
  have hT₀G : ∀ x ∈ G, T₀ (x, 1) = T (x, 1) := by
    intro x hx
    have h1 : T (x, 1) ∈ W := by
      rw [hTx x hx]
      exact W.smul_mem _ (Submodule.subset_span
        (mem_image_of_mem _ (hF.1.subset (hTmem x hx))))
    exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨T (x, 1), h1⟩)
  -- the choice of `s`
  have hK : ∀ i, ∃ K, 0 ≤ K ∧ ∀ x ∈ Q, 0 ≤ φ i (T₀ (x, 1)) + K * lam (x, 1) := by
    intro i
    obtain ⟨a, ha⟩ := exists_affineMap_eq_apply_prod_one (φ i ∘ₗ T₀)
    obtain ⟨b, hb⟩ := exists_affineMap_eq_apply_prod_one lam
    obtain ⟨K, hK0, hK⟩ := exists_forall_add_mul_nonneg hQ a b (fun x hx => hb x ▸ hlam0 x hx)
      fun x hx hx0 => by
        have hxG := (hlamG x hx).1 (hb x ▸ hx0)
        rw [ha, LinearMap.comp_apply, hT₀G x hxG, hTx x hxG, map_smul]
        exact mul_nonneg (hT hxG).le (hφF i _ (hTmem x hxG))
    refine ⟨K, hK0, fun x hx => ?_⟩
    have := hK x hx
    rwa [ha, hb] at this
  choose K hK0 hK using hK
  let s : ℝ := ∑ i, (K i / φ i (p, 1)) + 1
  have hs : ∀ i, K i < s * φ i (p, 1) := by
    intro i
    have h1 : K i / φ i (p, 1) ≤ ∑ i, K i / φ i (p, 1) :=
      Finset.single_le_sum (f := fun i => K i / φ i (p, 1))
        (fun i _ => div_nonneg (hK0 i) (hφp i).le) (Finset.mem_univ i)
    have h2 : K i / φ i (p, 1) < s := by
      change _ < _ + 1
      linarith
    rwa [div_lt_iff₀ (hφp i)] at h2
  let T' : E' × ℝ →ₗ[ℝ] E × ℝ := T₀ + s • lam.smulRight (p, (1 : ℝ))
  have hT' : ∀ z, T' z = T₀ z + (s * lam z) • (p, (1 : ℝ)) := fun z => by
    change T₀ z + s • lam z • (p, (1 : ℝ)) = _
    rw [smul_smul]
  have hT'G : ∀ x ∈ G, T' (x, 1) = T (x, 1) := fun x hx => by
    rw [hT', (hlamG x (hG.1.subset hx)).2 hx, mul_zero, zero_smul, add_zero, hT₀G x hx]
  have hpos : ∀ i, ∀ x ∈ Q, x ∉ G → 0 < φ i (T' (x, 1)) := by
    intro i x hx hxG
    have h1 : 0 < lam (x, 1) := (hlam0 x hx).lt_of_ne fun h => hxG ((hlamG x hx).1 h.symm)
    have h2 := hK i x hx
    have h3 := mul_lt_mul_of_pos_right (hs i) h1
    rw [hT', map_add, map_smul, smul_eq_mul]
    linarith
  have hdom : Q ⊆ projectiveDomain T' := by
    intro x hx
    rw [mem_projectiveDomain, projectiveDenom_apply]
    by_cases hxG : x ∈ G
    · rw [hT'G x hxG]
      exact hT hxG
    · exact hpos none x hx hxG
  -- the form of the facet `F` is zero on the span of `G × {1}`
  have hφ0 : ∀ x ∈ G, φ (some ⟨F, hF⟩) (T' (x, 1)) = 0 := by
    intro x hx
    rw [hT'G x hx, hTx x hx, map_smul]
    change _ • ((if F = F then (1 : ℝ) else -1) * (l ⟨F, hF⟩ (projectiveMap T x) -
      c ⟨F, hF⟩ * 1)) = 0
    rw [((hlc ⟨F, hF⟩).le (hTmem x hx)).2, mul_one, sub_self, mul_zero, smul_zero]
  have hker : ∀ z ∈ Submodule.span ℝ ((fun x : E' => (x, (1 : ℝ))) '' Q), T' z = 0 → z = 0 := by
    intro z hz hz0
    obtain ⟨y, hy, hyG⟩ := IsFacetGluing.nonempty_diff hG
    obtain ⟨a, w, hw, rfl⟩ := exists_eq_smul_add_of_mem_span hG hy hyG hz
    have h1 : Submodule.span ℝ ((fun x : E' => (x, (1 : ℝ))) '' G) ≤
        (φ (some ⟨F, hF⟩) ∘ₗ T').ker := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hφ0 x hx
    have h2 : a = 0 := by
      have h3 := congrArg (φ (some ⟨F, hF⟩)) hz0
      have h4 : φ (some ⟨F, hF⟩) (T' w) = 0 := h1 hw
      rw [map_add, map_add, h4, add_zero, map_smul, map_smul, map_zero, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_right (hpos (some ⟨F, hF⟩) y hy hyG).ne'
    have h5 : Submodule.span ℝ ((fun x : E' => (x, (1 : ℝ))) '' G) ≤ LinearMap.eqLocus T' T := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hT'G x hx
    rw [h2, zero_smul, zero_add] at hz0 ⊢
    exact Submodule.disjoint_def.1 (disjoint_span_ker_of_injOn (hQ.of_isFace hG.1).convex hT hinj)
      w hw ((h5 hw).symm.trans hz0)
  have hinj' : InjOn (projectiveMap T') Q := by
    intro x hx y hy hxy
    have hx0 := hdom hx
    have hz := hker (projectiveDenom T' y • (x, (1 : ℝ)) - projectiveDenom T' x • (y, (1 : ℝ)))
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hx)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hy)))) (by
      rw [map_sub, map_smul, map_smul, map_prod_one (hdom hx).ne', map_prod_one (hdom hy).ne',
        hxy, smul_smul, smul_smul, mul_comm, sub_self])
    have h1 := congrArg Prod.snd hz
    have h2 := congrArg Prod.fst hz
    change projectiveDenom T' y * 1 - projectiveDenom T' x * 1 = 0 at h1
    change projectiveDenom T' y • x - projectiveDenom T' x • y = 0 at h2
    rw [mul_one, mul_one, sub_eq_zero] at h1
    rw [h1, ← smul_sub, smul_eq_zero] at h2
    exact sub_eq_zero.1 (h2.resolve_left hx0.ne')
  have hFG : projectiveMap T' '' G = F := by
    rw [← hTG]
    refine image_congr fun x hx => ?_
    have h1 := hTx x hx
    rw [← hT'G x hx] at h1
    exact projectiveMap_eq_of_map (hT hx).ne' h1
  have hF' : IsFacet (projectiveMap T' '' Q) F := hFG ▸
    (isFacet_image_projectiveMap_iff hQ.convex hdom hinj' hG.1.subset).2 hG
  refine ⟨T', hdom, hinj', hT'G, (isFacetGluing_iff_isBeyond hP hF hF').2 ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hxF⟩
  have hxG : x ∉ G := fun h => hxF (hFG ▸ mem_image_of_mem _ h)
  have hd := hdom hx
  have hx1 := map_prod_one hd.ne'
  refine (isBeyond_iff_of_facets hle (fun H => hlc H ▸ H.2) (fun H hH => ⟨⟨H, hH⟩, hlc ⟨H, hH⟩⟩)
    hF.1.subset).2 ⟨?_, fun H => ?_⟩
  · have h1 : T' (x, 1) ∈ W := by
      rw [hT']
      exact W.add_mem (hT₀W _) (W.smul_mem _ (prod_one_mem_span_iff.2 hp.mem_affineSpan))
    rw [hx1] at h1
    exact prod_one_mem_span_iff.1 ((W.smul_mem_iff hd.ne').1 h1)
  · have h1 := hpos (some H) x hx hxG
    rw [hx1, map_smul] at h1
    have h2 : 0 < (if H.1 = F then (1 : ℝ) else -1) * (l H (projectiveMap T' x) - c H * 1) :=
      pos_of_mul_pos_right h1 (le_of_lt hd)
    by_cases hH : H.1 = F
    · rw [ite_eq_left hH] at h2
      exact ⟨fun _ => by linarith, fun h => absurd (fun y hy => ((hlc H).le (hH ▸ hy)).2) h⟩
    · rw [ite_eq_right hH] at h2
      exact ⟨fun h => absurd (hF.eq_of_subset hP H.2.1 H.2.2.2.1 fun y hy =>
        (hlc H).ge ⟨hF.1.subset hy, h y hy⟩).symm hH, fun _ => by linarith⟩

/-- **Two polytopes can be joined along facets that are simplices**: let `P` and `Q` be polytopes of
the same dimension with facets `F` and `G` that are simplices. Then there is a projective map,
defined and injective on `Q`, that maps `G` onto `F` and `Q` to a polytope that fits together with
`P` along `F`. -/
theorem exists_isFacetGluing_of_isSimplex (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hdim : affineDim P = affineDim Q) (hF : IsFacet P F) (hG : IsFacet Q G) (hFs : IsSimplex F)
    (hGs : IsSimplex G) :
    ∃ T : E' × ℝ →ₗ[ℝ] E × ℝ, Q ⊆ projectiveDomain T ∧ InjOn (projectiveMap T) Q ∧
      projectiveMap T '' G = F ∧ IsFacetGluing P (projectiveMap T '' Q) F := by
  have hr : faceRank G = faceRank F := by
    rw [faceRank_of_nonempty hG.2.1, faceRank_of_nonempty hF.2.1, hG.2.2.2, hF.2.2.2, hdim]
  obtain ⟨f, hf⟩ := hGs.affinelyIsomorphic hFs hr
  let T : E' × ℝ →ₗ[ℝ] E × ℝ := projectiveBlock f.linear (f 0) 0 1
  have hd : ∀ x, projectiveDenom T x = 1 := fun x => by
    rw [projectiveDenom_projectiveBlock, LinearMap.zero_apply, zero_add]
  have hm : ∀ x, projectiveMap T x = f x := fun x => by
    rw [projectiveMap_projectiveBlock, LinearMap.zero_apply, zero_add, inv_one, one_smul]
    exact (congrFun f.decomp x).symm
  have hTG : projectiveMap T '' G = F := (image_congr fun x _ => hm x).trans hf.image_eq
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_isFacetGluing hP hQ hF hG (T := T)
    (fun x _ => by rw [mem_projectiveDomain, hd]; exact one_pos)
    (hf.injOn.congr fun x _ => (hm x).symm) hTG
  refine ⟨T', h1, h2, ?_, h4⟩
  rw [← hTG]
  refine image_congr fun x hx => projectiveMap_eq_of_map (d := 1) one_ne_zero ?_
  rw [h3 x hx, map_prod_one (by rw [hd]; exact one_ne_zero), hd]

/-! ### The connected sum at a facet and a vertex -/

/-- `S` is a **connected sum of `P` and `Q`** at the facet `F` of `P` and the vertex `v` of `Q`: the
vertex `v` is cut off from `Q` by a hyperplane, a projective map moves the rest of `Q` to a polytope
that fits together with `P` along `F`, the section of `Q` by the hyperplane goes to `F`, and `S` is
the union of the two polytopes. -/
def IsConnectedSum (P F : Set E) (Q : Set E') (v : E') (S : Set E) : Prop :=
  ∃ (f : E' →ₗ[ℝ] ℝ) (c : ℝ) (T : E' × ℝ →ₗ[ℝ] E × ℝ), IsCutOff Q v f c ∧
    upperPart Q f c ⊆ projectiveDomain T ∧ InjOn (projectiveMap T) (upperPart Q f c) ∧
    projectiveMap T '' {x ∈ Q | f x = c} = F ∧
    IsFacetGluing P (projectiveMap T '' upperPart Q f c) F ∧
    S = P ∪ projectiveMap T '' upperPart Q f c

/-- **Connected sums exist**: polytopes `P` and `Q` of the same dimension have a connected sum at
every facet of `P` that is a simplex and every simple vertex of `Q`. -/
theorem exists_isConnectedSum (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hdim : affineDim P = affineDim Q) (hF : IsFacet P F) (hFs : IsSimplex F) {v : E'}
    (hv : IsSimpleVertex Q v) : ∃ S, IsConnectedSum P F Q v S := by
  have hd : 1 ≤ affineDim Q := hdim ▸ hF.affineDim_pos
  obtain ⟨f, c, h⟩ := exists_isCutOff hQ hv.1
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_isFacetGluing_of_isSimplex hP (isPolytope_upperPart hQ f c)
    (hdim.trans (h.affineDim_upperPart hQ hd).symm) hF (h.isFacet_level hQ hd) hFs
    ((IsVertexFigure.isSimplex_iff hQ h.isVertexFigure_level).2 hv)
  exact ⟨_, f, c, T, h, h1, h2, h3, h4, rfl⟩

namespace IsConnectedSum

variable {S : Set E} {v : E'}

omit [FiniteDimensional ℝ E] in
theorem isPolytope (h : IsConnectedSum P F Q v S) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope S := by
  obtain ⟨f, c, T, -, h1, -, -, h4, rfl⟩ := h
  exact h4.isPolytope hP ((isPolytope_upperPart hQ f c).image_projectiveMap h1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem affineDim_eq (h : IsConnectedSum P F Q v S) : affineDim S = affineDim P := by
  obtain ⟨f, c, T, -, -, -, -, h4, rfl⟩ := h
  exact h4.affineDim_union

/-- **The f-vector of a connected sum.** For `1 ≤ k ≤ d = dim P` the number of the faces of
dimension `k - 1` is the sum of the numbers for `P` and for `Q`, minus `1` for the vertices
(`k = 1`) and minus `1` for the facets (`k = d`). -/
theorem fVector_add (h : IsConnectedSum P F Q v S) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hdim : affineDim P = affineDim Q) {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ affineDim P) :
    fVector S k + (if k = 1 then 1 else 0) + (if k = affineDim P then 1 else 0) =
      fVector P k + fVector Q k := by
  obtain ⟨f, c, T, h0, h1, h2, h3, h4, rfl⟩ := h
  have hd : 1 ≤ affineDim Q := hdim ▸ hk.trans hkd
  have hU := isPolytope_upperPart hQ f c
  have hV := h0.isFacet_level hQ hd
  have hVP := hU.of_isFace hV.1
  have h5 := h0.fVector_upperPart hQ hd hk
  have h6 := hU.image_projectiveMap h1
  rw [fVector_eq_of_orderIso hU h6 (projectiveFaceOrderIso hU.convex h1 h2)] at h5
  rcases hkd.eq_or_lt with rfl | hlt
  · have h7 := h4.fVector_union_add_two hP h6
    have h8 : fVector {x ∈ Q | f x = c} (affineDim P) = 1 := by
      have h9 := fVector_affineDim hVP hV.2.1
      rwa [hV.2.2.2, h0.affineDim_upperPart hQ hd, ← hdim] at h9
    rw [h8] at h5
    rw [ite_eq_left rfl]
    omega
  · have h7 := h4.fVector_union_add hP h6 hlt
    have h8 : fVector F k = fVector {x ∈ Q | f x = c} k := by
      rw [← h3]
      exact (fVector_eq_of_orderIso hVP (hVP.image_projectiveMap (hV.1.subset.trans h1))
        (projectiveFaceOrderIso hVP.convex (hV.1.subset.trans h1) (h2.mono hV.1.subset)) k).symm
    rw [h8] at h7
    rw [ite_eq_right hlt.ne]
    omega

end IsConnectedSum

end TopComb.Polytopes
