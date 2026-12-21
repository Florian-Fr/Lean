module

public import TopComb.HW.FKTLemma5Props

@[expose] public section

/-!
# Step B of Weber's theorem: the frontier condition of Lemma 5 (W4)

The move of Weber's Lemma 6 ([We67, §6]) lives on `W = J ∪ (J' * c)`, the ball `J` of Lemma 5
together with the cone from the centre `c` of `N` over `J' = J ∩ ∂N`. It is PL on the image of the
star of `σ` because that image meets the frontier of `W` only where the move is the identity
(`WeberLemma5Extra.frontier`). This holds for every `J` with a) of Lemma 5 and `J' = Δ * B`,
without hypotheses on `f`:

* `isPLBallE_union_coneSet`: `W` is a PL `d`-ball (the cone `J' * c` is a ball meeting `J` in the
  common face `J'`, `IsPLBallE.union_of_face`), and its boundary lies in
  `Z ∪ ((J' ∩ Z) * c)`, `Z = ∂J ∖ (J' ∖ ∂J')`.
* `inter_closure_diff_union_coneSet`: the points of `W` in the closure of any set outside `W` lie
  in `Z ∪ ((J' ∩ Z) * c)`.
* `weberLemma5Extra_frontier`: **`WeberLemma5Extra.frontier`** from `WeberLemma5Props` with
  `J' = Δ * B`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology Finset Metric

namespace TopComb.HW

section Glue

variable {m : ℕ} {c : Fin (m + 2) → ℝ} {G : (Fin (m + 2) → ℝ) → ℝ}

/-- The gauge of a point of the cone from `c` over the level set `{G = 1}` is its height. -/
theorem IsGaugeAt.gauge_cone (hG : IsGaugeAt c G) {y : Fin (m + 2) → ℝ} (hy : G y = 1) {t : ℝ}
    (ht : 0 ≤ t) : G (t • y + (1 - t) • c) = t := by
  rw [smul_add_eq_lineMap, hG.lineMap y t ht, hy, mul_one]

/-- The apex of a gauge sees its level set `{G = 1}` injectively. -/
theorem IsGaugeAt.isConeInjective (hG : IsGaugeAt c G) {D : Set (Fin (m + 2) → ℝ)}
    (hD : D ⊆ {y | G y = 1}) : IsConeInjective c D := by
  intro y hy y' hy' t ht t' ht' he
  have htt : t = t' := by
    rw [← hG.gauge_cone (hD hy) ht.1, ← hG.gauge_cone (hD hy') ht'.1, he]
  subst htt
  rcases ht.1.eq_or_lt with h0 | h0
  · exact Or.inl ⟨h0.symm, h0.symm⟩
  · refine Or.inr ⟨rfl, smul_right_injective _ h0.ne' ?_⟩
    simpa using congrArg (· - (1 - t) • c) he

/-- The cone from `c` over a part of the level set `{G = 1}` lies in `{G ≤ 1}`. -/
theorem IsGaugeAt.coneSet_subset (hG : IsGaugeAt c G) {D : Set (Fin (m + 2) → ℝ)}
    (hD : D ⊆ {y | G y = 1}) : coneSet c D ⊆ {y | G y ≤ 1} := by
  rintro _ ⟨y, hy, t, ht, rfl⟩
  show G (t • y + (1 - t) • c) ≤ 1
  rw [hG.gauge_cone (hD hy) ht.1]
  exact ht.2

/-- The cone over a compact set is compact. -/
theorem isCompact_coneSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E)
    {S : Set E} (hS : IsCompact S) : IsCompact (coneSet a S) := by
  have h : coneSet a S = (fun p : E × ℝ => p.2 • p.1 + (1 - p.2) • a) '' (S ×ˢ Set.Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨y, hy, t, ht, rfl⟩
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨y, hy, t, ht, rfl⟩
  rw [h]
  exact (hS.prod isCompact_Icc).image ((continuous_snd.smul continuous_fst).add
    ((continuous_const.sub continuous_snd).smul continuous_const))

/-- **`J ∪ (J' * c)` is a PL ball whose boundary lies off the interior of `J'`**: for a PL
`(m+2)`-ball `J ⊆ {G ≥ 1}` (`G` a gauge about `c`) with `J ∩ {G = 1} = J'` a PL `(m+1)`-ball in
`∂J`, the union `W = J ∪ (J' * c)` is a PL `(m+2)`-ball, and `∂W` lies in `Z ∪ ((J' ∩ Z) * c)`,
`Z = ∂J ∖ (J' ∖ ∂J')`. -/
theorem isPLBallE_union_coneSet (hG : IsGaugeAt c G) {J J' : Set (Fin (m + 2) → ℝ)}
    (hJ : IsPLBallE (m + 2) J) (hJG : J ⊆ {y | 1 ≤ G y}) (hJ'def : J' = J ∩ {y | G y = 1})
    (hJ' : IsPLBallE (m + 1) J') (hJ'J : J' ⊆ plBoundary (m + 2) J) :
    IsPLBallE (m + 2) (J ∪ coneSet c J') ∧
      plBoundary (m + 2) (J ∪ coneSet c J') ⊆
        (plBoundary (m + 2) J \ (J' \ plBoundary (m + 1) J')) ∪
          coneSet c (J' ∩ (plBoundary (m + 2) J \ (J' \ plBoundary (m + 1) J'))) := by
  have hJ'L : J' ⊆ {y | G y = 1} := by rw [hJ'def]; exact inter_subset_right
  have hinj := hG.isConeInjective hJ'L
  have hC : IsPLBallE (m + 2) (coneSet c J') := hJ'.isPLBall_coneSet hinj
  have hCG := hG.coneSet_subset hJ'L
  have hJ'C : J' ⊆ coneSet c J' := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hI : J ∩ coneSet c J' = J' := by
    apply Set.Subset.antisymm
    · rintro y ⟨hyJ, hyC⟩
      rw [hJ'def]
      exact ⟨hyJ, le_antisymm (hCG hyC) (hJG hyJ)⟩
    · exact subset_inter (by rw [hJ'def]; exact inter_subset_left) hJ'C
  have hCc : IsClosed (coneSet c J') := hC.isCompactPolyhedron'.isCompact.isClosed
  -- the base `J'` lies in the boundary of the cone: the points beyond it are outside
  have hJ'bdC : J' ⊆ plBoundary (m + 2) (coneSet c J') := by
    rw [plBoundary_eq_frontier hC hCc]
    intro y hy
    refine ⟨subset_closure (hJ'C hy), fun hint => ?_⟩
    have hlim : Tendsto (fun s : ℝ => AffineMap.lineMap c y s) (𝓝[>] 1) (𝓝 y) := by
      have hc : Continuous (fun s : ℝ => AffineMap.lineMap c y s) :=
        (AffineMap.lineMap_continuous (R := ℝ))
      have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using this
    obtain ⟨s, hsC, hs⟩ :=
      ((hlim.eventually (isOpen_interior.mem_nhds hint)).and self_mem_nhdsWithin).exists
    have hs1 : (1 : ℝ) < s := hs
    have h1 : G (AffineMap.lineMap c y s) ≤ 1 := hCG (interior_subset hsC)
    rw [hG.lineMap y s (by linarith), hJ'L hy, mul_one] at h1
    exact absurd h1 (not_le.2 hs1)
  obtain ⟨hW, hWbd⟩ := IsPLBallE.union_of_face hJ hC hJ' hI hJ'J hJ'bdC
  refine ⟨hW, ?_⟩
  rw [hWbd]
  set Z := plBoundary (m + 2) J \ (J' \ plBoundary (m + 1) J') with hZdef
  have hSJ : IsPLSphere (m + 1) (plBoundary (m + 2) J) := hJ.isPLSphere_plBoundary
  have hSJc : IsClosed (plBoundary (m + 2) J) := hSJ.isCompact.isClosed
  have hbdJ'Z : plBoundary (m + 1) J' ⊆ J' ∩ Z := fun y hy =>
    ⟨plBoundary_subset _ _ hy, hJ'J (plBoundary_subset _ _ hy), fun h => h.2 hy⟩
  rintro y (hy | hy)
  · -- the closure of `∂J ∖ J'` meets `J'` only in `∂J'`
    left
    refine ⟨closure_minimal sdiff_subset hSJc hy, fun ⟨hyJ', hyb⟩ => ?_⟩
    have hnb := UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hSJ.isPLManifold hJ' hJ'J hyJ' hyb
    obtain ⟨u, hu, hyu, hus⟩ := mem_nhdsWithin.1 hnb
    obtain ⟨z, hzu, hzS, hzJ'⟩ := mem_closure_iff.1 hy u hu hyu
    exact hzJ' (hus ⟨hzu, hzS⟩)
  · -- the boundary of the cone off its base is the cone over `∂J'`
    right
    have hsub : plBoundary (m + 2) (coneSet c J') \ J' ⊆ coneSet c (plBoundary (m + 1) J') := by
      rintro z ⟨hzb, hzJ'⟩
      obtain ⟨w, hw, t, ht, rfl⟩ := plBoundary_subset _ _ hzb
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        obtain ⟨w₀, hw₀⟩ := TopComb.IsPLSphere.nonempty hJ'.isPLSphere_plBoundary
        exact ⟨w₀, hw₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      rcases ht.2.eq_or_lt with h1 | h1
      · subst h1
        exact absurd (by simpa using hw) hzJ'
      exact ⟨w, (mem_plBoundary_coneSet_iff hJ' hinj hw h0 h1).1 hzb, t, ht, rfl⟩
    have hcl : IsClosed (coneSet c (plBoundary (m + 1) J')) :=
      (isCompact_coneSet c hJ'.isPLSphere_plBoundary.isCompact).isClosed
    obtain ⟨w, hw, t, ht, he⟩ := closure_minimal hsub hcl hy
    exact ⟨w, hbdJ'Z hw, t, ht, he⟩

/-- **The frontier condition**: with `J`, `J'` as in `isPLBallE_union_coneSet`, the points of
`W = J ∪ (J' * c)` in the closure of any set `X` outside `W` lie in `Z ∪ ((J' ∩ Z) * c)`,
`Z = ∂J ∖ (J' ∖ ∂J')` (they lie in the frontier of the ball `W`). -/
theorem inter_closure_diff_union_coneSet (hG : IsGaugeAt c G) {J J' : Set (Fin (m + 2) → ℝ)}
    (hJ : IsPLBallE (m + 2) J) (hJG : J ⊆ {y | 1 ≤ G y}) (hJ'def : J' = J ∩ {y | G y = 1})
    (hJ' : IsPLBallE (m + 1) J') (hJ'J : J' ⊆ plBoundary (m + 2) J) (X : Set (Fin (m + 2) → ℝ)) :
    (J ∪ coneSet c J') ∩ closure (X \ (J ∪ coneSet c J')) ⊆
      (plBoundary (m + 2) J \ (J' \ plBoundary (m + 1) J')) ∪
        coneSet c (J' ∩ (plBoundary (m + 2) J \ (J' \ plBoundary (m + 1) J'))) := by
  obtain ⟨hW, hWbd⟩ := isPLBallE_union_coneSet hG hJ hJG hJ'def hJ' hJ'J
  have hWc : IsClosed (J ∪ coneSet c J') := hW.isCompactPolyhedron'.isCompact.isClosed
  rintro y ⟨hyW, hycl⟩
  refine hWbd ?_
  rw [plBoundary_eq_frontier hW hWc]
  refine ⟨subset_closure hyW, fun hint => ?_⟩
  obtain ⟨z, hz, hzX, hzW⟩ := mem_closure_iff.1 hycl _ isOpen_interior hint
  exact hzW (interior_subset hz)

end Glue

/-- **`WeberLemma5Extra.frontier`** ([We67, §6]): for every `J` with a) of Lemma 5 and
`J' = Δ * B`, the points of `W = J ∪ (J' * c)` in the closure of the image of the star of `σ`
outside `W` lie in `Z` or in the cone from `c` over `J' ∩ Z`, `Z = ∂J ∖ (Δ * B ∖ ∂(Δ * B))`. -/
theorem weberLemma5Extra_frontier {N : ℕ} {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → Fin d → ℝ} {m₀ : ℕ} (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hd2 : 2 ≤ d) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (b : Fin (N + 1) → ℝ)
    (σ τ : Finset (Fin (N + 1))) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    {J B : Set (Fin d → ℝ)} (h5 : WeberLemma5Props Φ lam δ f b σ τ T J (joinSet (Φ.base lam) B) B) :
    (J ∪ coneSet (vcentre a) (joinSet (Φ.base lam) B)) ∩
        closure (f '' starSet K σ \ (J ∪ coneSet (vcentre a) (joinSet (Φ.base lam) B))) ⊆
      (plBoundary d J \ (joinSet (Φ.base lam) B \
          plBoundary (d - 1) (joinSet (Φ.base lam) B))) ∪
        coneSet (vcentre a) (joinSet (Φ.base lam) B ∩ (plBoundary d J \
          (joinSet (Φ.base lam) B \ plBoundary (d - 1) (joinSet (Φ.base lam) B)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨hJG, hJ, hJ'def, hJ', hJ'J, -⟩ := h5
  exact inter_closure_diff_union_coneSet (Φ.isGaugeAt hlam hδ) hJ hJG hJ'def hJ' hJ'J _

end TopComb.HW
