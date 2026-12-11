module

public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.LinkBoundary
public import TopComb.Unknot.PairNbhdCollar

@[expose] public section

/-!
# The pair collar (`PairCollarStmt`)

`TopComb.UKCollar.pairCollarStmt_of : UnknotBallStmt n → n + 3 ≤ q → PairCollarStmt (q+1) (n+1)`.

## Route

For a proper pair `(P, D)`, put `P₀ = P × 0` in `E × ℝ` and cone its boundary from `v = (0, 1)`:
`M = P₀ ∪ v * ∂P₀` is a PL sphere, `B = v * ∂P₀` a ball, and `cl(M − B) = P₀`. The collar push
(`TopComb.UKCollar.exists_plEquiv_union_collar_pair`) with the external collar `((y, 0), t) ↦ (y, t)`
gives `P₀ ≅ P⁺`, and carries `D₀ = D × 0` onto `D⁺` once every local collar line over the support
of its weight lies in `D₀` exactly when it starts there (`hasLocalCollars_pair`):
* at a vertex `u ∈ ∂D`, the link pair of `(P, D)` is a proper `(q, n)` ball pair, hence
  standard by `Pₙ`; the cone chart built on a standard chart respects `coordSub`, and so does the
  shell product;
* at a vertex `u ∉ D`, the weight lives on the open star, whose collar lines stay in the open star
  of `u` in `P`, which misses the full subcomplex `D`.
-/

noncomputable section

open Set Topology TauCeti Geometry TopComb

namespace TopComb

namespace UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Simplicial

variable [DecidableEq E] {J K : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- **The cone on the link of a vertex off a full subcomplex meets it only in the link.** -/
theorem coneSet_inter_subset_of_notMem (hJK : IsFullIn J K) {x : E} (hxJ : x ∉ J.space) :
    coneSet x (faceLink K {x}).space ∩ J.space ⊆ (faceLink K {x}).space := by
  rintro _ ⟨⟨y, hy, t, ht, rfl⟩, hzJ⟩
  obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
  have hσ := IsFullIn.insert_mem_faces hτ
  have hxτ : x ∉ τ := fun h => Finset.disjoint_singleton_right.1 hτ.2.1 h
  have hzσ : t • y + (1 - t) • x ∈ convexHull ℝ ((insert x τ : Finset E) : Set E) :=
    convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyτ)
      (subset_convexHull ℝ _ (by simp)) ht.1 (sub_nonneg.2 ht.2) (by ring)
  obtain ⟨ρ, hρJ, hρσ, hzρ, -⟩ := hJK.2 _ hσ _ hzσ hzJ
  have hxρ : x ∉ ρ := fun h => hxJ (SimplicialComplex.mem_space_iff.2
    ⟨ρ, hρJ, subset_convexHull ℝ _ h⟩)
  have hρτ : (ρ : Set E) ⊆ τ := fun w hw => by
    have := hρσ hw
    rw [Finset.mem_insert] at this
    rcases this with rfl | h
    · exact absurd hw hxρ
    · exact h
  have hzτ : t • y + (1 - t) • x ∈ affineSpan ℝ (τ : Set E) :=
    convexHull_subset_affineSpan _ (convexHull_mono hρτ hzρ)
  have hxa := notMem_affineSpan_of_insert_mem hσ hxτ
  have h1 := cone_coord_unique hxa (convexHull_subset_affineSpan _ hyτ) hzτ
    (t := t) (a := 1) (by simp)
  rw [h1.1, one_smul, sub_self, zero_smul, add_zero]
  exact hy

end Simplicial

/-! ### Local pair collars -/

/-- **Local pair collars.** As `hasLocalCollars_of_ball`, for a proper pair `(cl(M − B), Dd)`
(with `Pₙ` and codimension `≥ 3`): every local collar line over the support of its weight lies in
`Dd` exactly when it starts there. -/
theorem hasLocalCollars_pair [DecidableEq E] {m n : ℕ} (hBC : BallComplementIn m)
    (hP : UnknotBallStmt n) (hnm : n + 3 ≤ m) {M B Dd : Set E}
    (hM : IsPLManifold (m + 1) M) (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅)
    (hpair : IsProperBallPair (m + 1) (n + 1) (closure (M \ B)) Dd)
    (hbd : plBoundary (m + 1) (closure (M \ B)) = plBoundary (m + 1) B) :
    ∃ (V : Finset E) (St : E → Set E) (Ψf : E → E × ℝ → E) (φ : E → E → ℝ),
      (∀ i ∈ V, LocalCollar (closure (M \ B)) (plBoundary (m + 1) B) (St i) (Ψf i)) ∧
      (∀ i ∈ V, TauCeti.IsPLOn (φ i) (plBoundary (m + 1) B)) ∧
      (∀ i ∈ V, ∀ y ∈ plBoundary (m + 1) B, 0 ≤ φ i y) ∧
      (∀ y ∈ plBoundary (m + 1) B, ∑ i ∈ V, φ i y = 1) ∧
      (∀ i ∈ V, ∀ y ∈ plBoundary (m + 1) B, 0 < φ i y → y ∈ St i ∧
        ∀ t ∈ Ico (0 : ℝ) 1,
          Ψf i (y, t) ∉ closure (closure (M \ B) \ Ψf i '' (St i ×ˢ Icc 0 1))) ∧
      ∀ i ∈ V, ∀ y ∈ St i, 0 < φ i y → ∀ t ∈ Icc (0 : ℝ) 1, (Ψf i (y, t) ∈ Dd ↔ y ∈ Dd) := by
  classical
  have hLpoly : IsCompactPolyhedron (plBoundary (m + 1) B) := by
    obtain ⟨e⟩ := hB.isPLSphere_plBoundary
    exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (m + 1))
  have hDdball : IsPLBallE (n + 1) Dd := hpair.1.2.1
  have hDdpoly : IsCompactPolyhedron Dd := hDdball.isPLManifold.1
  have hCM : closure (M \ B) ⊆ M := closure_minimal sdiff_subset hM.1.isClosed
  have hDdC : Dd ⊆ closure (M \ B) := hpair.1.2.2
  obtain ⟨K, hK, hJ⟩ := exists_triangulation_full_family hM.1
    (D := ![B, plBoundary (m + 1) B, Dd]) (fun i => by
      fin_cases i
      · exact hB.isPLManifold.1
      · exact hLpoly
      · exact hDdpoly) (fun i => by
      fin_cases i
      · exact hBM
      · exact (plBoundary_subset _ _).trans hBM
      · exact hDdC.trans hCM)
  obtain ⟨JB, hJB, hfB⟩ := hJ 0
  obtain ⟨JL, hJL, hfL⟩ := hJ 1
  obtain ⟨JD, hJD, hfD⟩ := hJ 2
  change Triangulates JB B at hJB
  change Triangulates JL (plBoundary (m + 1) B) at hJL
  change Triangulates JD Dd at hJD
  obtain ⟨V, hV, φ, hφpl, hφ0, hφ1, hφs⟩ := exists_partition hJL
  have hLB := linkPairBallStmt_of boundaryStmt linkBoundaryStmt
  have hloc : ∀ u ∈ V, ∃ Ψf : E × ℝ → E,
      LocalCollar (closure (M \ B)) (plBoundary (m + 1) B) (faceStar JL {u}).space Ψf ∧
      (∀ y ∈ (faceStar JL {u}).space, y ∉ (faceLink JL {u}).space → ∀ t ∈ Ico (0 : ℝ) 1,
        Ψf (y, t) ∉ closure (closure (M \ B) \ Ψf '' ((faceStar JL {u}).space ×ˢ Icc 0 1))) ∧
      ∀ y ∈ (faceStar JL {u}).space, y ∉ (faceLink JL {u}).space → ∀ t ∈ Icc (0 : ℝ) 1,
        (Ψf (y, t) ∈ Dd ↔ y ∈ Dd) := by
    intro u hu
    obtain ⟨hBL, hSt, hLk⟩ := ballLink_structure hBC hM hB hBM hint hK hJB hJL hfB hfL (hV u hu)
    set Λ := (faceLink K {u}).space with hΛdef
    set Du := closure (Λ \ B) with hDudef
    have hStpoly : IsCompactPolyhedron (faceStar JL {u}).space :=
      ⟨_, finite_faces_faceStar hJL.1 _, rfl⟩
    have hDuΛ : Du ⊆ Λ := hBL.DΛ
    have hΛC : ∀ z ∈ Λ, z ∈ closure (M \ B) → z ∈ Du := fun z hz hzC => by
      have : z ∈ closure (M \ B) ∩ coneSet u Λ := ⟨hzC, z, hz, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      rw [hBL.compl] at this
      obtain ⟨d, hd, t, ht, he⟩ := this
      rcases hBL.inj d (hDuΛ hd) z hz t ht 1 ⟨zero_le_one, le_rfl⟩ (by rw [← he]; simp) with
        h1 | h1
      · exact absurd h1.2 one_ne_zero
      · exact h1.2 ▸ hd
    have hconeΛ : coneSet u Du ⊆ coneSet u Λ := fun z ⟨y, hy, t, ht, he⟩ =>
      ⟨y, hDuΛ hy, t, ht, he⟩
    by_cases huD : u ∈ Dd
    · -- a vertex of `∂D`: the pair chart
      have huJD : u ∈ JD.space := hJD.2 ▸ huD
      have huL : u ∈ plBoundary (m + 1) B := hJL.2 ▸ JL.vertices_subset_space (hV u hu)
      have huDb : u ∈ plBoundary (n + 1) Dd := by
        rw [← hpair.2, hbd]; exact ⟨huD, huL⟩
      obtain ⟨Lk, hLkN, hLktr, -, hLkp⟩ := hLB m n E (closure (M \ B)) Dd hpair u huD
      have hLkpair := hLkp huDb
      obtain ⟨y₀, hy₀⟩ := hBL.sphere.nonempty
      have hNΛ : coneSet u Λ ∈ 𝓝[M] u := by
        have := hBL.nhds y₀ hy₀ 0 ⟨le_rfl, zero_lt_one⟩
        simpa using this
      have hDuN : IsConeNbhd (closure (M \ B)) u Du := by
        refine ⟨hBL.ball.isPLManifold.1, fun h => hBL.notMem (hDuΛ h),
          fun y hy y' hy' => hBL.inj y (hDuΛ hy) y' (hDuΛ hy'), ?_, ?_⟩
        · rw [← hBL.compl]; exact inter_subset_left
        · rw [← hBL.compl]
          exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hCM hNΛ)
      have hcone := coneSet_inter_eq_insert hfD huJD ⟨y₀, hy₀⟩
      rw [hJD.2] at hcone
      -- `Du ∩ Dd` is nonempty
      have hne : (Du ∩ Dd).Nonempty := by
        have hU : coneSet u Λ ∩ Dd ∈ 𝓝[Dd] u :=
          Filter.inter_mem (nhdsWithin_mono _ (hDdC.trans hCM) hNΛ) self_mem_nhdsWithin
        obtain ⟨z, hz, hzu⟩ := hDdball.isPLManifold.exists_ne_of_mem_nhdsWithin huD hU
        rw [hcone] at hz
        rcases hz with rfl | ⟨y, hy, -, -, -⟩
        · exact absurd rfl hzu
        · exact ⟨y, hΛC y hy.1 (hDdC hy.2), hy.2⟩
      have htr : coneSet u Du ∩ Dd = coneSet u (Du ∩ Dd) := by
        ext z
        constructor
        · rintro ⟨hz, hzD⟩
          have : z ∈ coneSet u Λ ∩ Dd := ⟨hconeΛ hz, hzD⟩
          rw [hcone] at this
          rcases this with rfl | ⟨y, hy, t, ht, rfl⟩
          · obtain ⟨w, hw⟩ := hne
            exact ⟨w, hw, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
          · exact ⟨y, ⟨hΛC y hy.1 (hDdC hy.2), hy.2⟩, t, ht, rfl⟩
        · rintro ⟨y, hy, t, ht, rfl⟩
          refine ⟨⟨y, hy.1, t, ht, rfl⟩, ?_⟩
          have := segment_mem_of_full hfD huJD (hDuΛ hy.1) (hJD.2 ▸ hy.2) ht
          rwa [hJD.2] at this
      have hpoly : IsCompactPolyhedron (Du ∩ Dd) := by
        have h1 : Du ∩ Dd = (faceLink JD {u}).space := by
          rw [hfD.space_faceLink huJD, hJD.2]
          exact Subset.antisymm (fun z hz => ⟨hDuΛ hz.1, hz.2⟩)
            fun z hz => ⟨hΛC z hz.1 (hDdC hz.2), hz.2⟩
        rw [h1]
        exact ⟨_, finite_faces_faceLink hJD.1 _, rfl⟩
      obtain ⟨e, he⟩ := hLkN.exists_plEquiv_rel hDuN hLktr htr hpoly
      have hproper : IsProperBallPair m n Du (Du ∩ Dd) := by
        refine hLkpair.of_pairPLHomeomorphic inter_subset_left ⟨e.symm, fun x => ?_⟩
        have := he (e.symm.toHomeomorph x)
        rw [show (e.toHomeomorph (e.symm.toHomeomorph x) : E) = x from
          congrArg Subtype.val (e.toHomeomorph.apply_symm_apply x)] at this
        exact ⟨fun h => ⟨x.2, this.2 h.2⟩, fun h => ⟨(e.symm.toHomeomorph x).2, this.1 h.2⟩⟩
      obtain ⟨-, -, e', he'⟩ := hP m hnm E Du (Du ∩ Dd) hproper
      obtain ⟨Ψf, h1, h2, h3, -, h5⟩ := exists_localCollar hM.1.isClosed hBL e' hSt hStpoly
      refine ⟨Ψf, h1, fun y hy hyl => h2 y hy (hLk ▸ hyl), fun y hy _ t ht => ?_⟩
      have hA := h5 (Du ∩ Dd) n inter_subset_left he' y hy t ht
      have hy' : y ∈ coneSet u Du := by
        have := h3 y hy 0 ⟨le_rfl, zero_le_one⟩
        rwa [h1.zero y hy] at this
      rw [← htr] at hA
      exact ⟨fun h => (hA.1 ⟨h3 y hy t ht, h⟩).2, fun h => (hA.2 ⟨hy', h⟩).2⟩
    · -- a vertex off `D`: the open star misses `D`
      obtain ⟨Ψf, h1, h2, -, h4, -⟩ := exists_localCollar hM.1.isClosed hBL
        ((isPLBall_crossBall m).some.symm.trans hBL.ball.some) hSt hStpoly
      have huJD : u ∉ JD.space := hJD.2 ▸ huD
      have hoff : ∀ z ∈ coneSet u Du, z ∉ Du → z ∉ Dd := fun z hz hzD hzd => by
        have hzΛ : z ∈ Λ := coneSet_inter_subset_of_notMem hfD huJD
          ⟨hconeΛ hz, hJD.2 ▸ hzd⟩
        exact hzD (hΛC z hzΛ (hDdC hzd))
      refine ⟨Ψf, h1, fun y hy hyl => h2 y hy (hLk ▸ hyl), fun y hy hyl t ht => ?_⟩
      have hyl' := hLk ▸ hyl
      obtain ⟨hΨc, hΨD⟩ := h4 y hy hyl' t ht
      obtain ⟨hyc, hyD⟩ := h4 y hy hyl' 0 ⟨le_rfl, zero_le_one⟩
      rw [h1.zero y hy] at hyc hyD
      exact ⟨fun h => absurd h (hoff _ hΨc hΨD), fun h => absurd h (hoff _ hyc hyD)⟩
  choose! Ψf hΨ hΨfront hΨD using hloc
  refine ⟨V, fun u => (faceStar JL {u}).space, Ψf, φ, fun u hu => hΨ u hu, hφpl, hφ0, hφ1,
    fun u hu y hy hpos => ⟨(hφs u hu y hy hpos).1, fun t ht =>
      hΨfront u hu y (hφs u hu y hy hpos).1 (hφs u hu y hy hpos).2 t ht⟩,
    fun u hu y hy hpos t ht => hΨD u hu y hy
      (hφs u hu y ((hΨ u hu).subset hy) hpos).2 t ht⟩

/-! ### The assembly -/

section Assembly

/-- The embedding `x ↦ (x, 0)` of `E` in `E × ℝ`. -/
abbrev ι0 (x : E) : E × ℝ := (x, 0)

omit [FiniteDimensional ℝ E] in
theorem isPLOn_ι0 (s : Set E) : TauCeti.IsPLOn (ι0 (E := E)) s :=
  isPLOn_continuousAffineMap (ContinuousLinearMap.inl ℝ E ℝ).toContinuousAffineMap s |>.congr
    fun _ _ => rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem injective_ι0 : Function.Injective (ι0 (E := E)) := fun _ _ h => congrArg Prod.fst h

/-- The apex `(0, 1)`. -/
abbrev apexV : E × ℝ := ((0 : E), (1 : ℝ))

omit [FiniteDimensional ℝ E] in
theorem coneSet_apexV_point {S : Set E} {z : E × ℝ} :
    z ∈ coneSet apexV (ι0 '' S) ↔ ∃ y ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, z = (t • y, 1 - t) := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    exact ⟨y, hy, t, ht, by simp [ι0, apexV]⟩
  · rintro ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, t, ht, by simp [ι0, apexV]⟩

omit [FiniteDimensional ℝ E] in
theorem isConeInjective_apexV (S : Set E) : IsConeInjective apexV (ι0 '' S) := by
  rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ t ht t' ht' he
  simp only [ι0, apexV, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_eq_mul, mul_one,
    Prod.mk.injEq] at he
  have htt : t = t' := by linarith [he.2]
  subst htt
  rcases eq_or_ne t 0 with h0 | h0
  · exact Or.inl ⟨h0, h0⟩
  · exact Or.inr ⟨rfl, by rw [smul_right_injective E h0 he.1]⟩

omit [FiniteDimensional ℝ E] in
theorem image_ι0_inter_coneSet {P S : Set E} (hSP : S ⊆ P) :
    ι0 '' P ∩ coneSet apexV (ι0 '' S) = ι0 '' S := by
  ext z
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hz⟩
    obtain ⟨y, hy, t, ht, he⟩ := coneSet_apexV_point.1 hz
    simp only [ι0, Prod.mk.injEq] at he
    have : t = 1 := by linarith [he.2]
    subst this
    rw [one_smul] at he
    exact ⟨y, hy, by rw [he.1]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hSP hy, rfl⟩, coneSet_apexV_point.2 ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩

omit [FiniteDimensional ℝ E] in
theorem isStdBallPair_self {k : ℕ} {X : Set (E × ℝ)} (hX : IsPLBallE k X) :
    IsStdBallPair k k X X := by
  obtain ⟨c⟩ := isPLBall_crossBall k
  obtain ⟨eX⟩ := hX
  refine ⟨le_rfl, subset_rfl, c.symm.trans eX, fun x => ?_⟩
  simp only [coordSub, mem_ofPred_eq]
  exact ⟨fun _ i hi => absurd i.2 (by omega), fun _ => Subtype.coe_prop _⟩

end Assembly

/-- **The pair collar** (`PairCollarStmt`), from `Pₙ` in codimension `≥ 3`. -/
theorem pairCollarStmt_of {q n : ℕ} (hP : UnknotBallStmt n) (hq : n + 3 ≤ q) :
    PairCollarStmt (q + 1) (n + 1) := by
  intro E _ _ _ P D h _
  classical
  -- `P₀ = P × 0` and its boundary
  have hPball : IsPLBallE (q + 1) P := h.1.1
  have hPpoly : IsCompactPolyhedron P := hPball.isPLManifold.1
  set P₀ : Set (E × ℝ) := ι0 '' P with hP₀def
  set D₀ : Set (E × ℝ) := ι0 '' D with hD₀def
  set L₀ : Set (E × ℝ) := ι0 '' plBoundary (q + 1) P with hL₀def
  set eι : PLEquiv P P₀ := PLEquiv.ofInjOn' hPpoly (isPLOn_ι0 P) injective_ι0.injOn rfl
  have heι : ∀ x : P, (eι.toHomeomorph x : E × ℝ) = ι0 (x : E) := fun x => by simp [eι]
  have hP₀ball : IsPLBallE (q + 1) P₀ := hPball.of_plEquiv eι
  have hP₀poly : IsCompactPolyhedron P₀ := hP₀ball.isPLManifold.1
  have hLP : plBoundary (q + 1) P ⊆ P := plBoundary_subset _ _
  have hbP₀ : plBoundary (q + 1) P₀ = L₀ := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := plBoundary_subset _ _ hz
      have := (PLEquiv.image_plBoundary hPball eι ⟨x, hx⟩).1 (by rw [heι]; exact hz)
      exact ⟨x, this, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have := (PLEquiv.image_plBoundary hPball eι ⟨x, hLP hx⟩).2 hx
      rwa [heι] at this
  have hL₀sph : IsPLSphere q L₀ := by
    rw [← hbP₀]; exact hP₀ball.isPLSphere_plBoundary
  have hL₀poly : IsCompactPolyhedron L₀ := by
    obtain ⟨eL⟩ := hL₀sph
    exact eL.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (q + 1))
  -- the pair `(P₀, D₀)`
  have hD₀P₀ : D₀ ⊆ P₀ := image_mono h.1.2.2
  have hpair₀ : IsProperBallPair (q + 1) (n + 1) P₀ D₀ := by
    refine h.of_pairPLHomeomorphic hD₀P₀ ⟨eι, fun x => ?_⟩
    rw [heι]
    exact ⟨fun ⟨y, hy, he⟩ => injective_ι0 he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  -- the cone `B = v * L₀` and the sphere `M = P₀ ∪ B`
  set Bc : Set (E × ℝ) := coneSet apexV L₀ with hBcdef
  have hinj : IsConeInjective apexV L₀ := isConeInjective_apexV _
  have hBball : IsPLBallE (q + 1) Bc := hL₀sph.isPLBall_coneSet hinj
  have hbB : plBoundary (q + 1) Bc = L₀ := plBoundary_coneSet hL₀sph hinj
  have hPB : P₀ ∩ Bc = L₀ := image_ι0_inter_coneSet hLP
  set M : Set (E × ℝ) := P₀ ∪ Bc with hMdef
  have hMsph : IsPLSphere (q + 1) M := by
    have := (isStdBallPair_self hP₀ball).isStdSpherePair_union (isStdBallPair_self hBball)
      (by rw [hPB, hbP₀]) (by rw [hbB, hbP₀]) (by rw [hbB, hbP₀, inter_eq_right.2 (by
        rw [← hbP₀]; exact plBoundary_subset _ _), inter_eq_right.2 (by
          rw [← hbB]; exact plBoundary_subset _ _)])
    obtain ⟨-, -, e, -⟩ := this
    exact (isPLSphere_crossSphere (q + 1)).of_plEquiv e
  have hM : IsPLManifold (q + 1) M := hMsph.isPLManifold
  have hint : Bc ∩ plManifoldBoundary q M = ∅ := by
    rw [hMsph.plManifoldBoundary_eq_empty, inter_empty]
  have hBM : Bc ⊆ M := subset_union_right
  -- `cl(M − B) = P₀`
  have hBC1 : BallComplementIn (q + 1) := ballComplementStmt_iff.1 ballComplementStmt (q + 1)
  obtain ⟨-, -, hCB⟩ := hBC1 (E × ℝ) M Bc hMsph hBball hBM
  have hC : closure (M \ Bc) = P₀ := by
    have hMB : M \ Bc ⊆ P₀ := fun z hz => hz.1.resolve_right hz.2
    refine Subset.antisymm (closure_minimal hMB hP₀poly.isClosed) fun z hz => ?_
    by_cases hzB : z ∈ Bc
    · have : z ∈ plBoundary (q + 1) Bc := by rw [hbB, ← hPB]; exact ⟨hz, hzB⟩
      rw [← hCB] at this
      exact this.1
    · exact subset_closure ⟨Or.inl hz, hzB⟩
  have hbd : plBoundary (q + 1) (closure (M \ Bc)) = plBoundary (q + 1) Bc := by
    rw [hC, hbP₀, hbB]
  -- the local pair collars and the push
  have hBC : BallComplementIn q := ballComplementStmt_iff.1 ballComplementStmt q
  obtain ⟨V, St, Ψf, φ, hloc, hpl, hφ0, hsum, hsupp, hD⟩ := hasLocalCollars_pair hBC hP hq hM
    hBball hBM hint (by rw [hC]; exact hpair₀) hbd
  rw [hC, hbB] at hloc hsupp
  rw [hbB] at hpl hφ0 hsum
  set αf : (E × ℝ) × ℝ → E × ℝ := fun p => (p.1.1, p.2) with hαdef
  have hext : ExtCollar P₀ L₀ αf := by
    refine ⟨hP₀poly, hL₀poly, by rw [← hbP₀]; exact plBoundary_subset _ _, ?_, ?_, ?_, ?_⟩
    · exact (isPLOn_continuousAffineMap (((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ)
        ).toContinuousAffineMap _).congr fun _ _ => rfl
    · rintro ⟨_, t⟩ ⟨⟨y, -, rfl⟩, -⟩ ⟨_, t'⟩ ⟨⟨y', -, rfl⟩, -⟩ he
      simp only [hαdef, ι0, Prod.mk.injEq] at he
      rw [he.1, he.2]
    · rintro _ ⟨y, -, rfl⟩; rfl
    · rintro ⟨_, t⟩ ⟨⟨y, -, rfl⟩, -⟩ ⟨x, -, hx⟩
      simp only [hαdef, ι0, Prod.mk.injEq] at hx
      exact hx.2.symm
  obtain ⟨G, hG, hGD⟩ := exists_plEquiv_union_collar_pair hext V St Ψf φ hloc hpl hφ0 hsum hsupp
    D₀ hD₀P₀ hD
  -- the target sets
  have hPtarget : P₀ ∪ αf '' (L₀ ×ˢ Icc 0 1) = extCollar P (plBoundary (q + 1) P) := by
    congr 1
    ext z
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
      exact ⟨hy, ht⟩
    · rintro ⟨hy, ht⟩
      exact ⟨(ι0 z.1, z.2), ⟨⟨z.1, hy, rfl⟩, ht⟩, rfl⟩
  have hDtarget : D₀ ∪ αf '' ((L₀ ∩ D₀) ×ˢ Icc 0 1) = extCollar D (plBoundary (n + 1) D) := by
    congr 1
    have hLD : L₀ ∩ D₀ = ι0 '' plBoundary (n + 1) D := by
      rw [← h.2, image_inter injective_ι0, inter_comm]
    rw [hLD]
    ext z
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
      exact ⟨hy, ht⟩
    · rintro ⟨hy, ht⟩
      exact ⟨(ι0 z.1, z.2), ⟨⟨z.1, hy, rfl⟩, ht⟩, rfl⟩
  set Φ : PLEquiv P (extCollar P (plBoundary (q + 1) P)) := eι.trans (G.cast rfl hPtarget)
  have hΦ : ∀ x : P, (Φ.toHomeomorph x : E × ℝ) = G.toHomeomorph (eι.toHomeomorph x) := fun x =>
    PLEquiv.cast_apply _ _ _ _
  have hΦb : ∀ x (hx : x ∈ plBoundary (q + 1) P), (Φ.toHomeomorph ⟨x, hLP hx⟩ : E × ℝ) = (x, 1) := by
    intro x hx
    rw [hΦ]
    have h1 := hG (ι0 x) ⟨x, hx, rfl⟩
    have h2 : eι.toHomeomorph ⟨x, hLP hx⟩ = ⟨ι0 x, (hext.subset ⟨x, hx, rfl⟩)⟩ :=
      Subtype.ext (heι _)
    rw [h2, h1]
  refine ⟨Φ, fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [hΦ, ← hDtarget]
    have := hGD _ (eι.toHomeomorph x).2
    rw [this, heι]
    exact ⟨fun ⟨y, hy, he⟩ => injective_ι0 he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  · rw [hΦb x hx]
  · have hmem := (Φ.toHomeomorph x).2
    rw [PairCollar.mem_extCollar] at hmem
    rcases hmem with ⟨-, h0⟩ | ⟨hy, -, -⟩
    · rw [hx] at h0; norm_num at h0
    · have he : Φ.toHomeomorph x = Φ.toHomeomorph ⟨_, hLP hy⟩ := by
        apply Subtype.ext
        rw [hΦb _ hy]
        exact Prod.ext rfl hx
      have := congrArg Subtype.val (Φ.toHomeomorph.injective he)
      rw [this]
      exact hy

end UKCollar

/-- **C4, unconditionally** (`PairNbhdStmt (n + 1)` from `Pₙ` and `Sₙ`): the boundary step by an
external collar (`PairNbhdCollar.lean`), with `s0PairStmt` and the pair collar
`UKCollar.pairCollarStmt_of`. -/
theorem pairNbhdStmt_all (n : ℕ) (hP : UnknotBallStmt n) (hS : UnknotSphereStmt n) :
    PairNbhdStmt (n + 1) :=
  pairNbhdStmt_of_S0 s0PairStmt (fun _ hPn _ hq => UKCollar.pairCollarStmt_of hPn hq) n hP hS

end TopComb
