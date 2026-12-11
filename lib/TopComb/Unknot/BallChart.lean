module

public import TopComb.Unknot.BallLocal
public import TopComb.Unknot.ConeBall
public import TopComb.Unknot.NbhdFn

@[expose] public section

/-!
# Local collars of the boundary of a ball in a manifold

Let `B` be a PL `(m+1)`-ball in a PL `(m+1)`-manifold `M`, off `∂M`, and let `C = cl(M − B)`.
Assume `BallComplementStmt` in dimension `m`. Then `∂B` has local collars in `C` over the closed
vertex stars of a triangulation, with a subordinate PL partition of unity
(`TopComb.UKCollar.hasLocalCollars_of_ball`). With `TopComb.UKCollar.exists_plEquiv_union_collar`,
this absorbs any external collar of `∂B` into `C`.

## Route

* Triangulate `M` with `B` and `∂B` full. At a vertex `u ∈ ∂B` the link `Λ` is a PL `m`-sphere
  and `Λ ∩ B` a PL `m`-ball. By `BallComplementStmt` in dimension `m`, `D = cl(Λ − B)` is a PL
  `m`-ball with `∂D = Λ ∩ ∂B`, and `C ∩ st(u) = u * D` (`TopComb.UKCollar.ballLink_structure`).
* The cone `u * D` is the half cross-polytope `HB = crossBall (m+1) ∩ {x₀ ≥ 0}`, with `u` at the
  pole. The face `st(u, ∂B) = u * ∂D` is the upper hemisphere `G` of `crossSphere (m+1)`, and
  `HB = 0 * G` is a linear cone. So the collar of `G` in `HB` is the shell product of
  `TopComb.UKCollar.shellMap` restricted to `G`.
* The partition of unity is made of derived weights (`repOf`) of the triangulation of `∂B`.
-/

noncomputable section

open Set Topology TauCeti Geometry TopComb TopComb.RegNbhd

namespace TopComb

namespace UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local structure of `(M, B)` at a vertex `u` of `∂B`, with link `Λ` and outer link `D`. -/
structure BallLink (M B : Set E) (m : ℕ) (u : E) (Λ D : Set E) : Prop where
  sphere : IsPLSphere m Λ
  notMem : u ∉ Λ
  inj : IsConeInjective u Λ
  star : coneSet u Λ ⊆ M
  nhds : ∀ y ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, coneSet u Λ ∈ 𝓝[M] (t • y + (1 - t) • u)
  ball : IsPLBallE m D
  bd : plBoundary m D = Λ ∩ plBoundary (m + 1) B
  DΛ : D ⊆ Λ
  compl : closure (M \ B) ∩ coneSet u Λ = coneSet u D
  bdry : plBoundary (m + 1) B ∩ coneSet u Λ = insert u (coneSet u (Λ ∩ plBoundary (m + 1) B))

/-- **The link structure at a vertex of `∂B`** (`BallComplementStmt` in dimension `m`, on the link
sphere). -/
theorem ballLink_structure [DecidableEq E] {m : ℕ} (hBC : BallComplementIn m) {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅) {K JB JL : SimplicialComplex ℝ E}
    (hK : Triangulates K M) (hJB : Triangulates JB B) (hJL : Triangulates JL (plBoundary (m + 1) B))
    (hfB : IsFullIn JB K) (hfL : IsFullIn JL K) {u : E} (hu : u ∈ JL.vertices) :
    BallLink M B m u (faceLink K {u}).space (closure ((faceLink K {u}).space \ B)) ∧
      (faceStar JL {u}).space =
        insert u (coneSet u ((faceLink K {u}).space ∩ plBoundary (m + 1) B)) ∧
      (faceLink JL {u}).space = (faceLink K {u}).space ∩ plBoundary (m + 1) B := by
  set Λ := (faceLink K {u}).space with hΛdef
  set L := plBoundary (m + 1) B with hLdef
  have hLB : L ⊆ B := plBoundary_subset _ _
  have huL : u ∈ L := hJL.2 ▸ JL.vertices_subset_space hu
  have huB : u ∈ B := hLB huL
  have huJL : u ∈ JL.space := hJL.2 ▸ huL
  have huK : u ∈ K.vertices := SimplicialComplex.mem_vertices.2 (hfL.1 (SimplicialComplex.mem_vertices.1 hu))
  have huM : u ∉ plManifoldBoundary m M := fun h =>
    (eq_empty_iff_forall_notMem.1 hint) u ⟨huB, h⟩
  have hΛs : IsPLSphere m Λ := hM.isPLSphere_vertexLink_of_notMem hK huK huM
  have hΛne : Λ.Nonempty := hΛs.nonempty
  have huΛ : u ∉ Λ := notMem_space_faceLink
  have hinj : IsConeInjective u Λ := isConeInjective_faceLink
  have hstar : coneSet u Λ ⊆ M := by
    rw [← space_faceStar_singleton huK hΛne, ← hK.2]
    exact SimplicialComplex.space_mono (faceStar_le K _)
  have hnhds : ∀ y ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, coneSet u Λ ∈ 𝓝[M] (t • y + (1 - t) • u) :=
    fun y hy t ht => hK.2 ▸ coneSet_mem_nhdsWithin_of_lt hK.1 huK hΛne hy ht.1 ht.2
  -- the trace on `B`
  have huJB : u ∈ JB.space := hJB.2 ▸ huB
  have huJBv : u ∈ JB.vertices := hfB.mem_vertices huK huJB
  have hΛB : (faceLink JB {u}).space = Λ ∩ B := by rw [hfB.space_faceLink huJB, hJB.2]
  have hΛBball : IsPLBallE m (Λ ∩ B) := by
    rw [← hΛB, hB.isPLManifold.isPLBall_vertexLink_iff hJB huJBv, hB.plManifoldBoundary_eq]
    exact huL
  have hBcone : coneSet u Λ ∩ B = coneSet u (Λ ∩ B) := by
    have := hfB.coneSet_inter huJB (by rw [hJB.2]; exact isPLBall_nonempty hΛBball)
    rwa [hJB.2] at this
  have hinjB : IsConeInjective u (Λ ∩ B) := fun y hy y' hy' t ht t' ht' h =>
    hinj y hy.1 y' hy'.1 t ht t' ht' h
  have hconeBall : IsPLBallE (m + 1) (coneSet u (Λ ∩ B)) := hΛBball.isPLBall_coneSet hinjB
  -- the complement in the link
  obtain ⟨hDball, hDbd, hDint⟩ := hBC E Λ (Λ ∩ B) hΛs hΛBball inter_subset_left
  have hDeq : closure (Λ \ (Λ ∩ B)) = closure (Λ \ B) := by rw [sdiff_self_inter]
  rw [hDeq] at hDball hDbd hDint
  set D := closure (Λ \ B) with hDdef
  have hΛc : IsClosed Λ := hΛs.isCompact.isClosed
  have hDΛ : D ⊆ Λ := closure_minimal sdiff_subset hΛc
  -- local boundary: points of the open cone over `Λ ∩ B`
  have hlocal : ∀ y ∈ Λ ∩ B, ∀ t ∈ Ioo (0 : ℝ) 1,
      (t • y + (1 - t) • u ∈ L ↔ y ∈ plBoundary m (Λ ∩ B)) := by
    intro y hy t ht
    have hw : t • y + (1 - t) • u ∈ coneSet u (Λ ∩ B) := ⟨y, hy, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    have hN : coneSet u (Λ ∩ B) ∈ 𝓝[B] (t • y + (1 - t) • u) := by
      rw [← hBcone]
      exact Filter.inter_mem (nhdsWithin_mono _ hBM (hnhds y hy.1 t ⟨ht.1.le, ht.2⟩))
        self_mem_nhdsWithin
    rw [← mem_plBoundary_coneSet_iff hΛBball hinjB hy ht.1 ht.2, ← hconeBall.plManifoldBoundary_eq,
      hLdef, ← hB.plManifoldBoundary_eq]
    exact (mem_plManifoldBoundary_iff_of_mem_nhdsWithin (by
      rw [← hBcone]; exact inter_subset_right) hw hN).symm
  -- `Λ ∩ L = ∂(Λ ∩ B)`
  have hLc : IsClosed L := (hJL.isCompactPolyhedron).isClosed
  have hΛL : Λ ∩ L = plBoundary m (Λ ∩ B) := by
    ext y
    constructor
    · rintro ⟨hyΛ, hyL⟩
      have hyB : y ∈ Λ ∩ B := ⟨hyΛ, hLB hyL⟩
      refine (hlocal y hyB (1 / 2) ⟨by norm_num, by norm_num⟩).1 ?_
      have := segment_mem_of_full hfL huJL hyΛ (hJL.2 ▸ hyL) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [hJL.2] at this
    · intro hy
      have hyB : y ∈ Λ ∩ B := plBoundary_subset _ _ hy
      refine ⟨hyB.1, ?_⟩
      have hlim : Filter.Tendsto (fun t : ℝ => t • y + (1 - t) • u) (𝓝[<] 1) (𝓝 y) := by
        have hc : Continuous (fun t : ℝ => t • y + (1 - t) • u) := by fun_prop
        have := hc.tendsto 1
        simp only [one_smul, sub_self, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine hLc.mem_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact (hlocal y hyB t ht).2 hy
  -- `L ∩ st(u)`
  have hLcone : L ∩ coneSet u Λ = insert u (coneSet u (Λ ∩ L)) := by
    have := coneSet_inter_eq_insert hfL huJL hΛne
    rw [hJL.2] at this
    rwa [inter_comm] at this
  -- `C ∩ st(u) = u * D`
  have hBC' : B ∩ closure (M \ B) = L := inter_closure_sdiff_eq hM hB hBM hint
  have hcompl : closure (M \ B) ∩ coneSet u Λ = coneSet u D := by
    ext w
    constructor
    · rintro ⟨hwC, y, hyΛ, t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        obtain ⟨d, hd⟩ : D.Nonempty := isPLBall_nonempty hDball
        exact ⟨d, hd, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      by_cases hwB : t • y + (1 - t) • u ∈ B
      · have hwL : t • y + (1 - t) • u ∈ L := hBC' ▸ ⟨hwB, hwC⟩
        have hmem : t • y + (1 - t) • u ∈ insert u (coneSet u (Λ ∩ L)) := by
          rw [← hLcone]; exact ⟨hwL, ⟨y, hyΛ, t, ht, rfl⟩⟩
        rcases hmem with h | ⟨y', hy', t', ht', he⟩
        · -- the point is the apex: then `t = 0`
          have := hinj y hyΛ y hyΛ t ht 0 ⟨le_rfl, zero_le_one⟩ (by rw [h]; simp)
          rcases this with h1 | h1
          · exact absurd h1.1 h0.ne'
          · exact absurd h1.1 h0.ne'
        · rcases hinj y hyΛ y' hy'.1 t ht t' ht' he with h1 | h1
          · exact absurd h1.1 h0.ne'
          · rw [h1.2]
            have hy'D : y' ∈ D := by
              rw [hΛL, ← hDint] at hy'
              exact hy'.1
            exact ⟨y', hy'D, t, ht, rfl⟩
      · have hyB : y ∉ B := fun hyB => hwB (by
          have : t • y + (1 - t) • u ∈ coneSet u Λ ∩ B := by
            rw [hBcone]; exact ⟨y, ⟨hyΛ, hyB⟩, t, ht, rfl⟩
          exact this.2)
        exact ⟨y, subset_closure ⟨hyΛ, hyB⟩, t, ht, rfl⟩
    · rintro ⟨y, hyD, t, ht, rfl⟩
      have hyΛ : y ∈ Λ := hDΛ hyD
      refine ⟨?_, ⟨y, hyΛ, t, ht, rfl⟩⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        simp only [zero_smul, sub_zero, one_smul, zero_add]
        exact (hBC'.symm ▸ huL : u ∈ B ∩ closure (M \ B)).2
      by_cases hyB : y ∈ B
      · -- `y ∈ D ∩ (Λ ∩ B) = ∂(Λ ∩ B) = Λ ∩ L`
        have hyL : y ∈ Λ ∩ L := by rw [hΛL, ← hDint]; exact ⟨hyD, hyΛ, hyB⟩
        have hwL : t • y + (1 - t) • u ∈ L := by
          have := segment_mem_of_full hfL huJL hyL.1 (hJL.2 ▸ hyL.2) ht
          rwa [hJL.2] at this
        exact (hBC'.symm ▸ hwL : _ ∈ B ∩ closure (M \ B)).2
      · refine subset_closure ⟨hstar ⟨y, hyΛ, t, ht, rfl⟩, fun hwB => hyB ?_⟩
        have : t • y + (1 - t) • u ∈ coneSet u Λ ∩ B := ⟨⟨y, hyΛ, t, ht, rfl⟩, hwB⟩
        rw [hBcone] at this
        obtain ⟨y', hy', t', ht', he⟩ := this
        rcases hinj y hyΛ y' hy'.1 t ht t' ht' he with h1 | h1
        · exact absurd h1.1 h0.ne'
        · exact h1.2 ▸ hy'.2
  refine ⟨⟨hΛs, huΛ, hinj, hstar, hnhds, hDball, ?_, hDΛ, hcompl, hLcone⟩, ?_, ?_⟩
  · rw [hDbd, hΛL]
  · rw [faceStar_space_eq_insert hu, hfL.space_faceLink huJL, hJL.2]
  · rw [hfL.space_faceLink huJL, hJL.2]

/-! ### The model: the half cross-polytope and its upper hemisphere -/

section Model

variable {m : ℕ}

/-- The upper hemisphere `G = crossSphere (m+1) ∩ {x₀ ≥ 0}`. -/
def upperG (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | x ∈ crossSphere (m + 1) ∧ 0 ≤ x 0}

theorem cone_point_zero {y : Fin (m + 1) → ℝ} (hy : y 0 = 0) (t : ℝ) :
    (pole m + t • (y - pole m)) 0 = 1 - t := by
  simp [pole, hy, sub_eq_add_neg]

theorem l1Norm_cone_point {y : Fin (m + 1) → ℝ} (hy : y 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    l1Norm (pole m + t • (y - pole m)) = (1 - t) + t * l1Norm y := by
  rw [l1Norm_succ, l1Norm_succ, cone_point_zero hy, hy, abs_zero, zero_add,
    abs_of_nonneg (by linarith [ht.2]), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pole,
    Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero, zero_add, abs_mul, abs_of_nonneg ht.1]

theorem isCell_halfCrossBall : IsConvexCell (halfCrossBall m) := by
  have : halfCrossBall m = crossBall (m + 1) ∩ {x | (-(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (m + 1) => ℝ) 0)).toContinuousAffineMap x ≤ 0} := by
    ext x
    simp [halfCrossBall]
  rw [this]
  exact (isCell_crossBall _).inter (isConvexPolyhedron_setOf_le _)

/-- The shell product maps `G × [0,1]` into the half cross-polytope. -/
theorem shellMap_mem_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {p : (Fin (m + 1) → ℝ) × ℝ}
    (hp : p ∈ upperG m ×ˢ Icc (0 : ℝ) 1) : shellMap ε p ∈ halfCrossBall m := by
  have hmem := shellMap_mem hε0.le hε1.le (p := p) ⟨hp.1.1, hp.2⟩
  refine ⟨mem_crossBall.2 hmem.2, ?_⟩
  have hs := shellMap_sign hε0 hε1.le (p := p) 0
  show 0 ≤ shellMap ε p 0
  rcases hp.1.2.eq_or_lt with h | h
  · rw [← h, sign_zero, sign_eq_zero_iff] at hs; rw [hs]
  · rw [sign_pos h, sign_eq_one_iff] at hs; exact hs.le

/-- The open part of the shell region is covered by the shell product of `G`. -/
theorem exists_shellMap_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ halfCrossBall m) (hε : ε < l1Norm x) :
    ∃ p ∈ upperG m ×ˢ Icc (0 : ℝ) 1, shellMap ε p = x := by
  have hxs : x ∈ crossShell (m + 1) ε := ⟨hε.le, mem_crossBall.1 hx.1⟩
  obtain ⟨hy, hs⟩ := shellInv_mem hε0 hε1 hxs
  refine ⟨shellInv ε x, ⟨⟨hy, ?_⟩, hs⟩, shellMap_shellInv hε0 hε1 hxs⟩
  have := shellMap_sign hε0 hε1.le (p := shellInv ε x) 0
  rw [shellMap_shellInv hε0 hε1 hxs] at this
  have hx0 : 0 ≤ x 0 := hx.2
  rcases hx0.eq_or_lt with h | h
  · rw [← h, sign_zero] at this
    exact (sign_eq_zero_iff.1 this.symm).ge
  · rw [sign_pos h] at this
    exact (sign_eq_one_iff.1 this.symm).le

end Model

/-! ### The cone chart at a vertex of `∂B` -/

/-- **The cone chart.** For the local structure at `u`, the cone `u * D` is the half
cross-polytope: a PL homeomorphism `Φ` (given by ambient maps `Φf`, `Φg`) sends the pole to `u`,
the upper hemisphere `G` onto `St = u * (Λ ∩ ∂B) ∪ {u}`, and points with `x₀ > 0` into the part of
`u * D` where it is a neighbourhood in `C`. -/
theorem exists_coneChart {m : ℕ} {M B : Set E} (hMc : IsClosed M) {u : E} {Λ D : Set E}
    (hBL : BallLink M B m u Λ D) (h : PLEquiv (crossBall m) D) :
    ∃ Φf : (Fin (m + 1) → ℝ) → E, ∃ Φg : E → (Fin (m + 1) → ℝ),
      TauCeti.IsPLOn Φf (halfCrossBall m) ∧ TauCeti.IsPLOn Φg (coneSet u D) ∧
      MapsTo Φf (halfCrossBall m) (coneSet u D) ∧ MapsTo Φg (coneSet u D) (halfCrossBall m) ∧
      (∀ x ∈ halfCrossBall m, Φg (Φf x) = x) ∧ (∀ y ∈ coneSet u D, Φf (Φg y) = y) ∧
      (∀ x ∈ halfCrossBall m,
        (Φf x ∈ insert u (coneSet u (Λ ∩ plBoundary (m + 1) B)) ↔ x ∈ upperG m)) ∧
      (∀ x ∈ upperG m, x 0 = 0 → Φf x ∈ Λ ∩ plBoundary (m + 1) B) ∧
      (∀ x ∈ halfCrossBall m, 0 < x 0 → coneSet u D ∈ 𝓝[closure (M \ B)] (Φf x)) ∧
      (∀ x ∈ halfCrossBall m, 0 < x 0 → Φf x ∉ D) ∧
      ∀ (A : Set E) (k : ℕ), A ⊆ D → h.MapsPair (coordSub m k) A →
        ∀ x ∈ halfCrossBall m, (Φf x ∈ coneSet u A ↔ x ∈ coordSub (m + 1) (k + 1)) := by
  set g : PLEquiv (equatorDisc m) D := (plEquivEquatorDisc m).symm.trans h
  have hinjD : IsConeInjective u D := fun y hy y' hy' t ht t' ht' he =>
    hBL.inj y (hBL.DΛ hy) y' (hBL.DΛ hy') t ht t' ht' he
  have hBd : IsCompact (equatorDisc m) := by
    rw [← image_consZero_crossBall]
    exact (isCompact_crossBall m).image (consZero m).continuous
  have hhPL : TauCeti.IsPLOn (fun z : Fin (m + 1) → ℝ => -z 0) univ :=
    (isPLOn_continuousAffineMap (-(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (m + 1) => ℝ) 0)).toContinuousAffineMap univ).congr fun z _ => by simp
  obtain ⟨Φ, hΦ⟩ := exists_plEquiv_coneSet_of_model (D := halfCrossBall m) (b := pole m)
    halfCrossBall_eq_cone isCell_halfCrossBall.isCompactPolyhedron hBd hhPL
    (fun y hy t _ => by
      have hy0 : y 0 = 0 := hy.2
      simp [pole, hy0]) g hinjD
  obtain ⟨Φf, Φg, hΦf, hΦg, hΦfM, hΦgM, hgf, hfg, hΦfe, -⟩ := exists_maps' Φ
  -- the formula
  have hform : ∀ y (hy : y ∈ equatorDisc m), ∀ t ∈ Icc (0 : ℝ) 1,
      Φf (pole m + t • (y - pole m)) = t • (g.toHomeomorph ⟨y, hy⟩ : E) + (1 - t) • u := by
    intro y hy t ht
    have hz : pole m + t • (y - pole m) ∈ halfCrossBall m :=
      halfCrossBall_eq_cone ▸ ⟨y, hy, t, ht, rfl⟩
    rw [hΦfe _ hz, hΦ y hy t ht hz]
  -- the boundary of `D` through `g`
  have hgbd : ∀ y (hy : y ∈ equatorDisc m),
      ((g.toHomeomorph ⟨y, hy⟩ : E) ∈ plBoundary m D ↔ y ∈ crossSphere (m + 1)) := by
    intro y hy
    set x := (plEquivEquatorDisc m).toHomeomorph.symm ⟨y, hy⟩
    have hx : consZero m x = y := by
      have := (plEquivEquatorDisc m).toHomeomorph.apply_symm_apply ⟨y, hy⟩
      rw [← plEquivEquatorDisc_apply]
      exact congrArg Subtype.val this
    show (h.toHomeomorph x : E) ∈ plBoundary m D ↔ _
    rw [PLEquiv.mapsPair_crossSphere_plBoundary h x, mem_crossSphere, mem_crossSphere, ← hx,
      l1Norm_consZero]
  have hSig : plBoundary m D = Λ ∩ plBoundary (m + 1) B := hBL.bd
  refine ⟨Φf, Φg, hΦf, hΦg, hΦfM, hΦgM, hgf, hfg, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · -- off the link
    intro x hx hx0 hxD
    obtain ⟨y, hy, t, ht, rfl⟩ := halfCrossBall_eq_cone.subset hx
    have hy0 : y 0 = 0 := hy.2
    rw [cone_point_zero hy0] at hx0
    rw [hform y hy t ht] at hxD
    have hgD := (g.toHomeomorph ⟨y, hy⟩).2
    rcases hinjD _ hgD _ hxD t ht 1 ⟨zero_le_one, le_rfl⟩ (by simp) with h1 | h1
    · linarith [h1.2]
    · linarith [h1.1]
  · -- the pair clause
    intro A k hAD hA x hx
    obtain ⟨y, hy, t, ht, rfl⟩ := halfCrossBall_eq_cone.subset hx
    have hy0 : y 0 = 0 := hy.2
    rw [hform y hy t ht]
    have hgD := (g.toHomeomorph ⟨y, hy⟩).2
    set x' := (plEquivEquatorDisc m).toHomeomorph.symm ⟨y, hy⟩
    have hx' : consZero m x' = y := by
      have := (plEquivEquatorDisc m).toHomeomorph.apply_symm_apply ⟨y, hy⟩
      rw [← plEquivEquatorDisc_apply]
      exact congrArg Subtype.val this
    have hgA : (g.toHomeomorph ⟨y, hy⟩ : E) ∈ A ↔ y ∈ coordSub (m + 1) (k + 1) := by
      show (h.toHomeomorph x' : E) ∈ A ↔ _
      rw [hA x', ← hx']
      simp only [coordSub, mem_ofPred_eq]
      constructor
      · intro hc i hi
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp at hi
        · rw [consZero_apply_succ]; exact hc j (by simp at hi; omega)
      · intro hc j hj
        have := hc j.succ (by simp; omega)
        rwa [consZero_apply_succ] at this
    have hAne : A.Nonempty := ⟨_, (hA ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩).2
      (fun i _ => rfl)⟩
    have hcone : pole m + t • (y - pole m) ∈ coordSub (m + 1) (k + 1) ↔
        t = 0 ∨ y ∈ coordSub (m + 1) (k + 1) := by
      simp only [coordSub, mem_ofPred_eq]
      have hcoord : ∀ i : Fin (m + 1), k + 1 ≤ (i : ℕ) →
          (pole m + t • (y - pole m)) i = t * y i := fun i hi => by
        have hi0 : i ≠ 0 := fun h0 => by rw [h0] at hi; simp at hi
        simp [pole, Pi.single_eq_of_ne hi0]
      constructor
      · intro hc
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · refine Or.inr fun i hi => ?_
          have := hc i hi
          rw [hcoord i hi] at this
          exact (mul_eq_zero.1 this).resolve_left ht0
      · rintro (rfl | hc) i hi
        · rw [hcoord i hi, zero_mul]
        · rw [hcoord i hi, hc i hi, mul_zero]
    rw [hcone, ← hgA]
    constructor
    · rintro ⟨a, ha, t', ht', he⟩
      rcases hinjD _ hgD _ (hAD ha) t ht t' ht' he with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr (h1.2 ▸ ha)
    · rintro (rfl | hgy)
      · obtain ⟨a, ha⟩ := hAne
        exact ⟨a, ha, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · exact ⟨_, hgy, t, ht, rfl⟩
  · intro x hx
    obtain ⟨y, hy, t, ht, rfl⟩ := halfCrossBall_eq_cone.subset hx
    have hgD := (g.toHomeomorph ⟨y, hy⟩).2
    rw [hform y hy t ht]
    have hG : pole m + t • (y - pole m) ∈ upperG m ↔ t = 0 ∨ y ∈ crossSphere (m + 1) := by
      have hy0 : y 0 = 0 := hy.2
      simp only [upperG, mem_ofPred_eq, mem_crossSphere, l1Norm_cone_point hy0 ht,
        cone_point_zero hy0]
      constructor
      · rintro ⟨h1, -⟩
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · exact Or.inr (by
            have : t * (l1Norm y - 1) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h
            · exact absurd h ht0
            · linarith)
      · rintro (rfl | h1)
        · exact ⟨by ring, by norm_num⟩
        · exact ⟨by rw [h1]; ring, by linarith [ht.2]⟩
    rw [hG, ← hgbd y hy, hSig]
    constructor
    · rintro (he | ⟨σ, hσ, t', ht', he⟩)
      · left
        have := hBL.inj _ (hBL.DΛ hgD) _ (hBL.DΛ hgD) t ht 0 ⟨le_rfl, zero_le_one⟩
          (by rw [he]; simp)
        rcases this with h1 | h1 <;> exact h1.1
      · rcases hBL.inj _ (hBL.DΛ hgD) σ hσ.1 t ht t' ht' he with h1 | h1
        · exact Or.inl h1.1
        · exact Or.inr (h1.2 ▸ hσ)
    · rintro (rfl | hσ)
      · left; simp
      · right; exact ⟨_, hσ, t, ht, rfl⟩
  · intro x hx hx0
    have hxH : x ∈ halfCrossBall m := ⟨mem_crossBall.2 (mem_crossSphere.1 hx.1).le, hx.2⟩
    obtain ⟨y, hy, t, ht, rfl⟩ := halfCrossBall_eq_cone.subset hxH
    have hy0 : y 0 = 0 := hy.2
    rw [cone_point_zero hy0] at hx0
    have ht1 : t = 1 := by linarith
    subst ht1
    rw [hform y hy 1 ⟨zero_le_one, le_rfl⟩, one_smul, sub_self, zero_smul, add_zero, ← hSig]
    refine (hgbd y hy).2 ?_
    have := mem_crossSphere.1 hx.1
    rw [l1Norm_cone_point hy0 ⟨zero_le_one, le_rfl⟩] at this
    exact mem_crossSphere.2 (by linarith)
  · intro x hx hx0
    obtain ⟨y, hy, t, ht, rfl⟩ := halfCrossBall_eq_cone.subset hx
    have hy0 : y 0 = 0 := hy.2
    rw [cone_point_zero hy0] at hx0
    rw [hform y hy t ht]
    have hgD := (g.toHomeomorph ⟨y, hy⟩).2
    have hN := hBL.nhds _ (hBL.DΛ hgD) t ⟨ht.1, by linarith⟩
    rw [← hBL.compl]
    have hCM : closure (M \ B) ⊆ M := closure_minimal sdiff_subset hMc
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hCM hN)

/-- **A local collar over the star of a vertex of `∂B`.** In the cone chart, it is the shell
product of the upper hemisphere: `Ψf (y, t) = Φf (shellMap ½ (Φg y, t))`. Off the link, below the
top, its points are interior to its image in `C`. -/
theorem exists_localCollar {m : ℕ} {M B : Set E} (hMc : IsClosed M) {u : E} {Λ D St : Set E}
    (hBL : BallLink M B m u Λ D) (h : PLEquiv (crossBall m) D)
    (hSt : St = insert u (coneSet u (Λ ∩ plBoundary (m + 1) B)))
    (hStpoly : IsCompactPolyhedron St) :
    ∃ Ψf : E × ℝ → E, LocalCollar (closure (M \ B)) (plBoundary (m + 1) B) St Ψf ∧
      (∀ y ∈ St, y ∉ Λ ∩ plBoundary (m + 1) B → ∀ t ∈ Ico (0 : ℝ) 1,
        Ψf (y, t) ∉ closure (closure (M \ B) \ Ψf '' (St ×ˢ Icc 0 1))) ∧
      (∀ y ∈ St, ∀ t ∈ Icc (0 : ℝ) 1, Ψf (y, t) ∈ coneSet u D) ∧
      (∀ y ∈ St, y ∉ Λ ∩ plBoundary (m + 1) B → ∀ t ∈ Icc (0 : ℝ) 1,
        Ψf (y, t) ∈ coneSet u D ∧ Ψf (y, t) ∉ D) ∧
      ∀ (A : Set E) (k : ℕ), A ⊆ D → h.MapsPair (coordSub m k) A →
        ∀ y ∈ St, ∀ t ∈ Icc (0 : ℝ) 1, (Ψf (y, t) ∈ coneSet u A ↔ y ∈ coneSet u A) := by
  obtain ⟨Φf, Φg, hΦf, hΦg, hΦfM, hΦgM, hgf, hfg, hG, hG0, hN, hoff, hpairC⟩ :=
    exists_coneChart hMc hBL h
  set L := plBoundary (m + 1) B
  set C := closure (M \ B)
  set ε : ℝ := 1 / 2 with hεdef
  have hε0 : (0 : ℝ) < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  set Ψf : E × ℝ → E := fun p => Φf (shellMap ε (Φg p.1, p.2)) with hΨdef
  -- `St` inside the cone, and inside `∂B`
  have hDne : D.Nonempty := isPLBall_nonempty hBL.ball
  have hSigD : Λ ∩ L ⊆ D := by rw [← hBL.bd]; exact plBoundary_subset _ _
  have hStD : St ⊆ coneSet u D := by
    rw [hSt]
    rintro z (rfl | ⟨y, hy, t, ht, rfl⟩)
    · obtain ⟨d, hd⟩ := hDne
      exact ⟨d, hd, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨y, hSigD hy, t, ht, rfl⟩
  have hDΛc : coneSet u D ⊆ coneSet u Λ := by
    rintro _ ⟨y, hy, t, ht, rfl⟩; exact ⟨y, hBL.DΛ hy, t, ht, rfl⟩
  have hDC : coneSet u D ⊆ C := by rw [← hBL.compl]; exact inter_subset_left
  have hStL : St ⊆ L := by
    rw [hSt, ← hBL.bdry]; exact inter_subset_left
  have hΦgSt : ∀ y ∈ St, Φg y ∈ upperG m := fun y hy =>
    (hG (Φg y) (hΦgM (hStD hy))).1 (by rw [hfg y (hStD hy), ← hSt]; exact hy)
  have hupH : upperG m ⊆ halfCrossBall m := fun x hx =>
    ⟨mem_crossBall.2 (mem_crossSphere.1 hx.1).le, hx.2⟩
  have hsM : ∀ p ∈ upperG m ×ˢ Icc (0 : ℝ) 1, shellMap ε p ∈ halfCrossBall m :=
    fun p hp => shellMap_mem_half hε0 hε1 hp
  have hinner : MapsTo (fun p : E × ℝ => (Φg p.1, p.2)) (St ×ˢ Icc 0 1)
      (upperG m ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨hΦgSt p.1 hp.1, hp.2⟩
  -- the local collar
  have hpl : TauCeti.IsPLOn Ψf (St ×ˢ Icc 0 1) := by
    have h1 : TauCeti.IsPLOn (fun p : E × ℝ => (Φg p.1, p.2)) (St ×ˢ Icc 0 1) :=
      TauCeti.IsPLOn.prodMk ((hΦg.mono hStD).comp (isPLOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp => hp.1)
        (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _)
    have h2 : TauCeti.IsPLOn (fun p : E × ℝ => shellMap ε (Φg p.1, p.2)) (St ×ˢ Icc 0 1) :=
      isPLOn_shellMap.comp h1 fun _ _ => mem_univ _
    exact hΦf.comp h2 fun p hp => hsM _ (hinner hp)
  have hinj : InjOn Ψf (St ×ˢ Icc 0 1) := by
    intro p hp p' hp' he
    have h1 := congrArg Φg he
    simp only [hΨdef, hgf _ (hsM _ (hinner hp)), hgf _ (hsM _ (hinner hp'))] at h1
    have h2 := congrArg (shellInv ε) h1
    rw [shellInv_shellMap hε0 hε1 ⟨(hinner hp).1.1, hp.2⟩,
      shellInv_shellMap hε0 hε1 ⟨(hinner hp').1.1, hp'.2⟩] at h2
    simp only [Prod.mk.injEq] at h2
    refine Prod.ext ?_ h2.2
    rw [← hfg _ (hStD hp.1), ← hfg _ (hStD hp'.1), h2.1]
  have hloc : LocalCollar C L St Ψf := by
    refine ⟨hStpoly, hStL, hpl, hinj, fun y hy => ?_, fun p hp => ?_, fun p hp hpL => ?_⟩
    · simp only [hΨdef, shellMap_zero, hfg y (hStD hy)]
    · exact hDC (hΦfM (hsM _ (hinner hp)))
    · have hmem : Ψf p ∈ L ∩ coneSet u Λ := ⟨hpL, hDΛc (hΦfM (hsM _ (hinner hp)))⟩
      rw [hBL.bdry] at hmem
      have hx := (hG _ (hsM _ (hinner hp))).1 hmem
      have := l1Norm_shellMap hε0.le (hinner hp).1.1 hp.2
      rw [mem_crossSphere.1 hx.1] at this
      simp only [hεdef] at this
      linarith
  -- the first coordinate stays positive off the link
  have hpos : ∀ y ∈ St, y ∉ Λ ∩ L → ∀ t ∈ Icc (0 : ℝ) 1, 0 < shellMap ε (Φg y, t) 0 := by
    intro y hy hySig t ht
    have hz := hΦgSt y hy
    have hz0 : 0 < Φg y 0 := by
      rcases hz.2.eq_or_lt with h' | h'
      · exfalso
        have := hG0 _ hz h'.symm
        rw [hfg y (hStD hy)] at this
        exact hySig this
      · exact h'
    have := shellMap_sign hε0 hε1.le (p := (Φg y, t)) 0
    simp only at this
    rw [sign_pos hz0, sign_eq_one_iff] at this
    exact this
  have hzero : ∀ p : (Fin (m + 1) → ℝ) × ℝ, ∀ i, (shellMap ε p i = 0 ↔ p.1 i = 0) := by
    intro p i
    have := shellMap_sign hε0 hε1.le (p := p) i
    rw [← sign_eq_zero_iff, this, sign_eq_zero_iff]
  refine ⟨Ψf, hloc, ?_, fun y hy t ht => hΦfM (hsM _ (hinner (show (y, t) ∈ St ×ˢ Icc 0 1 from
    ⟨hy, ht⟩))), fun y hy hySig t ht => ?_, fun A k hAD hA y hy t ht => ?_⟩
  rotate_left
  · have hw := hsM _ (hinner (show (y, t) ∈ St ×ˢ Icc 0 1 from ⟨hy, ht⟩))
    exact ⟨hΦfM hw, hoff _ hw (hpos y hy hySig t ht)⟩
  · have hw := hsM _ (hinner (show (y, t) ∈ St ×ˢ Icc 0 1 from ⟨hy, ht⟩))
    show Φf (shellMap ε (Φg y, t)) ∈ coneSet u A ↔ _
    rw [hpairC A k hAD hA _ hw]
    conv_rhs => rw [← hfg y (hStD hy)]
    rw [hpairC A k hAD hA _ (hupH (hΦgSt y hy))]
    simp only [coordSub, mem_ofPred_eq, hzero]
  intro y hy hySig t ht
  -- the frontier condition
  set z := Φg y
  have hz := hΦgSt y hy
  have hz0 : 0 < z 0 := by
    rcases hz.2.eq_or_lt with h | h
    · exfalso
      have := hG0 z hz h.symm
      rw [hfg y (hStD hy)] at this
      exact hySig this
    · exact h
  set w := shellMap ε (z, t)
  have hw0 : 0 < w 0 := by
    have := shellMap_sign hε0 hε1.le (p := (z, t)) 0
    simp only at this
    rw [sign_pos hz0, sign_eq_one_iff] at this
    exact this
  have hwn : ε < l1Norm w := by
    rw [l1Norm_shellMap hε0.le hz.1 ⟨ht.1, ht.2.le⟩]
    nlinarith [ht.2]
  have hwH : w ∈ halfCrossBall m := hsM _ ⟨hz, ⟨ht.1, ht.2.le⟩⟩
  set O : Set (Fin (m + 1) → ℝ) := {x | 0 < x 0 ∧ ε < l1Norm x}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const continuous_l1Norm)
  set e : PLEquiv (halfCrossBall m) (coneSet u D) :=
    PLEquiv.ofInverse Φf Φg hΦf hΦg hΦfM hΦgM (fun x hx => hgf x hx) (fun y hy => hfg y hy)
  have himg : Φf '' (O ∩ halfCrossBall m) ∈ 𝓝[coneSet u D] (Φf w) :=
    e.image_mem_nhdsWithin (f := Φf) (fun _ => rfl) inter_subset_right hwH
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨hw0, hwn⟩)) self_mem_nhdsWithin)
  have hsubR : Φf '' (O ∩ halfCrossBall m) ⊆ Ψf '' (St ×ˢ Icc 0 1) := by
    rintro _ ⟨x, ⟨hxO, hxH⟩, rfl⟩
    obtain ⟨p, hp, hpx⟩ := exists_shellMap_eq hε0 hε1 hxH hxO.2
    refine ⟨(Φf p.1, p.2), ⟨?_, hp.2⟩, ?_⟩
    · rw [hSt]
      exact (hG p.1 (hupH hp.1)).2 hp.1
    · simp only [hΨdef, hgf _ (hupH hp.1), ← hpx]
  have hRN : Ψf '' (St ×ˢ Icc 0 1) ∈ 𝓝[C] (Ψf (y, t)) :=
    Filter.mem_of_superset (nhdsWithin_le_of_mem (hN w hwH hw0) himg) hsubR
  intro hcl
  obtain ⟨U, hUo, hxU, hUR⟩ := mem_nhdsWithin.1 hRN
  obtain ⟨v, hvU, hvC, hvR⟩ := mem_closure_iff.1 hcl U hUo hxU
  exact hvR (hUR ⟨hvU, hvC⟩)

/-! ### A PL partition of unity subordinate to the vertex stars -/

/-- **Partition of unity.** On a finite triangulation `T` of `L`, the derived weights give PL
functions `φ u` (`u` a vertex), nonnegative, summing to `1`, with `φ u > 0` only on the open star
of `u`: in the closed star, off the link. -/
theorem exists_partition [DecidableEq E] {T : SimplicialComplex ℝ E} {L : Set E}
    (hT : Triangulates T L) :
    ∃ V : Finset E, (∀ u ∈ V, u ∈ T.vertices) ∧ ∃ φ : E → E → ℝ,
      (∀ u ∈ V, TauCeti.IsPLOn (φ u) L) ∧ (∀ u ∈ V, ∀ y ∈ L, 0 ≤ φ u y) ∧
      (∀ y ∈ L, ∑ u ∈ V, φ u y = 1) ∧
      ∀ u ∈ V, ∀ y ∈ L, 0 < φ u y →
        y ∈ (faceStar T {u}).space ∧ y ∉ (faceLink T {u}).space := by
  classical
  set Fs := hT.1.toFinset
  have hFs : ∀ s ∈ Fs, s ∈ T.faces := fun s hs => hT.1.mem_toFinset.1 hs
  have hFs' : ∀ s ∈ T.faces, s ∈ Fs := fun s hs => hT.1.mem_toFinset.2 hs
  set b : Finset E → E := derivedPt
  have hb : ∀ s ∈ T.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => derivedPt_mem hs
  set V : Finset E := Fs.biUnion id
  have hV : ∀ u ∈ V, u ∈ T.vertices := fun u hu => by
    obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
    exact SimplicialComplex.mem_vertices.2 (T.down_closed (hFs s hs)
      (Finset.singleton_subset_iff.2 hus) (Finset.singleton_nonempty u))
  set c : E → Finset E → ℝ := fun u s => if u ∈ s then ((s.card : ℝ))⁻¹ else 0
  set φ : E → E → ℝ := fun u x => ∑ s ∈ Fs, c u s * repOf Fs b x s
  have hrep : ∀ y ∈ L, IsRep Fs b y (repOf Fs b y) := fun y hy =>
    isRep_repOf hFs' hb (hT.2 ▸ hy)
  refine ⟨V, hV, φ, fun u _ => ?_, fun u _ y hy => ?_, fun y hy => ?_, fun u _ y hy hpos => ?_⟩
  · have := (isPiecewiseAffineOn_sum_repOf hFs hFs' hb (c u)).isPLOn
    rwa [hT.2] at this
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (by
      simp only [c]; split_ifs <;> positivity) ((hrep y hy).nonneg s)
  · rw [Finset.sum_comm]
    rw [← (hrep y hy).sum_one]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.sum_mul]
    have hsV : s ⊆ V := fun u hu => Finset.mem_biUnion.2 ⟨s, hs, hu⟩
    have hcard : ∑ u ∈ V, c u s = 1 := by
      simp only [c]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsV,
        Finset.sum_const, nsmul_eq_mul]
      have : (s.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 (T.nonempty_of_mem_faces (hFs s hs))).ne'
      field_simp
    rw [hcard, one_mul]
  · -- the support
    obtain ⟨s, hs, hpos'⟩ : ∃ s ∈ Fs, 0 < c u s * repOf Fs b y s := by
      by_contra h
      simp only [not_exists, not_and, not_lt] at h
      exact absurd (Finset.sum_nonpos fun s hs => h s hs) (not_le.2 hpos)
    have hus : u ∈ s := by
      by_contra h
      simp [c, h] at hpos'
    have hw : repOf Fs b y s ≠ 0 := fun h0 => by simp [h0] at hpos'
    obtain ⟨t, ht0, htop⟩ := (hrep y hy).exists_top
    have hyt := (hrep y hy).mem_intrinsicInterior hFs hb ht0 htop
    have htT : t ∈ T.faces := hFs t ((hrep y hy).supp t ht0)
    have hut : u ∈ t := htop s hw hus
    refine ⟨SimplicialComplex.mem_space_iff.2 ⟨t, ⟨htT, ?_⟩, intrinsicInterior_subset hyt⟩, ?_⟩
    · rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hut)]
    · intro hyl
      obtain ⟨τ, ⟨hτT, hdτ, -⟩, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hyl
      obtain ⟨τ', hτ'T, hτ'τ, hyτ'⟩ :=
        SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hτT hyτ
      have := SimplicialComplex.eq_of_mem_intrinsicInterior htT hτ'T hyt hyτ'
      exact Finset.disjoint_singleton_right.1 hdτ (hτ'τ (this ▸ hut))

/-! ### Local collars of the boundary of a ball -/

/-- **Local collars of `∂B` in `cl(M − B)`** (`BallComplementStmt` in dimension `m`): the
hypotheses of `TopComb.UKCollar.exists_plEquiv_union_collar`, for `X = cl(M − B)`, `L = ∂B`. -/
theorem hasLocalCollars_of_ball [DecidableEq E] {m : ℕ} (hBC : BallComplementIn m) {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅) :
    ∃ (V : Finset E) (St : E → Set E) (Ψf : E → E × ℝ → E) (φ : E → E → ℝ),
      (∀ i ∈ V, LocalCollar (closure (M \ B)) (plBoundary (m + 1) B) (St i) (Ψf i)) ∧
      (∀ i ∈ V, TauCeti.IsPLOn (φ i) (plBoundary (m + 1) B)) ∧
      (∀ i ∈ V, ∀ y ∈ plBoundary (m + 1) B, 0 ≤ φ i y) ∧
      (∀ y ∈ plBoundary (m + 1) B, ∑ i ∈ V, φ i y = 1) ∧
      ∀ i ∈ V, ∀ y ∈ plBoundary (m + 1) B, 0 < φ i y → y ∈ St i ∧
        ∀ t ∈ Ico (0 : ℝ) 1,
          Ψf i (y, t) ∉ closure (closure (M \ B) \ Ψf i '' (St i ×ˢ Icc 0 1)) := by
  classical
  have hLpoly : IsCompactPolyhedron (plBoundary (m + 1) B) := by
    obtain ⟨e⟩ := hB.isPLSphere_plBoundary
    exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube (m + 1))
  obtain ⟨K, hK, hJ⟩ := exists_triangulation_full_family hM.1
    (D := ![B, plBoundary (m + 1) B]) (fun i => by
      fin_cases i
      · exact hB.isPLManifold.1
      · exact hLpoly) (fun i => by
      fin_cases i
      · exact hBM
      · exact (plBoundary_subset _ _).trans hBM)
  obtain ⟨JB, hJB, hfB⟩ := hJ 0
  obtain ⟨JL, hJL, hfL⟩ := hJ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hJB hJL
  obtain ⟨V, hV, φ, hφpl, hφ0, hφ1, hφs⟩ := exists_partition hJL
  have hloc : ∀ u ∈ V, ∃ Ψf : E × ℝ → E,
      LocalCollar (closure (M \ B)) (plBoundary (m + 1) B) (faceStar JL {u}).space Ψf ∧
      ∀ y ∈ (faceStar JL {u}).space, y ∉ (faceLink JL {u}).space → ∀ t ∈ Ico (0 : ℝ) 1,
        Ψf (y, t) ∉ closure (closure (M \ B) \ Ψf '' ((faceStar JL {u}).space ×ˢ Icc 0 1)) := by
    intro u hu
    obtain ⟨hBL, hSt, hLk⟩ := ballLink_structure hBC hM hB hBM hint hK hJB hJL hfB hfL (hV u hu)
    obtain ⟨Ψf, h1, h2, -, -⟩ := exists_localCollar hM.1.isClosed hBL
      ((isPLBall_crossBall m).some.symm.trans hBL.ball.some) hSt
      ⟨_, finite_faces_faceStar hJL.1 _, rfl⟩
    exact ⟨Ψf, h1, fun y hy hyl => h2 y hy (hLk ▸ hyl)⟩
  choose! Ψf hΨ hΨfront using hloc
  refine ⟨V, fun u => (faceStar JL {u}).space, Ψf, φ, fun u hu => hΨ u hu, hφpl, hφ0, hφ1,
    fun u hu y hy hpos => ⟨(hφs u hu y hy hpos).1, fun t ht =>
      hΨfront u hu y (hφs u hu y hy hpos).1 (hφs u hu y hy hpos).2 t ht⟩⟩

end UKCollar

end TopComb
