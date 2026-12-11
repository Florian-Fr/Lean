module

public import TopComb.MW.GenPos.PushOffK.Bridge
public import TopComb.MW.PLB.Support
public import TopComb.MW.PLB.Finger.Choice
public import TopComb.PLMfd.Ball

@[expose] public section

/-!
# Assembly of the general push-off

Helper results for `TopComb.MW.LinearFrame.pushOffStmt` (`lib/TopComb/MW/GenPos/PushOffAll.lean`):
* `TopComb.MW.LinearFrame.dimLE_cubeBd`: `∂I^{k+1}` has dimension `≤ k`;
* `TopComb.MW.LinearFrame.card_le_of_dimLE`: faces of a full subcomplex of dimension `≤ k` have at most
  `k + 1` vertices;
* `TopComb.MW.LinearFrame.exists_baryInv`: a PL inverse of the barycentric map;
* `TopComb.MW.LinearFrame.exists_coordSetup`: the coordinate setting satisfying the cap hypotheses;
* `TopComb.MW.LinearFrame.annulus_of_collar`: the annulus `A (x, t) = baryMap (Â (β (u x), ε t))` from
  the collar `Â`.
-/

noncomputable section

open Set Module TopComb Finset Geometry TauCeti Metric PreAbstractSimplicialComplex

namespace TopComb.MW.LinearFrame

open PushOffK

/-- `∂I^{k+1}` has dimension `≤ k`. -/
theorem dimLE_cubeBd (k : ℕ) : DimLE (CubeBd (k + 1)) k := by
  have h := DimLE.biUnion (s := (univ : Set (Fin (k + 1) × Bool))) finite_univ fun p _ =>
    L4.Finger.dimLE_hyperplane (d := k + 1) p.1 (if p.2 then 1 else -1)
  refine h.mono (fun x hx => ?_) (by simp)
  rw [CubeBd, L4.sphere_eq_iUnion] at hx
  obtain ⟨p, hp⟩ := mem_iUnion.1 hx
  have := hp p.1 (mem_univ _)
  simp only [↓reduceIte, mem_singleton_iff] at this
  exact mem_biUnion (mem_univ p) this

/-- Faces of a full subcomplex of dimension `≤ k` have at most `k + 1` vertices. -/
theorem card_le_of_dimLE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} [Fintype K.vertices]
    [DecidableEq K.vertices] {J : SimplicialComplex ℝ E} (hJK : IsFullIn J K) {k : ℕ}
    (hUdim : DimLE J.space k) (τ : Finset K.vertices) (hτ : KF K τ)
    (hτW : τ ⊆ vtxIn K J.space) : τ.card ≤ k + 1 := by
  have hτne : τ.Nonempty := ((vertexComplex K).isRelLowerSet_faces hτ).1
  have hS : dualCell τ ∅ = realizedCoords (PreAbstractSimplicialComplex.simplex τ) := by
    ext z
    rw [mem_realizedCoords_iff, PreAbstractSimplicialComplex.mem_simplex]
    constructor
    · rintro ⟨h0, hτz, h1, -⟩
      exact ⟨h0, h1, supp_nonempty_of_sum h1, supp_subset_of_suppIn hτz⟩
    · rintro ⟨h0, h1, -, hsub⟩
      exact ⟨h0, fun x hx => by by_contra h; exact hx (hsub (by simp [h])), h1, by simp⟩
  have hSdim : DimLE (dualCell τ ∅) k := by
    refine (dimLE_preimage hUdim).mono (fun z hz => ?_) le_rfl
    obtain ⟨h0, hτz, h1, -⟩ := hz
    have hzX : z ∈ Xs (KF K) := ⟨h0, h1, isFaces_KF _ _ hτ (supp_subset_of_suppIn hτz)
      (supp_nonempty_of_sum h1)⟩
    exact ⟨hzX, (baryMap_mem_full_iff hJK hzX).2 fun x hx => hτz x fun h => hx (hτW h)⟩
  by_contra hlt
  push Not at hlt
  have hB := isPLBall_realizedCoords_simplex (V := τ) (n := τ.card - 1) (by omega)
  rw [← hS] at hB
  refine not_dimLE_of_isPLBall hB (y := PushOffK.bary τ) ⟨PushOffK.bary_nonneg τ,
    fun x hx => PushOffK.bary_of_notMem hx, PushOffK.sum_bary hτne, by simp⟩
    (hSdim.mono subset_rfl ?_)
  push_cast [Nat.cast_sub hτne.card_pos]
  omega

/-- A PL inverse of the barycentric map on `|K|`. -/
theorem exists_baryInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} [Fintype K.vertices]
    [DecidableEq K.vertices] {M : Set E} (hK : Triangulates K M) :
    ∃ g : E → K.vertices → ℝ, TauCeti.IsPLOn g M ∧
      ∀ y ∈ M, g y ∈ Xs (KF K) ∧ baryMap K (g y) = y := by
  set e := PLEquiv.ofInjOn' (isCompactPolyhedron_realizedCoords (vertexComplex K))
    (isPLOn_continuousAffineMap (baryMap K).toContinuousAffineMap _)
    (fun x hx y hy h => injOn_baryMap (K := K) hx hy h)
    (by rw [ContinuousLinearMap.coe_toContinuousAffineMap, image_baryMap, hK.2]) with he
  obtain ⟨f, g, -, hg, hfe, hge⟩ := e.exists_maps
  have hgR : ∀ y (hy : y ∈ M), g y ∈ realizedCoords (vertexComplex K) := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  have hfg : ∀ y (hy : y ∈ M), f (g y) = y := fun y hy => by
    rw [hfe ⟨_, hgR y hy⟩]
    have : (⟨g y, hgR y hy⟩ : realizedCoords (vertexComplex K)) = e.toHomeomorph.symm ⟨y, hy⟩ :=
      Subtype.ext (hge ⟨y, hy⟩)
    rw [this, Homeomorph.apply_symm_apply]
  have hfb : ∀ x (hx : x ∈ realizedCoords (vertexComplex K)), baryMap K x = f x := by
    intro x hx
    rw [hfe ⟨x, hx⟩, he]
    exact (PLEquiv.ofInjOn'_apply _ _ _ _ ⟨x, hx⟩).symm
  refine ⟨g, hg, fun y hy => ⟨xs_KF (K := K) ▸ hgR y hy, ?_⟩⟩
  rw [hfb _ (hgR y hy), hfg y hy]

/-- A compact subset of the open unit ball lies in a smaller closed ball. -/
theorem exists_radius {s : ℕ} {Ξ : Set (Fin s → ℝ)} (hΞ : IsCompact Ξ) (hΞball : Ξ ⊆ ball 0 1) :
    ∃ r < 1, ∀ y ∈ Ξ, ‖y‖ ≤ r := by
  rcases Ξ.eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun y hy => (he ▸ hy : y ∈ (∅ : Set _)).elim⟩
  · obtain ⟨y₀, hy₀, hmax⟩ := hΞ.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨‖y₀‖, mem_ball_zero_iff.1 (hΞball hy₀), fun y hy => hmax hy⟩

/-- **The annulus from the collar**: the last step of `pushOffStmt`. -/
theorem annulus_of_collar {k s : ℕ} {M Ξ O : Set (Fin s → ℝ)} {u : (Fin (k + 1) → ℝ) → Fin s → ℝ}
    (hu : IsPiecewiseAffineOn u (CubeBd (k + 1))) (hinj : InjOn u (CubeBd (k + 1)))
    (huΞ : MapsTo u (CubeBd (k + 1)) Ξ) (hΞM : Ξ ⊆ M) {r : ℝ} (hr1 : r < 1)
    (hrΞ : ∀ y ∈ Ξ, ‖y‖ ≤ r) {K : SimplicialComplex ℝ (Fin s → ℝ)} [Fintype K.vertices]
    [DecidableEq K.vertices] (hK : Triangulates K M) {W WL : Finset K.vertices}
    (hU' : ∀ z ∈ Xs (KF K), baryMap K z ∈ u '' CubeBd (k + 1) ↔ SuppIn z W)
    (hΞ' : ∀ z ∈ Xs (KF K), baryMap K z ∈ Ξ ↔ SuppIn z WL)
    {g : (Fin s → ℝ) → K.vertices → ℝ} (hg : TauCeti.IsPLOn g M)
    (hgX : ∀ y ∈ M, g y ∈ Xs (KF K)) (hbg : ∀ y ∈ M, baryMap K (g y) = y)
    {Ah : (K.vertices → ℝ) × ℝ → K.vertices → ℝ}
    (hpl : TauCeti.IsPLOn Ah (Dom (KF K) W ×ˢ Set.Icc (0 : ℝ) 1))
    (hinj' : InjOn Ah (Dom (KF K) W ×ˢ Set.Icc (0 : ℝ) 1))
    (h0 : ∀ z ∈ Dom (KF K) W, Ah (z, 0) = z)
    (hX : MapsTo Ah (Dom (KF K) W ×ˢ Set.Icc (0 : ℝ) 1) (Xs (KF K)))
    (havoid : ∀ z ∈ Dom (KF K) W, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Ah (z, t) ∉ XiOf (KF K) WL ∧ Ah (z, t) ∉ Xs (KF K) ∩ baryMap K ⁻¹' O)
    (hnear : ∀ z ∈ Dom (KF K) W, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Ah (z, t) - z‖ ≤ t) :
    ∃ A : (Fin (k + 1) → ℝ) × ℝ → Fin s → ℝ,
      IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∧
      InjOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∧
      (∀ x ∈ CubeBd (k + 1), A (x, 0) = u x) ∧
      MapsTo A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) (M ∩ ball 0 1) ∧
      A '' (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∩ (Ξ ∪ O) ⊆ u '' CubeBd (k + 1) := by
  classical
  set U := u '' CubeBd (k + 1)
  set F := KF K
  have huM : ∀ x ∈ CubeBd (k + 1), u x ∈ M := fun x hx => hΞM (huΞ hx)
  have hdom : ∀ x ∈ CubeBd (k + 1), g (u x) ∈ Dom F W := fun x hx =>
    ⟨hgX _ (huM x hx), (hU' _ (hgX _ (huM x hx))).1 (by rw [hbg _ (huM x hx)]; exact ⟨x, hx, rfl⟩)⟩
  set C := ‖baryMap K‖
  set ε := min 1 ((1 - r) / (2 * (C + 1)))
  have hC : 0 ≤ C := norm_nonneg _
  have hε0 : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : C * ε < 1 - r := by
    have h1 : ε ≤ (1 - r) / (2 * (C + 1)) := min_le_right _ _
    calc C * ε ≤ C * ((1 - r) / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC
      _ < 1 - r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  -- the annulus
  have hin : MapsTo (fun p : (Fin (k + 1) → ℝ) × ℝ => (g (u p.1), ε * p.2))
      (CubeBd (k + 1) ×ˢ Set.Icc 0 1) (Dom F W ×ˢ Set.Icc 0 1) := fun p hp =>
    ⟨hdom p.1 hp.1, mul_nonneg hε0.le hp.2.1, by nlinarith [hp.2.1, hp.2.2]⟩
  refine ⟨fun p => baryMap K (Ah (g (u p.1), ε * p.2)), ?_, ?_, ?_, ?_, ?_⟩
  · -- piecewise affine
    have hin_pl : TauCeti.IsPLOn (fun p : (Fin (k + 1) → ℝ) × ℝ => (g (u p.1), ε * p.2))
        (CubeBd (k + 1) ×ˢ Set.Icc 0 1) := by
      refine TauCeti.IsPLOn.prodMk ?_ ?_
      · have hfst : TauCeti.IsPLOn (fun p : (Fin (k + 1) → ℝ) × ℝ => p.1) univ :=
          LinearFrame.Cap.isPLOn_linearMap (LinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ) univ
        exact ((hg.comp hu.isPLOn huM).comp (hfst.mono (subset_univ _))
          fun p (hp : p ∈ CubeBd (k + 1) ×ˢ Set.Icc (0 : ℝ) 1) => hp.1).congr fun p _ => rfl
      · exact (isPLOn_continuousAffineMap
          (ε • ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ℝ).toContinuousAffineMap _).congr
          fun p _ => by simp
    have h := (isPLOn_continuousAffineMap (baryMap K).toContinuousAffineMap univ).comp
      (hpl.comp hin_pl hin) fun _ _ => mem_univ _
    exact h.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      ((isCompact_sphere _ _).prod isCompact_Icc)
  · -- injective
    rintro ⟨x, t⟩ hp ⟨x', t'⟩ hp' heq
    have h1 := injOn_baryMap (K := K) (xs_KF (K := K) ▸ hX (hin hp))
      (xs_KF (K := K) ▸ hX (hin hp')) heq
    have h2 := hinj' (hin hp) (hin hp') h1
    simp only [Prod.mk.injEq] at h2
    have hxx : u x = u x' := by
      rw [← hbg _ (huM x hp.1), ← hbg _ (huM x' hp'.1), h2.1]
    rw [Prod.mk.injEq]
    exact ⟨hinj hp.1 hp'.1 hxx, mul_left_cancel₀ hε0.ne' h2.2⟩
  · -- starts at `u`
    intro x hx
    simp only [mul_zero]
    rw [h0 _ (hdom x hx), hbg _ (huM x hx)]
  · -- into `M ∩ ball 0 1`
    rintro ⟨x, t⟩ hp
    refine ⟨hK.2 ▸ baryMap_mem_space (hX (hin hp)), ?_⟩
    rw [mem_ball_zero_iff]
    have hnear' := hnear _ (hdom x hp.1) _ (hin hp).2
    have hdist : ‖baryMap K (Ah (g (u x), ε * t)) - u x‖ ≤ C * ε := by
      have hdiff : baryMap K (Ah (g (u x), ε * t)) - u x =
          baryMap K (Ah (g (u x), ε * t) - g (u x)) := by
        rw [map_sub, hbg _ (huM x hp.1)]
      rw [hdiff]
      calc ‖baryMap K (Ah (g (u x), ε * t) - g (u x))‖
          ≤ C * ‖Ah (g (u x), ε * t) - g (u x)‖ := (baryMap K).le_opNorm _
        _ ≤ C * (ε * t) := mul_le_mul_of_nonneg_left hnear' hC
        _ ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith [hp.2.1, hp.2.2]) hC
    have hux := hrΞ _ (huΞ hp.1)
    have := norm_le_norm_add_norm_sub' (baryMap K (Ah (g (u x), ε * t))) (u x)
    linarith
  · -- meets `Ξ ∪ O` only in `u`
    rintro _ ⟨⟨⟨x, t⟩, hp, rfl⟩, hmem⟩
    rcases hp.2.1.eq_or_lt with rfl | ht0
    · show baryMap K (Ah (g (u x), ε * 0)) ∈ U
      rw [mul_zero, h0 _ (hdom x hp.1), hbg _ (huM x hp.1)]
      exact ⟨x, hp.1, rfl⟩
    · exfalso
      have hεt : ε * t ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hε0 ht0, (hin hp).2.2⟩
      obtain ⟨hnΞ, hnO⟩ := havoid _ (hdom x hp.1) _ hεt
      have hAX := hX (hin hp)
      rcases hmem with hΞm | hOm
      · exact hnΞ ⟨hAX, (hΞ' _ hAX).1 hΞm⟩
      · exact hnO ⟨hAX, hOm⟩

/-- **The coordinate setting**: for a triangulation `K` of `M` with `U = |J|` and `Ξ = |L|`
full, the barycentric coordinates satisfy the cap hypotheses. -/
theorem coordSetup {k s m w : ℕ} {M Ξ O U : Set (Fin s → ℝ)} (hM : IsPLManifold m M)
    (hkw : k ≤ w) (hdim : k + w + 3 ≤ m)
    (hΞdim : DimLE Ξ ((w : ℤ) + 1)) (hint : ∀ x ∈ Ξ, IsPLInteriorPoint m M x)
    (hOdim : DimLE (O ∩ M) ((m : ℤ) - k - 3)) (hUΞ : U ⊆ Ξ) (hUdim : DimLE U k)
    {K : SimplicialComplex ℝ (Fin s → ℝ)} [Fintype K.vertices] [DecidableEq K.vertices]
    (hK : Triangulates K M) {J L : SimplicialComplex ℝ (Fin s → ℝ)} (hJK : IsFullIn J K)
    (hLK : IsFullIn L K) (hJs : J.space = U) (hLs : L.space = Ξ) :
    CapData (XiOf (KF K) (vtxIn K Ξ)) (Xs (KF K) ∩ baryMap K ⁻¹' O) (KF K) (vtxIn K U) m k w := by
  classical
  have hcard : ∀ τ, KF K τ → τ ⊆ vtxIn K U → τ.card ≤ k + 1 := fun τ hτ hτW => by
    subst hJs; exact card_le_of_dimLE hJK hUdim τ hτ hτW
  exact
    { faces := isFaces_KF
      card := hcard
      sphere := fun σ hσ => by
        obtain ⟨hσF, hσW, -⟩ := mem_facesJ.1 hσ
        exact isPLSphere_Lk hM hK hσF (fun v hv => hint _ (hUΞ (mem_vtxIn.1 (hσW hv))))
          (by have := hcard σ hσF hσW; omega)
      hm := by omega
      hkw := hdim
      dimΞ := (dimLE_preimage hΞdim).mono (fun z hz =>
        ⟨hz.1, (baryMap_mem_full_iff' hLK hLs hz.1).2 hz.2⟩) le_rfl
      dimO := (dimLE_preimage hOdim).mono (fun z hz => ⟨hz.1, hz.2,
        hK.2 ▸ baryMap_mem_space hz.1⟩) le_rfl }

/-- `∂I^m` is a compact polyhedron. -/
theorem isCompactPolyhedron_cubeBd (m : ℕ) : IsCompactPolyhedron (CubeBd m) :=
  L4.isCompactPolyhedron_sphere m

/-- The image `u (∂I^{k+1})` is a compact polyhedron. -/
theorem isCompactPolyhedron_image_cubeBd {k s : ℕ} {u : (Fin (k + 1) → ℝ) → Fin s → ℝ}
    (hu : IsPiecewiseAffineOn u (CubeBd (k + 1))) : IsCompactPolyhedron (u '' CubeBd (k + 1)) :=
  (isCompactPolyhedron_cubeBd (k + 1)).image hu.isPLOn

/-- A triangulation of a compact polyhedron `M` in which two subpolyhedra are full. -/
theorem exists_triangulation_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M U Ξ : Set E} (hM : IsCompactPolyhedron M)
    (hU : IsCompactPolyhedron U) (hΞ : IsCompactPolyhedron Ξ) (hUM : U ⊆ M) (hΞM : Ξ ⊆ M) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K M ∧ ∃ J L : SimplicialComplex ℝ E,
      IsFullIn J K ∧ IsFullIn L K ∧ J.space = U ∧ L.space = Ξ := by
  obtain ⟨K, hK, hJ⟩ := UKCollar.exists_triangulation_full_family hM
    (D := fun b : Bool => if b then U else Ξ) (fun b => by cases b <;> simp [hU, hΞ])
    (fun b => by cases b <;> simp [hUM, hΞM])
  obtain ⟨J, hJU, hJK⟩ := hJ true
  obtain ⟨L, hLΞ, hLK⟩ := hJ false
  exact ⟨K, hK, J, L, hJK, hLK, by simpa using hJU.2, by simpa using hLΞ.2⟩

/-- **The push-off from a triangulation** with `u (∂I^{k+1}) = |J|` and `Ξ = |L|` full. -/
theorem pushOff_of_triangulation {k s m w : ℕ} {M Ξ O : Set (Fin s → ℝ)} (hM : IsPLManifold m M)
    (hkw : k ≤ w) (hdim : k + w + 3 ≤ m) (hΞ : IsCompactPolyhedron Ξ)
    (hΞdim : DimLE Ξ ((w : ℤ) + 1)) (hΞM : Ξ ⊆ M) (hΞball : Ξ ⊆ ball 0 1)
    (hint : ∀ x ∈ Ξ, IsPLInteriorPoint m M x) (hOdim : DimLE (O ∩ M) ((m : ℤ) - k - 3))
    {u : (Fin (k + 1) → ℝ) → Fin s → ℝ} (hu : IsPiecewiseAffineOn u (CubeBd (k + 1)))
    (hinj : InjOn u (CubeBd (k + 1))) (huΞ : MapsTo u (CubeBd (k + 1)) Ξ)
    {K : SimplicialComplex ℝ (Fin s → ℝ)} [Fintype K.vertices] [DecidableEq K.vertices]
    (hK : Triangulates K M) {J L : SimplicialComplex ℝ (Fin s → ℝ)} (hJK : IsFullIn J K)
    (hLK : IsFullIn L K) (hJs : J.space = u '' CubeBd (k + 1)) (hLs : L.space = Ξ) :
    ∃ A : (Fin (k + 1) → ℝ) × ℝ → Fin s → ℝ,
      IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∧
      InjOn A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∧
      (∀ x ∈ CubeBd (k + 1), A (x, 0) = u x) ∧
      MapsTo A (CubeBd (k + 1) ×ˢ Set.Icc 0 1) (M ∩ ball 0 1) ∧
      A '' (CubeBd (k + 1) ×ˢ Set.Icc 0 1) ∩ (Ξ ∪ O) ⊆ u '' CubeBd (k + 1) := by
  have hUΞ : u '' CubeBd (k + 1) ⊆ Ξ := image_subset_iff.2 huΞ
  have D := coordSetup hM hkw hdim hΞdim hint hOdim hUΞ
    (GenPosFam.dimLE_image_of_isPiecewiseAffineOn hu subset_rfl (dimLE_cubeBd k)) hK hJK hLK
    hJs hLs
  obtain ⟨Ah, hpl, hinj', h0, hX, havoid, hnear⟩ :=
    exists_collar D fun v hv => mem_vtxIn.2 (hUΞ (mem_vtxIn.1 hv))
  obtain ⟨g, hg, hgM⟩ := exists_baryInv hK
  obtain ⟨r, hr1, hrΞ⟩ := exists_radius hΞ.isCompact hΞball
  exact annulus_of_collar hu hinj huΞ hΞM hr1 hrΞ hK
    (fun z hz => baryMap_mem_full_iff' hJK hJs hz) (fun z hz => baryMap_mem_full_iff' hLK hLs hz)
    hg (fun y hy => (hgM y hy).1) (fun y hy => (hgM y hy).2) hpl hinj' h0 hX havoid hnear

end TopComb.MW.LinearFrame
