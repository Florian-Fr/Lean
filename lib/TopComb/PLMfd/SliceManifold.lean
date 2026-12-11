module

public import TopComb.PLMfd.ProductLink
public import TopComb.Unknot.AmbientStar
public import TopComb.PLMfd.Join

@[expose] public section

/-!
# Lemma X: slices of vertical PL manifolds are PL manifolds

## Main results

* `TopComb.isPLManifold_slice`: let `σ ⊆ E × ℝ^c` be a PL `n`-manifold that is vertical over an open
  cube `ball b δ`, i.e. `(x, u) ∈ σ ↔ (x, b) ∈ σ` for `u ∈ ball b δ`. Then the slice
  `{x | (x, b) ∈ σ}` is a PL `(n - c)`-manifold.

## Proof

For `x` in the slice `S`, take a cone neighbourhood `x * L` of `x` in `S` (a vertex star; `L = ∅`
if `x` is isolated) and the cone neighbourhood `b * K₀` of `b` in `ℝ^c` on a small cross-polytope
sphere `K₀`. Their product is the cone from `(x, b)` on the join `prodJoin x L b K₀`
(`TopComb.isConeNbhd_prod_prodJoin`), and near `(x, b)` the manifold `σ` is `S × ball b δ`. So the
join is a link of `(x, b)` in `σ`, hence a PL `(n-1)`-sphere or ball. Dimension descent
(`TopComb.prodJoin_link`) makes `L` a PL `(n-c-1)`-sphere or ball (or `L = ∅` and `n = c`), so
`x * L` is a PL `(n-c)`-ball neighbourhood of `x`.
-/

noncomputable section

open Set Metric Topology Filter TauCeti Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A point is a PL `0`-ball. -/
theorem isPLBall_zero_singleton (x : E) : IsPLBallE 0 ({x} : Set E) :=
  ⟨PLEquiv.ofInverse (fun _ => x) (fun _ => 0)
    ((isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin 0 → ℝ) x) _).congr
      fun _ _ => rfl)
    ((isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : Fin 0 → ℝ)) _).congr
      fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩)
    (fun _ _ => funext fun i => i.elim0) (fun _ hy => hy.symm)⟩

section Scale

variable {c : ℕ} (b : Fin c → ℝ) {ε : ℝ}

/-- The homothety `v ↦ b + ε • v`. -/
def scaleAt (ε : ℝ) (v : Fin c → ℝ) : Fin c → ℝ := b + ε • v

theorem isPLOn_scaleAt (ε : ℝ) (X : Set (Fin c → ℝ)) : TauCeti.IsPLOn (scaleAt b ε) X :=
  (isPLOn_continuousAffineMap ((ε • ContinuousLinearMap.id ℝ (Fin c → ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin c → ℝ) b) X).congr fun v _ => by
      simp [scaleAt, add_comm]

theorem scaleAt_combo (ε t : ℝ) (y a : Fin c → ℝ) :
    t • scaleAt b ε y + (1 - t) • scaleAt b ε a = scaleAt b ε (t • y + (1 - t) • a) := by
  simp only [scaleAt]; module

theorem scaleAt_injective (hε : ε ≠ 0) : Function.Injective (scaleAt b ε) := fun v w h => by
  simp only [scaleAt, add_right_inj] at h
  exact smul_right_injective _ hε h

theorem coneSet_scaleAt (ε : ℝ) (a : Fin c → ℝ) (S : Set (Fin c → ℝ)) :
    coneSet (scaleAt b ε a) (scaleAt b ε '' S) = scaleAt b ε '' coneSet a S := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    exact ⟨_, ⟨y, hy, t, ht, rfl⟩, (scaleAt_combo b ε t y a).symm⟩
  · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, t, ht, (scaleAt_combo b ε t y a).symm⟩

theorem isConeInjective_scaleAt (hε : ε ≠ 0) {a : Fin c → ℝ} {S : Set (Fin c → ℝ)}
    (h : IsConeInjective a S) : IsConeInjective (scaleAt b ε a) (scaleAt b ε '' S) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
  rw [scaleAt_combo, scaleAt_combo] at heq
  rcases h y hy y' hy' t ht t' ht' (scaleAt_injective b hε heq) with h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr ⟨h1, by rw [h2]⟩

/-- `S ≅ b + ε • S`. -/
def plEquivScaleAt (hε : ε ≠ 0) (S : Set (Fin c → ℝ)) : PLEquiv S (scaleAt b ε '' S) :=
  PLEquiv.ofInverse (scaleAt b ε) (fun w => ε⁻¹ • (w - b)) (isPLOn_scaleAt b ε S)
    ((isPLOn_continuousAffineMap ((ε⁻¹ • ContinuousLinearMap.id ℝ (Fin c → ℝ)).toContinuousAffineMap
      + ContinuousAffineMap.const ℝ (Fin c → ℝ) (-(ε⁻¹ • b))) _).congr fun w _ => by
        simp [sub_eq_add_neg])
    (fun v hv => ⟨v, hv, rfl⟩)
    (by rintro _ ⟨v, hv, rfl⟩; simpa [scaleAt, smul_smul, inv_mul_cancel₀ hε] using hv)
    (fun v _ => by simp [scaleAt, smul_smul, inv_mul_cancel₀ hε])
    (by rintro _ ⟨v, hv, rfl⟩
        simp only [scaleAt, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε, one_smul])

end Scale

theorem isCompactPolyhedron_slice {c : ℕ} {σ : Set (E × (Fin c → ℝ))} (hσ : IsCompactPolyhedron σ)
    (b : Fin c → ℝ) : IsCompactPolyhedron {x | (x, b) ∈ σ} := by
  have hfst : ∀ X : Set (E × (Fin c → ℝ)), TauCeti.IsPLOn (Prod.fst : E × (Fin c → ℝ) → E) X := fun X =>
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E (Fin c → ℝ)).toContinuousAffineMap
      X).congr fun _ _ => rfl
  have hb : IsCompactPolyhedron ({b} : Set (Fin c → ℝ)) := by
    simpa using isCompactPolyhedron_convexHull_finset ({b} : Finset (Fin c → ℝ))
  have hsnd : TauCeti.IsPLOn (Prod.snd : E × (Fin c → ℝ) → Fin c → ℝ) σ :=
    (isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E (Fin c → ℝ)).toContinuousAffineMap σ).congr fun _ _ => rfl
  have h1 := (hσ.inter_preimage hsnd hb).image (hfst _)
  convert h1 using 1
  ext x
  constructor
  · intro hx; exact ⟨(x, b), ⟨hx, rfl⟩, rfl⟩
  · rintro ⟨⟨x', u⟩, ⟨h, hu⟩, rfl⟩
    simp only [mem_preimage, mem_singleton_iff] at hu
    subst hu; exact h

/-- The cone neighbourhoods behind Lemma X: a cone neighbourhood `x * L` of `x` in the slice, a
small sphere `K₀` around `b`, and the cone neighbourhood of `(x, b)` in `σ` on their join. -/
theorem exists_slice_link {c' n : ℕ} {σ : Set (E × (Fin (c' + 1) → ℝ))} {b : Fin (c' + 1) → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hσ : IsPLManifold n σ)
    (hv : ∀ x, ∀ u ∈ ball b δ, ((x, u) ∈ σ ↔ (x, b) ∈ σ)) {x : E} (hx : (x, b) ∈ σ) :
    ∃ (L : Set E) (K₀ : Set (Fin (c' + 1) → ℝ)), IsCompactPolyhedron L ∧ x ∉ L ∧
      IsConeInjective x L ∧ insert x (coneSet x L) ⊆ {x | (x, b) ∈ σ} ∧
      insert x (coneSet x L) ∈ 𝓝[{x | (x, b) ∈ σ}] x ∧ IsPLSphere c' K₀ ∧
      IsCompactPolyhedron K₀ ∧ b ∉ K₀ ∧ IsConeInjective b K₀ ∧
      IsConeNbhd σ (x, b) (prodJoin x L b K₀) := by
  classical
  set S := {x | (x, b) ∈ σ}
  have hSpoly : IsCompactPolyhedron S := isCompactPolyhedron_slice hσ.1 b
  -- the small sphere `K₀` around `b`
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  set K₀ := scaleAt b ε '' crossSphere (c' + 1)
  have hb0 : scaleAt b ε 0 = b := by simp [scaleAt]
  have hK₀S : IsPLSphere c' K₀ := (isPLSphere_crossSphere c').of_plEquiv (plEquivScaleAt b hε.ne' _)
  have hK₀poly : IsCompactPolyhedron K₀ :=
    (isCompactPolyhedron_crossSphere c').image (isPLOn_scaleAt b ε _)
  have hl0 : l1Norm (0 : Fin (c' + 1) → ℝ) < 1 := by rw [l1Norm_zero]; exact zero_lt_one
  have hcone : coneSet b K₀ = scaleAt b ε '' crossBall (c' + 1) := by
    have hc := coneSet_scaleAt b ε 0 (crossSphere (c' + 1))
    rw [hb0, coneSet_crossSphere_of_lt (Nat.succ_pos c') hl0] at hc
    exact hc
  have hbK₀ : b ∉ K₀ := by
    rintro ⟨v, hv, hvb⟩
    have := scaleAt_injective b hε.ne' (hvb.trans hb0.symm)
    subst this
    rw [mem_crossSphere, l1Norm_zero] at hv
    exact zero_ne_one hv
  have hK₀i : IsConeInjective b K₀ := by
    have := isConeInjective_scaleAt b hε.ne' (isConeInjective_crossSphere_of_lt hl0)
    rwa [hb0] at this
  have hK₀ne : K₀.Nonempty := hK₀S.nonempty
  have hconeB : insert b (coneSet b K₀) ⊆ ball b δ := by
    rw [insert_coneSet_of_nonempty hK₀ne, hcone]
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball, dist_eq_norm, scaleAt, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε.le]
    have := (norm_le_l1Norm v).trans (mem_crossBall.1 hv)
    calc ε * ‖v‖ ≤ ε * 1 := by gcongr
      _ < δ := by simp only [ε]; linarith
  have hconeN : insert b (coneSet b K₀) ∈ 𝓝 b := by
    rw [insert_coneSet_of_nonempty hK₀ne, hcone]
    have hpre : scaleAt b ε '' crossBall (c' + 1) =
        (fun w => ε⁻¹ • (w - b)) ⁻¹' crossBall (c' + 1) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa [scaleAt, smul_smul, inv_mul_cancel₀ hε.ne'] using hv
      · intro hw
        exact ⟨_, hw, by simp [scaleAt, smul_smul, mul_inv_cancel₀ hε.ne']⟩
    rw [hpre]
    have hcont : Continuous (fun w : Fin (c' + 1) → ℝ => ε⁻¹ • (w - b)) := by fun_prop
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simp only [sub_self, smul_zero]
    rw [← mem_interior_iff_mem_nhds, interior_crossBall]
    exact hl0
  -- a cone neighbourhood `x * L` of `x` in `S` (`L = ∅` if `x` is isolated)
  obtain ⟨L, hLpoly, hxL, hLi, hLS, hLN⟩ : ∃ L : Set E, IsCompactPolyhedron L ∧ x ∉ L ∧
      IsConeInjective x L ∧ insert x (coneSet x L) ⊆ S ∧ insert x (coneSet x L) ∈ 𝓝[S] x := by
    by_cases hiso : {x} ∈ 𝓝[S] x
    · refine ⟨∅, isCompactPolyhedron_empty, notMem_empty x, fun _ h => h.elim, ?_, ?_⟩ <;>
        · have : insert x (coneSet x (∅ : Set E)) = {x} := by simp [coneSet]
          rw [this]
          first | exact singleton_subset_iff.2 hx | exact hiso
    · obtain ⟨T, -, hT, -, -, hxT⟩ := exists_triangulation_full hSpoly hSpoly subset_rfl hx
      have hacc : ∀ U ∈ 𝓝[T.space] x, ∃ z ∈ U, z ≠ x := by
        intro U hU
        by_contra hcon
        push Not at hcon
        exact hiso (mem_of_superset (hT.2 ▸ hU) fun z hz => hcon z hz)
      have hne := faceLink_space_nonempty hT.1 hxT hacc
      have hN := isConeNbhd_faceLink hT.1 hxT hne
      rw [hT.2] at hN
      refine ⟨_, hN.1, hN.2.1, hN.2.2.1, ?_, ?_⟩ <;> rw [insert_coneSet_of_nonempty hne]
      exacts [hN.2.2.2.1, hN.2.2.2.2]
  -- the product cone neighbourhood of `(x, b)` in `σ`
  have hN0 := isConeNbhd_prod_prodJoin (X := S) (Y := ball b δ) hLpoly hxL hLi hLS hLN hK₀poly
    hbK₀ hK₀i hconeB (mem_nhdsWithin_of_mem_nhds hconeN) (.inr hK₀ne)
  have hSB : S ×ˢ ball b δ = σ ∩ (univ ×ˢ ball b δ) := by
    ext ⟨x', u⟩
    simp only [mem_prod, mem_inter_iff, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hv x' u h2).2 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hv x' u h2).1 h1, h2⟩
  have hO : univ ×ˢ ball b δ ∈ 𝓝[σ] (x, b) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,
      mem_ball_self hδ⟩)
  have hNσ : IsConeNbhd σ (x, b) (prodJoin x L b K₀) := by
    refine ⟨hN0.1, hN0.2.1, hN0.2.2.1, fun z hz => ?_, ?_⟩
    · have := hN0.2.2.2.1 hz
      rw [hSB] at this
      exact this.1
    · have := hN0.2.2.2.2
      rwa [hSB, nhdsWithin_inter_of_mem' hO] at this
  exact ⟨L, K₀, hLpoly, hxL, hLi, hLS, hLN, hK₀S, hK₀poly, hbK₀, hK₀i, hNσ⟩

/-- **Lemma X.** A PL `n`-manifold `σ ⊆ E × ℝ^c` that is vertical over the open
cube `ball b δ` has a PL `(n - c)`-manifold as its slice over `b`. -/
theorem isPLManifold_slice {c n : ℕ} {σ : Set (E × (Fin c → ℝ))} {b : Fin c → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hσ : IsPLManifold n σ)
    (hv : ∀ x, ∀ u ∈ ball b δ, ((x, u) ∈ σ ↔ (x, b) ∈ σ)) :
    IsPLManifold (n - c) {x | (x, b) ∈ σ} := by
  classical
  set S := {x | (x, b) ∈ σ}
  have hfst : ∀ X : Set (E × (Fin c → ℝ)), TauCeti.IsPLOn (Prod.fst : E × (Fin c → ℝ) → E) X := fun X =>
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E (Fin c → ℝ)).toContinuousAffineMap
      X).congr fun _ _ => rfl
  have hpair : ∀ X : Set E, TauCeti.IsPLOn (fun x : E => (x, b)) X := fun X =>
    (isPLOn_continuousAffineMap ((ContinuousLinearMap.inl ℝ E (Fin c → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E ((0 : E), b)) X).congr fun x _ => by simp
  have hSpoly : IsCompactPolyhedron S := isCompactPolyhedron_slice hσ.1 b
  rcases c with _ | c'
  · have hb : ∀ z : E × (Fin 0 → ℝ), z = (z.1, b) := fun z =>
      Prod.ext rfl (funext fun i => i.elim0)
    refine hσ.of_plEquiv (PLEquiv.ofInverse Prod.fst (fun x => (x, b)) (hfst σ) (hpair S)
      (fun z hz => by rw [hb z] at hz; exact hz) (fun x hx => hx)
      (fun z _ => (hb z).symm) (fun x _ => rfl))
  refine ⟨hSpoly, fun x hx => ?_⟩
  obtain ⟨L, K₀, hLpoly, hxL, hLi, hLS, hLN, hK₀S, -, -, -, hNσ⟩ := exists_slice_link hδ hσ hv hx
  have hK₀ne : K₀.Nonempty := hK₀S.nonempty
  have hpσ : (x, b) ∈ σ := hx
  obtain ⟨n', rfl⟩ := hσ.exists_succ_of_isConeNbhd hpσ hNσ (prodJoin_nonempty (.inr hK₀ne))
  have hJM : IsPLManifold n' (prodJoin x L b K₀) := by
    rcases hσ.link_of_isConeNbhd hpσ hNσ with h | h
    · exact h.isPLManifold
    · exact h.isPLManifold
  obtain ⟨h1, h2⟩ := prodJoin_link c' hLpoly hxL hLi hK₀S hJM
  rcases L.eq_empty_or_nonempty with hL0 | hLne
  · have hn := h1 hL0
    subst hL0 hn
    have : insert x (coneSet x (∅ : Set E)) = {x} := by simp [coneSet]
    rw [this] at hLS hLN
    exact ⟨{x}, hLS, by simpa using isPLBall_zero_singleton x, hLN⟩
  · obtain ⟨k, rfl, hkL⟩ := h2 hLne
    rw [insert_coneSet_of_nonempty hLne] at hLS hLN
    refine ⟨coneSet x L, hLS, ?_, hLN⟩
    have : c' + 1 + k + 1 - (c' + 1) = k + 1 := by omega
    rw [this]
    rcases hkL with h | h
    · exact h.isPLBall_coneSet hLi
    · exact h.isPLBall_coneSet hLi

/-! ### Interior points -/

section Interior

omit [FiniteDimensional ℝ E] in
theorem isPLInteriorPoint_zero {M : Set E} (hM : IsPLManifold 0 M) {y : E} (hy : y ∈ M) :
    IsPLInteriorPoint 0 M y := by
  obtain ⟨B, hBM, hB, hBN⟩ := hM.2 y hy
  exact ⟨B, hBM, hB, hBN, by rw [plBoundary_zero]; exact notMem_empty _⟩

/-- **A point is interior exactly when its links are spheres.** -/
theorem IsPLManifold.isPLInteriorPoint_iff {m : ℕ} {M : Set E} (hM : IsPLManifold (m + 1) M)
    {y : E} (hy : y ∈ M) {L : Set E} (h : IsConeNbhd M y L) :
    IsPLInteriorPoint (m + 1) M y ↔ IsPLSphere m L := by
  constructor
  · rintro ⟨B, hBM, hB, hBN, hyB⟩
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hBN
    obtain ⟨L', hL', ⟨e⟩, hL'ε⟩ := h.exists_shrink hε
    have hN' : IsConeNbhd B y L' := ⟨hL'.1, hL'.2.1, hL'.2.2.1,
      fun z hz => hεB ⟨hL'ε hz, hL'.2.2.2.1 hz⟩, nhdsWithin_mono _ hBM hL'.2.2.2.2⟩
    rcases hM.link_of_isConeNbhd hy hL' with hs | hb
    · exact hs.of_plEquiv e.symm
    · exfalso
      apply hyB
      rw [← hB.plManifoldBoundary_eq]
      exact ⟨mem_of_mem_nhdsWithin hy hBN, L', hN', hb⟩
  · intro hs
    have hB := hs.isPLBall_coneSet h.2.2.1
    refine ⟨coneSet y L, h.2.2.2.1, hB, h.2.2.2.2, fun hyb => ?_⟩
    rw [← hB.plManifoldBoundary_eq] at hyb
    obtain ⟨-, L', hL', hb⟩ := hyb
    have hN : IsConeNbhd (coneSet y L) y L :=
      ⟨h.1, h.2.1, h.2.2.1, subset_rfl, self_mem_nhdsWithin⟩
    obtain ⟨e⟩ := hN.nonempty_plEquiv hL'
    exact hs.not_isPLBall (hb.of_plEquiv e)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- `{x} × K ≅ K`. -/
def plEquivSingletonProd (x : E) (K : Set F) : PLEquiv (({x} : Set E) ×ˢ K) K :=
  PLEquiv.ofInverse Prod.snd (fun k => (x, k))
    ((isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap _).congr
      fun _ _ => rfl)
    ((isPLOn_continuousAffineMap ((ContinuousLinearMap.inr ℝ E F).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ F (x, (0 : F))) _).congr fun k _ => by simp)
    (fun z hz => hz.2) (fun k hk => ⟨rfl, hk⟩)
    (fun z hz => Prod.ext (hz.1).symm rfl) (fun k _ => rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem joinSet_swap_mem {L : Set E} {K : Set F} {z : E × F × ℝ} (hz : z ∈ joinSet L K) :
    (z.2.1, z.1, 1 - z.2.2) ∈ joinSet K L := by
  obtain ⟨l, hl, k, hk, t, ht, rfl⟩ := hz
  refine ⟨k, hk, l, hl, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  simp [joinPt]

/-- The join is symmetric. -/
def joinSetSwap (L : Set E) (K : Set F) : joinSet L K ≃ₜ joinSet K L where
  toFun z := ⟨_, joinSet_swap_mem z.2⟩
  invFun z := ⟨_, joinSet_swap_mem z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The skew join `joinSet L K` is homeomorphic to `prodJoin x L y K` (cone-injective case). -/
theorem nonempty_homeomorph_joinSet_prodJoin {x : E} {L : Set E} {y : F} {K : Set F}
    (hL : IsCompact L) (hLne : L.Nonempty) (hxL : x ∉ L) (hLi : IsConeInjective x L)
    (hK : IsCompact K) (hKne : K.Nonempty) (hyK : y ∉ K) (hKi : IsConeInjective y K) :
    Nonempty (joinSet L K ≃ₜ prodJoin x L y K) := by
  classical
  set A : E × F × ℝ → E × F := fun z => (z.1 + z.2.2 • x, z.2.1 + (1 - z.2.2) • y)
  have hA : Continuous A := by fun_prop
  have hAj : ∀ l k t, A (joinPt l k t) = ((1 - t) • l + t • x, (1 - t) • y + t • k) := by
    intro l k t; simp [A, joinPt, add_comm]
  have hcomp : IsCompact (joinSet L K) := by
    have : joinSet L K =
        (fun p : E × F × ℝ => joinPt p.1 p.2.1 p.2.2) '' (L ×ˢ K ×ˢ Icc (0 : ℝ) 1) := by
      ext z
      constructor
      · rintro ⟨l, hl, k, hk, t, ht, rfl⟩; exact ⟨(l, k, t), ⟨hl, hk, ht⟩, rfl⟩
      · rintro ⟨⟨l, k, t⟩, ⟨hl, hk, ht⟩, rfl⟩; exact ⟨l, hl, k, hk, t, ht, rfl⟩
    rw [this]
    exact (hL.prod (hK.prod isCompact_Icc)).image (by unfold joinPt; fun_prop)
  have := isCompact_iff_compactSpace.1 hcomp
  let g : joinSet L K → prodJoin x L y K := fun z => ⟨A z, by
    obtain ⟨l, hl, k, hk, t, ht, hz⟩ := z.2
    rw [hz, hAj]
    exact ⟨t, ht, l, k, fun _ => hl, fun _ => hk, rfl⟩⟩
  have hg : Continuous g := (hA.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective g := by
    rintro ⟨_, l, hl, k, hk, t, ht, rfl⟩ ⟨_, l', hl', k', hk', t', ht', rfl⟩ h
    have h' := congrArg Subtype.val h
    simp only [g, hAj] at h'
    have e1 := congrArg Prod.fst h'
    have e2 := congrArg Prod.snd h'
    simp only at e1 e2
    have hα : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨-, hll⟩ := cone_param_unique hxL hLi (hα t ht) (hα t' ht') (fun _ => hl)
      (fun _ => hl') (by rw [sub_sub_cancel, sub_sub_cancel]; exact e1)
    rw [add_comm, add_comm ((1 - t') • y)] at e2
    obtain ⟨htt, hkk⟩ := cone_param_unique hyK hKi ht ht' (fun _ => hk) (fun _ => hk') e2
    subst htt
    refine Subtype.ext ?_
    simp only [joinPt]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · by_cases h0 : 1 - t = 0
      · simp [h0]
      · simp [hll h0]
    · by_cases h0 : t = 0
      · simp [h0]
      · simp [hkk h0]
  have hsurj : Function.Surjective g := by
    rintro ⟨_, t, ht, l, k, hl, hk, rfl⟩
    obtain ⟨l₀, hl₀⟩ := hLne
    obtain ⟨k₀, hk₀⟩ := hKne
    have hl' : (if t = 1 then l₀ else l) ∈ L := by split_ifs with h; exacts [hl₀, hl h]
    have hk' : (if t = 0 then k₀ else k) ∈ K := by split_ifs with h; exacts [hk₀, hk h]
    refine ⟨⟨_, _, hl', _, hk', t, ht, rfl⟩, Subtype.ext ?_⟩
    simp only [g, hAj]
    ext
    · by_cases h : t = 1 <;> simp [h]
    · by_cases h : t = 0 <;> simp [h]
  exact ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)⟩

/-- The join of two spheres is not a ball. -/
theorem prodJoin_sphere_sphere_not_ball {x : E} {L : Set E} {y : F} {K : Set F} {p q : ℕ}
    (hLs : IsPLSphere p L) (hxL : x ∉ L) (hLi : IsConeInjective x L)
    (hKs : IsPLSphere q K) (hyK : y ∉ K) (hKi : IsConeInjective y K)
    (hJ : IsPLBallE (p + q + 1) (prodJoin x L y K)) : False := by
  obtain ⟨h⟩ := nonempty_homeomorph_joinSet_prodJoin hLs.isCompact
    hLs.nonempty hxL hLi hKs.isCompact hKs.nonempty hyK hKi
  obtain ⟨e₁⟩ := hLs.join hKs
  obtain ⟨e₂⟩ := hJ
  exact (isEmpty_homeomorph_frontier_unitCube (p + q + 1)).false
    (e₁.toHomeomorph.trans (h.trans e₂.toHomeomorph.symm))

/-- The join of a ball and a sphere is not a sphere. -/
theorem prodJoin_ball_sphere_not_sphere {x : E} {L : Set E} {y : F} {K : Set F} {p q : ℕ}
    (hLb : IsPLBallE p L) (hxL : x ∉ L) (hLi : IsConeInjective x L)
    (hKs : IsPLSphere q K) (hyK : y ∉ K) (hKi : IsConeInjective y K)
    (hJ : IsPLSphere (p + q + 1) (prodJoin x L y K)) : False := by
  have hLpoly : IsCompactPolyhedron L :=
    let ⟨e⟩ := hLb; e.isCompactPolyhedron (isCell_unitCube p).isCompactPolyhedron
  have hLne : L.Nonempty := by
    obtain ⟨e⟩ := hLb
    exact ⟨_, (e.toHomeomorph ⟨0, fun _ => le_rfl, fun _ => zero_le_one⟩).2⟩
  obtain ⟨h⟩ := nonempty_homeomorph_joinSet_prodJoin hLpoly.isCompact hLne hxL hLi
    hKs.isCompact hKs.nonempty hyK hKi
  have hb := hKs.join_ball hLb
  rw [show q + p + 1 = p + q + 1 by ring] at hb
  obtain ⟨e₁⟩ := hJ
  obtain ⟨e₂⟩ := hb
  exact (isEmpty_homeomorph_frontier_unitCube (p + q + 1)).false
    (e₁.toHomeomorph.trans (h.symm.trans ((joinSetSwap L K).trans e₂.toHomeomorph.symm)))

end Interior

/-- **Lemma X, interior clause**: a point of the slice is interior exactly when it is interior in
`σ`. -/
theorem isPLInteriorPoint_slice_iff {c n : ℕ} {σ : Set (E × (Fin c → ℝ))} {b : Fin c → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hσ : IsPLManifold n σ)
    (hv : ∀ x, ∀ u ∈ ball b δ, ((x, u) ∈ σ ↔ (x, b) ∈ σ)) {x : E} (hx : (x, b) ∈ σ) :
    IsPLInteriorPoint (n - c) {x | (x, b) ∈ σ} x ↔ IsPLInteriorPoint n σ (x, b) := by
  classical
  have hS := isPLManifold_slice hδ hσ hv
  set S := {x | (x, b) ∈ σ}
  rcases c with _ | c'
  · -- `c = 0`: `σ = S × {b}`
    have hb : ∀ u : Fin 0 → ℝ, u = b := fun u => funext fun i => i.elim0
    have hσS : σ = S ×ˢ univ := by
      ext ⟨x', u⟩
      simp only [mem_prod, mem_univ, and_true, S, mem_ofPred_eq]
      rw [hb u]
    rcases n with _ | n'
    · exact ⟨fun _ => isPLInteriorPoint_zero hσ hx, fun _ => isPLInteriorPoint_zero hS hx⟩
    have hS' : IsPLManifold (n' + 1) S := hS
    obtain ⟨T, -, hT, -, -, hxT⟩ := exists_triangulation_full hS'.1 hS'.1 subset_rfl hx
    have hN := hS'.isConeNbhd_vertexLink hT hxT
    set L := (TopComb.faceLink T {x}).space
    have hLne : L.Nonempty := by
      obtain ⟨l, hl, -⟩ := mem_of_mem_nhdsWithin (show x ∈ S from hx) hN.2.2.2.2
      exact ⟨l, hl⟩
    have hbset : insert b (coneSet b (∅ : Set (Fin 0 → ℝ))) = univ :=
      eq_univ_of_forall fun u => by rw [hb u]; exact mem_insert _ _
    have hN0 := isConeNbhd_prod_prodJoin (X := S) (Y := univ) (K := (∅ : Set (Fin 0 → ℝ)))
      hN.1 hN.2.1 hN.2.2.1 (by rw [insert_coneSet_of_nonempty hLne]; exact hN.2.2.2.1)
      (by rw [insert_coneSet_of_nonempty hLne]; exact hN.2.2.2.2) isCompactPolyhedron_empty
      (notMem_empty b) (fun _ h => h.elim) (by rw [hbset]) (by rw [hbset]; exact univ_mem)
      (.inl hLne)
    rw [← hσS, prodJoin_empty_right] at hN0
    rw [show n' + 1 - 0 = n' + 1 from rfl, hS'.isPLInteriorPoint_iff hx hN,
      hσ.isPLInteriorPoint_iff hx hN0]
    exact ⟨fun h => h.of_plEquiv (plEquivProdSingleton L b).symm,
      fun h => h.of_plEquiv (plEquivProdSingleton L b)⟩
  obtain ⟨L, K₀, hLpoly, hxL, hLi, hLS, hLN, hK₀S, -, hbK₀, hK₀i, hNσ⟩ :=
    exists_slice_link hδ hσ hv hx
  have hK₀ne : K₀.Nonempty := hK₀S.nonempty
  obtain ⟨n', rfl⟩ := hσ.exists_succ_of_isConeNbhd hx hNσ (prodJoin_nonempty (.inr hK₀ne))
  have hJ := hσ.link_of_isConeNbhd hx hNσ
  have hJM : IsPLManifold n' (prodJoin x L b K₀) := by
    rcases hJ with h | h
    · exact h.isPLManifold
    · exact h.isPLManifold
  obtain ⟨h1, h2⟩ := prodJoin_link c' hLpoly hxL hLi hK₀S hJM
  rw [hσ.isPLInteriorPoint_iff hx hNσ]
  rcases L.eq_empty_or_nonempty with hL0 | hLne
  · have hn := h1 hL0
    subst hL0 hn
    have hS0 : IsPLManifold 0 S := by simpa using hS
    refine ⟨fun _ => ?_, fun _ => by simpa using isPLInteriorPoint_zero hS0 hx⟩
    rw [prodJoin_empty_left]
    exact hK₀S.of_plEquiv (plEquivSingletonProd x K₀).symm
  · obtain ⟨k, rfl, hkL⟩ := h2 hLne
    rw [insert_coneSet_of_nonempty hLne] at hLS hLN
    have hNS : IsConeNbhd S x L := ⟨hLpoly, hxL, hLi, hLS, hLN⟩
    have hdim : c' + 1 + k + 1 - (c' + 1) = k + 1 := by omega
    have hS' : IsPLManifold (k + 1) S := by rw [← hdim]; exact hS
    rw [hdim, hS'.isPLInteriorPoint_iff hx hNS]
    constructor
    · intro hLs
      rcases hJ with hJs | hJb
      · exact hJs
      · exact (prodJoin_sphere_sphere_not_ball hLs hxL hLi hK₀S hbK₀ hK₀i
          (by rw [show k + c' + 1 = c' + 1 + k by ring]; exact hJb)).elim
    · intro hJs
      rcases hkL with hLs | hLb
      · exact hLs
      · exact (prodJoin_ball_sphere_not_sphere hLb hxL hLi hK₀S hbK₀ hK₀i
          (by rw [show k + c' + 1 = c' + 1 + k by ring]; exact hJs)).elim

end TopComb
