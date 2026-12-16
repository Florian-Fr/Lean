module

public import TopComb.TransformationGroups.TubeExistence
public import PaperLib.Geometry.RealAlgebraic.CompactLieModel
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Subgroups near a closed subgroup

Corollaries II.5.6 and II.5.7 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), for a compact group, from slices:

* `SubconjugateNear H`: the conclusion of Corollary II.5.6 for a subgroup `H`: for every
  neighborhood `U` of `e` there is a neighborhood `W ⊆ U` of `e` such that every subgroup
  `K ⊆ W H` has `u⁻¹ K u ⊆ H` for some `u ∈ U`;
* `subconjugateNear_stabilizer_of_isSlice`: it holds for the isotropy group `G_v` of a vector `v`
  of a continuous linear action on a real Banach space with a slice at `v` (the proof of
  Corollary II.5.6, from Corollary II.5.5 and a `K`-fixed vector near `v` obtained by averaging);
* `subconjugateNear_of_orthogonal`: it holds for `H = G_v`, `v` a vector of an orthogonal
  representation with an equivariant retraction of an open invariant neighborhood of `G(v)` onto
  `G(v)`;
* `mem_normalizer_of_forall_conj_mem`: for a compact group with a faithful orthogonal
  representation, `n⁻¹ K n ⊆ K` implies `n ∈ N(K)` for closed `K` (closed subgroups of `O(N)` are
  real algebraic, PaperLib's `isAlgebraicSet_of_isClosed_subgroup_orthogonal`, and the polynomial
  ring is Noetherian);
* `finite_orbitRel_fixedPoints`: the orbit space `(G/H)^K / N(K)` is finite when `H` and its
  closed subgroups satisfy the conclusion of Corollary II.5.6 (Corollary II.5.7).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function Matrix MeasureTheory Filter

namespace TopComb

/-- **Subgroups near `H` are subconjugate to `H`.** The conclusion of Corollary II.5.6 of Bredon,
*Introduction to Compact Transformation Groups*, for a subgroup `H` of `G`: for every
neighborhood `U` of `e` there is a neighborhood `W ⊆ U` of `e` such that every subgroup `K` of `G`
with `K ⊆ W H` satisfies `u⁻¹ K u ⊆ H` for some `u ∈ U`. -/
def SubconjugateNear {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 (1 : G), W ⊆ U ∧ ∀ K : Subgroup G, (K : Set G) ⊆ W * (H : Set G) →
    ∃ u ∈ U, K.map (MulAut.conj u⁻¹).toMonoidHom ≤ H

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Corollary II.5.6 -/

section Corollary6

variable [CompactSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MulAction G E] [ContinuousSMul G E]

/-- **Corollary II.5.6 for a vector with a slice** (the proof of Corollary II.5.6 of Bredon,
*Introduction to Compact Transformation Groups*, p. 87). Let a compact group `G` act continuously
and linearly on a real Banach space `E`, and let `S` be a slice at `v ∈ E`. Then the isotropy
group `G_v` satisfies the conclusion of Corollary II.5.6: a subgroup `K ⊆ W G_v` fixes the
average of `K̄ v`, a vector near `v`, and Corollary II.5.5 applies to it. -/
theorem subconjugateNear_stabilizer_of_isSlice (hlin : ∀ g : G, IsLinearMap ℝ fun w : E => g • w)
    {v : E} {S : Set E} (hS : IsSlice G v S) : SubconjugateNear (stabilizer G v) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := hS.exists_nhds_conj_le hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  set B := Metric.closedBall v (ε / 2)
  have hBV : B ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hcont : Continuous fun g : G => g • v := continuous_id.smul continuous_const
  have hW0 : (fun g : G => g • v) ⁻¹' B ∈ 𝓝 (1 : G) := hcont.continuousAt.preimage_mem_nhds
    (by rw [one_smul]; exact Metric.closedBall_mem_nhds v (half_pos hε))
  refine ⟨U ∩ (fun g : G => g • v) ⁻¹' B, inter_mem hU hW0, inter_subset_left, fun K hK => ?_⟩
  -- Every element of the closure `L` of `K` moves `v` into `B`.
  set L := K.topologicalClosure
  have hKB : ∀ k ∈ K, k • v ∈ B := fun k hk => by
    obtain ⟨w, ⟨-, hw⟩, h, hh, rfl⟩ := hK hk
    rw [mul_smul, show h • v = v from hh]
    exact hw
  have hLB : ∀ k ∈ L, k • v ∈ B := fun k hk =>
    closure_minimal (s := (K : Set G)) (t := (fun g : G => g • v) ⁻¹' B) (fun k hk => hKB k hk)
      (Metric.isClosed_closedBall.preimage hcont)
      (by rwa [← Subgroup.topologicalClosure_coe])
  have : CompactSpace L := isCompact_iff_compactSpace.mp K.isClosed_topologicalClosure.isCompact
  borelize ↥L
  let μ := TauCeti.haarProb L
  let f : L → E := fun k => (k : G) • v
  have hf : Continuous f := hcont.comp continuous_subtype_val
  have hfi : Integrable f μ := by
    simpa only [integrableOn_univ] using
      hf.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  -- The average `y` of `L v` lies in `B` and is fixed by `K`.
  set y := ∫ k, f k ∂μ
  have hyB : y ∈ B := (convex_closedBall v (ε / 2)).integral_mem Metric.isClosed_closedBall
    (Eventually.of_forall fun k => hLB k k.2) hfi
  have hKy : ∀ k ∈ K, k • y = y := fun k hk => by
    let Lk : E →L[ℝ] E := ⟨(hlin k).mk' _, continuous_const_smul k⟩
    have hkL : k ∈ L := K.le_topologicalClosure hk
    have h1 : ∀ l : L, Lk (f l) = f (⟨k, hkL⟩ * l) := fun l => by
      change k • ((l : G) • v) = (k * l) • v
      rw [mul_smul]
    change Lk y = y
    rw [← Lk.integral_comp_comm hfi]
    simp_rw [h1]
    exact integral_mul_left_eq_self f ⟨k, hkL⟩
  obtain ⟨u, hu, hle⟩ := hVU y (hBV hyB)
  exact ⟨u, hu, le_trans (Subgroup.map_mono fun k hk => hKy k hk) hle⟩

end Corollary6

section Orthogonal

variable [CompactSpace G] {m : ℕ}

/-- **Corollary II.5.6 from an orthogonal representation** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary II.5.6, p. 87). Let `ρ : G → O(m)` be a continuous homomorphism
of a compact group, `v ∈ ℝᵐ` a vector with isotropy group `H`, and `r` an equivariant map from an
open invariant set `W ∋ v` into the orbit `G(v)` with `r v = v`. Then for every neighborhood `U`
of `e` there is a neighborhood `W' ⊆ U` of `e` such that every subgroup `K ⊆ W' H` satisfies
`u⁻¹ K u ⊆ H` for some `u ∈ U`. -/
theorem subconjugateNear_of_orthogonal (ρ : G →* orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (v : EuclideanSpace ℝ (Fin m)) (H : Subgroup G)
    (hv : ∀ g : G, toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v ↔ g ∈ H)
    {W : Set (EuclideanSpace ℝ (Fin m))} (hW : IsOpen W) (hvW : v ∈ W)
    (hWG : ∀ g : G, ∀ w ∈ W, toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) w ∈ W)
    (r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (hr : ContinuousOn r W)
    (hrG : ∀ g : G, ∀ w ∈ W, r (toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) w) =
      toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) (r w))
    (hrW : ∀ w ∈ W, ∃ g : G, r w = toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v)
    (hrv : r v = v) : SubconjugateNear H := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  have hH : H = stabilizer G v := by
    ext g
    exact (hv g).symm
  have hS := (isSlice_preimage_of_retraction (x := v) le_rfl hW hvW hWG r hr hrG
    (fun w hw => by
      obtain ⟨g, hg⟩ := hrW w hw
      exact ⟨g, hg.symm⟩) hrv (ContinuousMap.id _) (fun _ _ => rfl) rfl).1
  rw [hH]
  exact subconjugateNear_stabilizer_of_isSlice
    (fun g => (toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ)).isLinear) hS

end Orthogonal

/-! ### Corollary II.5.7 -/

section Corollary7

variable [CompactSpace G]

/-- **Conjugating a closed subgroup into itself.** For a compact group `G` with a faithful
orthogonal representation `ι : G → O(N)`, a closed subgroup `K` and `n ∈ G` with `n⁻¹ K n ⊆ K`,
the element `n` normalizes `K`. The conjugates `n⁻ʲ K nʲ` form a decreasing chain of closed
subgroups; their images in `O(N)` are real algebraic sets (PaperLib's
`isAlgebraicSet_of_isClosed_subgroup_orthogonal`), so their vanishing ideals form an increasing
chain in a Noetherian ring, which stabilizes. -/
theorem mem_normalizer_of_forall_conj_mem {N : ℕ} (ι : G →* orthogonalGroup (Fin N) ℝ)
    (hι : Continuous ι) (hιinj : Injective ι) {K : Subgroup G} (hK : IsClosed (K : Set G))
    {n : G} (hn : ∀ k ∈ K, n⁻¹ * k * n ∈ K) : n ∈ Subgroup.normalizer (K : Set G) := by
  let c : ℕ → G →* orthogonalGroup (Fin N) ℝ := fun j =>
    ι.comp (MulAut.conj (n ^ j)⁻¹).toMonoidHom
  have hc : ∀ j k, c j k = ι ((n ^ j)⁻¹ * k * n ^ j) := fun j k => by
    change ι ((n ^ j)⁻¹ * k * ((n ^ j)⁻¹)⁻¹) = _
    rw [inv_inv]
  let L : ℕ → Subgroup (orthogonalGroup (Fin N) ℝ) := fun j => K.map (c j)
  have hLc : ∀ j, IsClosed (L j : Set (orthogonalGroup (Fin N) ℝ)) := fun j => by
    rw [Subgroup.coe_map]
    refine (hK.isCompact.image ?_).isClosed
    have : ⇑(c j) = fun k => ι ((n ^ j)⁻¹ * k * n ^ j) := funext (hc j)
    rw [this]
    exact hι.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hLanti : ∀ j, L (j + 1) ≤ L j := fun j => by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨n⁻¹ * k * n, hn k hk, ?_⟩
    rw [hc, hc, pow_succ']
    group
  let e : orthogonalGroup (Fin N) ℝ → Fin (N * N) → ℝ :=
    RealAlgebraic.matrixRealCoords N ∘ Subtype.val
  have he : Injective e :=
    (RealAlgebraic.matrixRealCoords N).injective.comp Subtype.val_injective
  let V : ℕ → Set (Fin (N * N) → ℝ) := fun j => e '' (L j : Set (orthogonalGroup (Fin N) ℝ))
  have hV : ∀ j, MvPolynomial.zeroLocus ℝ (MvPolynomial.vanishingIdeal ℝ (V j)) = V j :=
    fun j => (MvPolynomial.zariskiClosure_apply _).symm.trans
      (PaperLib.RealAlgebraic.isAlgebraicSet_of_isClosed_subgroup_orthogonal (L j)
        (hLc j)).zariskiClosure_eq
  -- The vanishing ideals form an increasing chain, which stabilizes.
  let I : ℕ →o Ideal (MvPolynomial (Fin (N * N)) ℝ) :=
    ⟨fun j => MvPolynomial.vanishingIdeal ℝ (V j), monotone_nat_of_le_succ fun j =>
      MvPolynomial.vanishingIdeal_anti_mono (image_mono (hLanti j))⟩
  obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (MvPolynomial (Fin (N * N)) ℝ)) I
  have hVj : V j = V (j + 1) := by
    rw [← hV j, ← hV (j + 1)]
    exact congrArg (MvPolynomial.zeroLocus ℝ) (hj (j + 1) (Nat.le_succ j))
  have hLj : (L j : Set (orthogonalGroup (Fin N) ℝ)) = L (j + 1) := he.image_injective hVj
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hmem : c j h ∈ L (j + 1) := by
      rw [← SetLike.mem_coe, ← hLj]
      exact Subgroup.mem_map_of_mem _ hh
    obtain ⟨k, hk, hkh⟩ := hmem
    rw [hc, hc, pow_succ'] at hkh
    have h1 := hιinj hkh
    have h2 : n⁻¹ * k * n = h := by
      calc n⁻¹ * k * n = n ^ j * ((n * n ^ j)⁻¹ * k * (n * n ^ j)) * (n ^ j)⁻¹ := by group
        _ = n ^ j * ((n ^ j)⁻¹ * h * n ^ j) * (n ^ j)⁻¹ := by rw [h1]
        _ = h := by group
    rw [← h2]
    simpa [mul_assoc] using hk
  · intro hh
    have := hn _ hh
    simpa [mul_assoc] using this

/-- **The fixed points `(G/H)^K` as an `N(K)`-set.** The fixed points of a subgroup `K` on `G/H`,
as an invariant set of the action of the normalizer `N(K)` by left translation. -/
def fixedPointsNormalizer (K H : Subgroup G) :
    SubMulAction (Subgroup.normalizer (K : Set G)) (G ⧸ H) where
  carrier := {q | ∀ k ∈ K, k • q = q}
  smul_mem' n q hq k hk := by
    have hn : (n : G)⁻¹ * k * n ∈ K := (Subgroup.mem_normalizer_iff''.mp n.2 k).mp hk
    change k • ((n : G) • q) = (n : G) • q
    calc k • ((n : G) • q) = (n : G) • (((n : G)⁻¹ * k * n) • q) := by
          rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = (n : G) • q := by rw [hq _ hn]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **Fixed cosets.** The coset `g H` is fixed by `K` exactly when `g⁻¹ K g ⊆ H`. -/
theorem mem_fixedPointsNormalizer_mk_iff {K H : Subgroup G} (g : G) :
    ((g : G ⧸ H) ∈ fixedPointsNormalizer K H) ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  change (∀ k ∈ K, k • (g : G ⧸ H) = g) ↔ _
  constructor
  · intro h k hk
    have := h k⁻¹ (K.inv_mem hk)
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq] at this
    simpa [mul_assoc] using this
  · intro h k hk
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
    simpa [mul_assoc] using h k⁻¹ (K.inv_mem hk)

/-- **Corollary II.5.7 from Corollary II.5.6** (Bredon, *Introduction to Compact Transformation
Groups*, p. 87). Let `G` be a compact group with a faithful orthogonal representation
`ι : G → O(N)`, and let `K`, `H` be closed subgroups such that every closed subgroup of `H`
satisfies the conclusion of Corollary II.5.6 in `H`. Then the orbit space `(G/H)^K / N(K)` of the
action of the normalizer `N(K)` on the fixed points `(G/H)^K` by left translation is finite:
each `N(K)`-orbit is open in the compact set `(G/H)^K`. -/
theorem finite_orbitRel_fixedPointsNormalizer [T2Space G] {N : ℕ}
    (ι : G →* orthogonalGroup (Fin N) ℝ) (hι : Continuous ι) (hιinj : Injective ι)
    {K H : Subgroup G} (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G))
    (h56 : ∀ L : Subgroup H, IsClosed (L : Set H) → SubconjugateNear L) :
    Finite (orbitRel.Quotient (Subgroup.normalizer (K : Set G)) (fixedPointsNormalizer K H)) := by
  have : IsClosed (H : Set G) := hH
  set F := fixedPointsNormalizer K H
  -- Each point of `(G/H)^K` has a neighborhood whose points in `(G/H)^K` lie in its orbit.
  have key : ∀ g : G, (g : G ⧸ H) ∈ F → ∃ O : Set (G ⧸ H), IsOpen O ∧ (g : G ⧸ H) ∈ O ∧
      ∀ q ∈ O, q ∈ F → ∃ n ∈ Subgroup.normalizer (K : Set G), n • (g : G ⧸ H) = q := by
    intro g hg
    rw [mem_fixedPointsNormalizer_mk_iff] at hg
    -- `L₀ = g⁻¹ K g`, a closed subgroup of `H`.
    let C₀ : Set G := (fun k => g⁻¹ * k * g) '' K
    have hC₀ : IsCompact C₀ :=
      hK.isCompact.image ((continuous_const.mul continuous_id).mul continuous_const)
    have hC₀H : C₀ ⊆ H := by
      rintro _ ⟨k, hk, rfl⟩
      exact hg k hk
    let L₀ : Subgroup H := (K.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf H
    have hconj : ∀ (a k : G), (MulAut.conj a⁻¹).toMonoidHom k = a⁻¹ * k * a := fun a k => by
      change a⁻¹ * k * a⁻¹⁻¹ = _
      rw [inv_inv]
    have hL₀ : ∀ l : H, l ∈ L₀ ↔ (l : G) ∈ C₀ := fun l => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      simp only [hconj]
      rfl
    have hL₀c : IsClosed (L₀ : Set H) := by
      have : (L₀ : Set H) = Subtype.val ⁻¹' C₀ := by
        ext l
        exact hL₀ l
      rw [this]
      exact hC₀.isClosed.preimage continuous_subtype_val
    obtain ⟨W₁, hW₁, -, hW₁K⟩ := h56 L₀ hL₀c univ univ_mem
    obtain ⟨W', hW', hW'W₁⟩ := (mem_nhds_subtype _ _ _).mp hW₁
    -- A neighborhood `V` of `e` with `v⁻¹ L₀ v ⊆ W' L₀` for `v ∈ V`.
    have hV : ∀ᶠ v in 𝓝 (1 : G), ∀ l ∈ C₀, v⁻¹ * l * v * l⁻¹ ∈ W' := by
      refine hC₀.eventually_forall_of_forall_eventually fun l _ => ?_
      have hcont : Continuous fun p : G × G => p.1⁻¹ * p.2 * p.1 * p.2⁻¹ :=
        ((continuous_fst.inv.mul continuous_snd).mul continuous_fst).mul continuous_snd.inv
      exact hcont.continuousAt.eventually_mem (by simpa using hW')
    refine ⟨(QuotientGroup.mk : G → G ⧸ H) '' ((g * ·) '' interior {v | ∀ l ∈ C₀,
      v⁻¹ * l * v * l⁻¹ ∈ W'}), QuotientGroup.isOpenMap_coe _
        (isOpenMap_mul_left g _ isOpen_interior),
      ⟨g, ⟨1, mem_interior_iff_mem_nhds.mpr hV, mul_one g⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ hq
    have hv' := interior_subset hv
    rw [mem_fixedPointsNormalizer_mk_iff] at hq
    let K' : Subgroup H := (K.map (MulAut.conj (g * v)⁻¹).toMonoidHom).subgroupOf H
    have hK' : ∀ l : H, l ∈ K' ↔ ∃ k ∈ K, (g * v)⁻¹ * k * (g * v) = l := fun l => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      simp only [hconj]
    have hK'W : (K' : Set H) ⊆ W₁ * (L₀ : Set H) := by
      intro l hl
      obtain ⟨k, hk, hkl⟩ := (hK' l).mp hl
      have hl₀ : g⁻¹ * k * g ∈ C₀ := ⟨k, hk, rfl⟩
      let l₀ : H := ⟨g⁻¹ * k * g, hC₀H hl₀⟩
      refine ⟨l * l₀⁻¹, hW'W₁ ?_, l₀, (hL₀ l₀).mpr hl₀, inv_mul_cancel_right l l₀⟩
      change (l : G) * (g⁻¹ * k * g)⁻¹ ∈ W'
      have : (l : G) = v⁻¹ * (g⁻¹ * k * g) * v := by
        rw [← hkl]
        group
      rw [this]
      exact hv' _ hl₀
    obtain ⟨u, -, hu⟩ := hW₁K K' hK'W
    refine ⟨g * v * u * g⁻¹, mem_normalizer_of_forall_conj_mem ι hι hιinj hK fun k hk => ?_, ?_⟩
    · have hmem : (⟨(g * v)⁻¹ * k * (g * v), hq k hk⟩ : H) ∈ K' := (hK' _).mpr ⟨k, hk, rfl⟩
      have h1 := (hL₀ _).mp (hu (Subgroup.mem_map_of_mem _ hmem))
      obtain ⟨k₂, hk₂, hk₂eq⟩ := h1
      have hconjH : ∀ a b : H, (MulAut.conj a⁻¹).toMonoidHom b = a⁻¹ * b * a := fun a b => by
        change a⁻¹ * b * a⁻¹⁻¹ = _
        rw [inv_inv]
      rw [hconjH] at hk₂eq
      change g⁻¹ * k₂ * g = (u : G)⁻¹ * ((g * v)⁻¹ * k * (g * v)) * u at hk₂eq
      have : (g * v * u * g⁻¹)⁻¹ * k * (g * v * u * g⁻¹) = k₂ := by
        calc (g * v * u * g⁻¹)⁻¹ * k * (g * v * u * g⁻¹)
            = g * ((u : G)⁻¹ * ((g * v)⁻¹ * k * (g * v)) * u) * g⁻¹ := by group
          _ = g * (g⁻¹ * k₂ * g) * g⁻¹ := by rw [hk₂eq]
          _ = k₂ := by group
      rw [this]
      exact hk₂
    · rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right, QuotientGroup.eq]
      convert H.inv_mem u.2 using 1
      group
  -- `(G/H)^K` is compact, and its `N(K)`-orbits are open in it.
  have hFc : IsClosed (F : Set (G ⧸ H)) := by
    change IsClosed {q : G ⧸ H | ∀ k ∈ K, k • q = q}
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const_smul k) continuous_id
  have key' : ∀ q ∈ F, ∃ O : Set (G ⧸ H), IsOpen O ∧ q ∈ O ∧
      ∀ q' ∈ O, q' ∈ F → ∃ n ∈ Subgroup.normalizer (K : Set G), n • q = q' := fun q hq => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact key g hq
  choose O hO hqO hOF using key'
  obtain ⟨t, ht⟩ := hFc.isCompact.elim_finite_subcover (fun q : F => O q q.2)
    (fun q => hO _ _) (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqO q hq⟩)
  refine Finite.of_surjective (fun i : t =>
    (Quotient.mk _ (i : F) : orbitRel.Quotient (Subgroup.normalizer (K : Set G)) F)) ?_
  intro z
  induction z using Quotient.inductionOn with
  | h q =>
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (ht q.2)
    obtain ⟨n, hn, hnq⟩ := hOF i i.2 q hqi q.2
    exact ⟨⟨i, hi⟩, (Quotient.sound (show q ∈ orbit _ i from
      ⟨⟨n, hn⟩, Subtype.ext hnq⟩)).symm⟩

end Corollary7

end TopComb
