module

public import TopComb.TransformationGroups.StraighteningCylinder
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# The Straightening Lemma

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Lemma V.4.1
(pp. 238–241): for a compact Lie group `G` and closed subgroups `H ⊆ K`, the subgroup
`[N(H) ∩ N(K)]/H` of `Homeo_I^G(M_π)`, `π : G/H → G/K`, is a strong deformation retract.

The proof follows the book through the cross-section model (`TopComb.sectionHomeomorph`): an
element `φ` corresponds to the cross section `σ = φ ∘ J`, `σ(t) = [t, x(t)]` with `x(t) ∈ N(H)/H`
for `t < 1` and `σ(1) ∈ N(K)/K`. Write `A = [N(H) ∩ N(K)]/H ⊆ N(H)/H`.

* `TopComb.exists_straighteningDeformation`: a deformation `F` of `G/H` fixing `A`, keeping
  `N(H)/H` in itself and moving a neighbourhood `{δ < η}` of `A` into `A` at time `1`. Here
  `G/H ⊆ ℝᵐ` is an orthogonal neighbourhood retract
  (`isOrthogonalNeighborhoodRetract_of_isPretransitive`),
  `A` is an orbit of `N(H) ∩ N(K)` in `ℝᵐ`, a neighbourhood retract by Corollary II.5.3, and
  `F` follows straight segments towards this retraction, cut off away from `A` (the book takes a
  tube about `A` in `N(H)/H`). `TopComb.exists_straighteningDeformation_equivariant` adds that
  `F` commutes with the left translations by `N(H) ∩ N(K)` and that `δ` is invariant under them.
* The deformation `D₁` of the book applies `F` to the coordinates `x(t)`; the book's continuous
  function `f(φ)` below the lower semicontinuous `g(φ)` (Dowker's theorem) is here an explicit
  continuous function, a minimum over `t` of `max(1 - t, η - δ(x(t)))`.
* `D₂` straightens `σ` near the base: `t ↦ [t, x(min(t, c))]` for `c` decreasing from `1` to
  `1 - f(φ)`, and `D₃` (the "Alexander deformation") then makes the coordinate constant.

The heights are TauCeti's (base at `1`); the book's parameter is `1 - height`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder TopologicalGroup
open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

/-! ### A tube lemma -/

/-- **A uniform tube lemma.** Let `L` be a compact set, `φ` a map to a Hausdorff space and `ψ` a
map on `X × T`, `T` compact, with `ψ(x, t) = z` whenever `x ∈ L` and `φ(x) = y`. Then for every
neighbourhood `W` of `z` there is a neighbourhood `W'` of `y` with `ψ(x, t) ∈ W` whenever
`x ∈ L` and `φ(x) ∈ W'`. -/
theorem exists_nhds_forall_mem_of_isCompact {X Y Z T : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [TopologicalSpace T] [CompactSpace T]
    {L : Set X} (hL : IsCompact L) {φ : X → Y} (hφ : Continuous φ) {ψ : X × T → Z}
    (hψ : Continuous ψ) {y : Y} {z : Z} (h : ∀ x ∈ L, φ x = y → ∀ t, ψ (x, t) = z)
    {W : Set Z} (hW : W ∈ 𝓝 z) : ∃ W' ∈ 𝓝 y, ∀ x ∈ L, φ x ∈ W' → ∀ t, ψ (x, t) ∈ W := by
  obtain ⟨W₀, hW₀W, hW₀, hzW₀⟩ := mem_nhds_iff.1 hW
  have hLy : IsCompact (L ∩ φ ⁻¹' {y}) :=
    hL.inter_right (isClosed_singleton.preimage hφ)
  have hsub : (L ∩ φ ⁻¹' {y}) ×ˢ (univ : Set T) ⊆ ψ ⁻¹' W₀ := by
    rintro ⟨x, t⟩ ⟨⟨hxL, hxy⟩, -⟩
    rw [mem_preimage, h x hxL hxy t]
    exact hzW₀
  obtain ⟨u, v, hu, -, hLu, hTv, huv⟩ :=
    generalized_tube_lemma hLy isCompact_univ (hW₀.preimage hψ) hsub
  refine ⟨(φ '' (L \ u))ᶜ, ((hL.diff hu).image hφ).isClosed.isOpen_compl.mem_nhds ?_,
    fun x hxL hx t => hW₀W (huv ⟨?_, hTv (mem_univ t)⟩)⟩
  · rintro ⟨x, ⟨hxL, hxu⟩, hxy⟩
    exact hxu (hLu ⟨hxL, hxy⟩)
  · by_contra hxu
    exact hx ⟨x, ⟨hxL, hxu⟩, rfl⟩

/-! ### The core `[N(H) ∩ N(K)]/H` -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (hHK : H ≤ K)

/-- The subset `[N(H) ∩ N(K)]/H` of `N(H)/H ⊆ G/H`: the cosets fixed by `H` whose image in `G/K`
is fixed by `K`. -/
def straightCore : Set (G ⧸ H) :=
  {x | x ∈ fixedCosets H ∧ cosetProjection hHK x ∈ fixedCosets K}

variable [CompactSpace G]

theorem mk_mem_straightCore_iff (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) {g : G} :
    (g : G ⧸ H) ∈ straightCore hHK ↔
      g ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_inf, straightCore, mem_ofPred_eq, cosetProjection_mk,
    mk_mem_fixedCosets_iff hH, mk_mem_fixedCosets_iff hK]

theorem mem_straightCore_iff (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    {x : G ⧸ H} : x ∈ straightCore hHK ↔
      ∃ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G),
        (n : G ⧸ H) = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [mk_mem_straightCore_iff hHK hH hK]
    refine ⟨fun hg => ⟨g, hg, rfl⟩, ?_⟩
    rintro ⟨n, hn, hng⟩
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, g = n * h := by
      refine ⟨n⁻¹ * g, ?_, by group⟩
      exact QuotientGroup.eq.1 hng
    have hhN : h ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) :=
      ⟨Subgroup.le_normalizer hh, Subgroup.le_normalizer (hHK hh)⟩
    exact Subgroup.mul_mem _ hn hhN

end Core

/-! ### A deformation of `G/H` near `[N(H) ∩ N(K)]/H` -/

section LocalDeformation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)

omit [CompactSpace G] in
theorem isClosed_straightCore (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    IsClosed (straightCore hHK) :=
  (isClosed_fixedCosets hH).inter
    ((isClosed_fixedCosets hK).preimage (cosetProjection hHK).continuous)

/-- **An equivariant deformation of `G/H` onto `A = [N(H) ∩ N(K)]/H` near `A`** (Bredon,
*Introduction to Compact Transformation Groups*, p. 239). For a compact Lie group `G` and closed
`H ⊆ K` there are a deformation `F` of `G/H`, a map `δ ≥ 0` vanishing on `A` and `0 < η ≤ 1` such
that `F` starts at the identity, fixes `A`, keeps the cosets fixed by `H` (that is, `N(H)/H`) fixed
by `H`, and moves `{δ < η}` into `A` at time `1`; moreover `F` commutes with the left translations
by `N(H) ∩ N(K)` and `δ` is invariant under them (the book's tube about `A` is a union of left
translates of `A`). -/
theorem exists_straighteningDeformation_equivariant (hG : IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    ∃ (F : C(I × G ⧸ H, G ⧸ H)) (δ : C(G ⧸ H, ℝ)) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      (∀ x, F (0, x) = x) ∧ (∀ t, ∀ x ∈ straightCore hHK, F (t, x) = x) ∧
      (∀ t, ∀ x ∈ fixedCosets H, F (t, x) ∈ fixedCosets H) ∧
      (∀ x, δ x < η → F (1, x) ∈ straightCore hHK) ∧ (∀ x ∈ straightCore hHK, δ x = 0) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G), ∀ t x,
        F (t, n • x) = n • F (t, x)) ∧
      ∀ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G), ∀ x,
        δ (n • x) = δ x := by
  classical
  have : T2Space G := hG.t2Space
  have : IsClosed (H : Set G) := hH
  obtain ⟨m, ρ, e, N, r, hρ, he, heq, hN, heN, -, hr, hre, hreq⟩ :=
    isOrthogonalNeighborhoodRetract_of_isPretransitive (L := G) (Y := G ⧸ H) hG
  set P := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hPc : IsClosed (P : Set G) := (isClosed_normalizer hH).inter (isClosed_normalizer hK)
  have hPL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG P hPc
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  set σP : P →* Matrix.orthogonalGroup (Fin m) ℝ := ρ.comp P.subtype
  have hσP : Continuous σP := hρ.comp continuous_subtype_val
  set v := e ((1 : G) : G ⧸ H)
  obtain ⟨O, R, hO, horbO, -, hR, hRorb, hRid, hReq⟩ :=
    exists_retraction_orbit_of_isFiniteDimRealLieGroup hPL σP hσP v
  set A := straightCore hHK
  have horb : ∀ p : P, orthogonalOp σP p v = e ((p : G) : G ⧸ H) := fun p => by
    change orthogonalOp ρ (p : G) (e _) = _
    rw [← heq, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have hrange : range (fun p : P => orthogonalOp σP p v) = e '' A := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, (mk_mem_straightCore_iff hHK hH hK).2 p.2, (horb p).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (mem_straightCore_iff hHK hH hK).1 ha
      exact ⟨⟨n, hn⟩, horb ⟨n, hn⟩⟩
  have hAc : IsCompact A := (isClosed_straightCore hHK hH hK).isCompact
  have hEA : IsCompact (e '' A) := hAc.image he.continuous
  have hAne : (e '' A).Nonempty :=
    ⟨_, (1 : G), (mk_mem_straightCore_iff hHK hH hK).2 (Subgroup.one_mem _), rfl⟩
  have hRA : ∀ a ∈ A, R (e a) = e a := by
    intro a ha
    obtain ⟨p, hp⟩ : e a ∈ range (fun p : P => orthogonalOp σP p v) := hrange ▸ ⟨a, ha, rfl⟩
    rw [← hp]
    exact hRid p
  have hEAO : e '' A ⊆ O := hrange ▸ horbO
  -- straight segments towards the retraction
  let Ψ : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m) := fun w s =>
    (1 - s) • w + s • R w
  have hΨ : ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ => Ψ q.1 q.2) (O ×ˢ univ) := by
    refine ((continuousOn_const.sub continuous_snd.continuousOn).smul
      continuous_fst.continuousOn).add (continuous_snd.continuousOn.smul ?_)
    exact hR.comp continuous_fst.continuousOn fun q hq => hq.1
  have hn : IsOpen ((O ×ˢ univ) ∩ (fun q : EuclideanSpace ℝ (Fin m) × ℝ => Ψ q.1 q.2) ⁻¹' N) :=
    hΨ.isOpen_inter_preimage (hO.prod isOpen_univ) hN
  have hsub : (e '' A) ×ˢ Icc (0 : ℝ) 1 ⊆
      (O ×ˢ univ) ∩ (fun q : EuclideanSpace ℝ (Fin m) × ℝ => Ψ q.1 q.2) ⁻¹' N := by
    rintro ⟨w, s⟩ ⟨⟨a, ha, rfl⟩, -⟩
    refine ⟨⟨hEAO ⟨a, ha, rfl⟩, mem_univ _⟩, ?_⟩
    change (1 - s) • e a + s • R (e a) ∈ N
    rw [hRA a ha, ← add_smul, sub_add_cancel, one_smul]
    exact heN ⟨a, rfl⟩
  obtain ⟨u, v', hu, -, hAu, hIv, huv⟩ :=
    generalized_tube_lemma hEA isCompact_Icc hn hsub
  obtain ⟨ε, hε, hεu⟩ := hEA.exists_thickening_subset_open hu hAu
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hseg : ∀ x : G ⧸ H, Metric.infDist (e x) (e '' A) < ε₀ →
      e x ∈ O ∧ ∀ s ∈ Icc (0 : ℝ) 1, Ψ (e x) s ∈ N := by
    intro x hx
    have hxu : e x ∈ u := hεu (Metric.thickening_mono (min_le_left _ _) _
      ((Metric.mem_thickening_iff_infDist_lt hAne).2 hx))
    refine ⟨(huv (show (e x, (0 : ℝ)) ∈ u ×ˢ v' from
      ⟨hxu, hIv ⟨le_refl 0, zero_le_one⟩⟩)).1.1, fun s hs => ?_⟩
    exact (huv (show (e x, s) ∈ u ×ˢ v' from ⟨hxu, hIv hs⟩)).2
  -- the distance to `e(A)` and the cut-off function
  let δ : C(G ⧸ H, ℝ) := ⟨fun x => Metric.infDist (e x) (e '' A),
    (Metric.continuous_infDist_pt _).comp he.continuous⟩
  let cut : G ⧸ H → ℝ := fun x => min 1 (max 0 (2 - 4 * δ x / ε₀))
  have hcutc : Continuous cut := continuous_const.min (continuous_const.max
    (continuous_const.sub ((continuous_const.mul δ.continuous).div_const _)))
  have hcut0 : ∀ x, 0 ≤ cut x := fun x => le_min zero_le_one (le_max_left _ _)
  have hcut1 : ∀ x, cut x ≤ 1 := fun x => min_le_left _ _
  have hcut_one : ∀ x, δ x ≤ ε₀ / 4 → cut x = 1 := by
    intro x hx
    refine min_eq_left (le_max_of_le_right ?_)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', mul_div_assoc]
    have : δ x / ε₀ ≤ 1 / 4 := by
      rw [div_le_iff₀ hε₀]
      linarith
    linarith
  have hcut_zero : ∀ x, ε₀ / 2 ≤ δ x → cut x = 0 := by
    intro x hx
    have : 2 - 4 * δ x / ε₀ ≤ 0 := by
      rw [sub_nonpos, mul_div_assoc, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
      rw [le_div_iff₀ hε₀]
      linarith
    show min 1 (max 0 (2 - 4 * δ x / ε₀)) = 0
    rw [max_eq_left this]
    exact min_eq_right zero_le_one
  have hts : ∀ (t : I) x, (t : ℝ) * cut x ∈ Icc (0 : ℝ) 1 := fun t x =>
    ⟨mul_nonneg t.2.1 (hcut0 x), by nlinarith [t.2.1, t.2.2, hcut0 x, hcut1 x]⟩
  let F₀ : I × G ⧸ H → G ⧸ H := fun q => r (Ψ (e q.2) (q.1 * cut q.2))
  have hF₀zero : ∀ q : I × G ⧸ H, cut q.2 = 0 → F₀ q = q.2 := by
    intro q hq
    change r ((1 - (q.1 : ℝ) * cut q.2) • e q.2 + ((q.1 : ℝ) * cut q.2) • R (e q.2)) = q.2
    rw [hq, mul_zero, sub_zero, one_smul, zero_smul, add_zero, hre]
  have hF₀c : Continuous F₀ := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases hx : δ x < ε₀
    · obtain ⟨hxO, hxN⟩ := hseg x hx
      have hRe : ContinuousAt (fun q : I × G ⧸ H => R (e q.2)) (t, x) :=
        ContinuousAt.comp (g := R) (f := fun q : I × G ⧸ H => e q.2)
          (hR.continuousAt (hO.mem_nhds hxO)) (he.continuous.comp continuous_snd).continuousAt
      have hs : ContinuousAt (fun q : I × G ⧸ H => (q.1 : ℝ) * cut q.2) (t, x) :=
        ((continuous_subtype_val.comp continuous_fst).mul (hcutc.comp continuous_snd)).continuousAt
      have hΨc : ContinuousAt (fun q : I × G ⧸ H => Ψ (e q.2) ((q.1 : ℝ) * cut q.2)) (t, x) :=
        ((continuousAt_const.sub hs).smul
          (he.continuous.comp continuous_snd).continuousAt).add (hs.smul hRe)
      exact ContinuousAt.comp (g := r)
        (f := fun q : I × G ⧸ H => Ψ (e q.2) ((q.1 : ℝ) * cut q.2))
        (hr.continuousAt (hN.mem_nhds (hxN _ (hts t x)))) hΨc
    · have hev : ∀ᶠ q in 𝓝 (t, x), F₀ q = q.2 := by
        have : ∀ᶠ q : I × G ⧸ H in 𝓝 (t, x), ε₀ / 2 < δ q.2 :=
          (δ.continuous.comp continuous_snd).continuousAt.eventually
            (lt_mem_nhds (show ε₀ / 2 < δ x by linarith [not_lt.1 hx, hε₀]))
        filter_upwards [this] with q hq
        exact hF₀zero q (hcut_zero _ hq.le)
      exact continuousAt_snd.congr (hev.mono fun q hq => hq.symm)
  -- invariance under `N(H) ∩ N(K)`
  have hAinv : ∀ n ∈ P, ∀ x ∈ A, n • x ∈ A := by
    intro n hn x hx
    obtain ⟨n', hn', rfl⟩ := (mem_straightCore_iff hHK hH hK).1 hx
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    exact (mk_mem_straightCore_iff hHK hH hK).2 (Subgroup.mul_mem _ hn hn')
  have hδinv : ∀ n ∈ P, ∀ x, δ (n • x) = δ x := by
    intro n hn x
    have hiso : Isometry (orthogonalOp ρ n) :=
      Isometry.of_dist_eq fun v w => dist_orthogonalMulAction_smul ρ n v w
    have himg : orthogonalOp ρ n '' (e '' A) = e '' A := by
      ext w
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨n • a, hAinv n hn a ha, heq n a⟩
      · rintro ⟨a, ha, rfl⟩
        refine ⟨e (n⁻¹ • a), ⟨_, hAinv _ (Subgroup.inv_mem _ hn) a ha, rfl⟩, ?_⟩
        rw [← heq, smul_inv_smul]
    change Metric.infDist (e (n • x)) (e '' A) = Metric.infDist (e x) (e '' A)
    rw [heq, ← Metric.infDist_image hiso (x := e x) (t := e '' A), himg]
  have hFinv : ∀ n ∈ P, ∀ (t : I) x, F₀ (t, n • x) = n • F₀ (t, x) := by
    intro n hn t x
    have hcut : cut (n • x) = cut x := by
      change min 1 (max 0 (2 - 4 * δ (n • x) / ε₀)) = min 1 (max 0 (2 - 4 * δ x / ε₀))
      rw [hδinv n hn x]
    by_cases hcutx : cut x = 0
    · rw [hF₀zero (t, n • x) (hcut.trans hcutx), hF₀zero (t, x) hcutx]
    have hδx : δ x < ε₀ := by
      by_contra hc
      exact hcutx (hcut_zero x (by linarith [not_lt.1 hc]))
    obtain ⟨hxO, hxN⟩ := hseg x hδx
    change r (Ψ (e (n • x)) ((t : ℝ) * cut (n • x))) = n • r (Ψ (e x) ((t : ℝ) * cut x))
    rw [hcut, ← hreq n _ (hxN _ (hts t x))]
    congr 1
    change (1 - (t : ℝ) * cut x) • e (n • x) + ((t : ℝ) * cut x) • R (e (n • x)) =
      orthogonalOp ρ n ((1 - (t : ℝ) * cut x) • e x + ((t : ℝ) * cut x) • R (e x))
    have hR' : R (orthogonalOp ρ n (e x)) = orthogonalOp ρ n (R (e x)) := hReq ⟨n, hn⟩ (e x) hxO
    rw [heq, hR', map_add, map_smul, map_smul]
  refine ⟨⟨F₀, hF₀c⟩, δ, ε₀ / 4, by positivity, by linarith [min_le_right ε 1], fun x => ?_,
    fun t x hx => ?_, fun t x hx => ?_, fun x hx => ?_, fun x hx => ?_, hFinv, hδinv⟩
  · change r ((1 - ((0 : I) : ℝ) * cut x) • e x + (((0 : I) : ℝ) * cut x) • R (e x)) = x
    rw [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul, zero_smul, add_zero, hre]
  · change r ((1 - (t : ℝ) * cut x) • e x + ((t : ℝ) * cut x) • R (e x)) = x
    rw [hRA x hx, ← add_smul, sub_add_cancel, one_smul, hre]
  · intro h hh
    by_cases hcutx : cut x = 0
    · change h • F₀ (t, x) = F₀ (t, x)
      rw [hF₀zero (t, x) hcutx]
      exact hx h hh
    have hδx : δ x < ε₀ := by
      by_contra hc
      exact hcutx (hcut_zero x (by linarith [not_lt.1 hc]))
    obtain ⟨hxO, hxN⟩ := hseg x hδx
    obtain ⟨a, ha, hae⟩ : R (e x) ∈ e '' A := hrange ▸ hRorb (e x) hxO
    have hfix : ∀ y ∈ fixedCosets H, orthogonalOp ρ h (e y) = e y := fun y hy => by
      rw [← heq, hy h hh]
    change h • r (Ψ (e x) ((t : ℝ) * cut x)) = r (Ψ (e x) ((t : ℝ) * cut x))
    rw [← hreq h _ (hxN _ (hts t x))]
    congr 1
    change orthogonalOp ρ h ((1 - (t : ℝ) * cut x) • e x + ((t : ℝ) * cut x) • R (e x)) =
      (1 - (t : ℝ) * cut x) • e x + ((t : ℝ) * cut x) • R (e x)
    rw [map_add, map_smul, map_smul, hfix x hx, ← hae, hfix a ha.1]
  · have hδx : δ x < ε₀ := lt_of_lt_of_le hx (by linarith)
    obtain ⟨hxO, -⟩ := hseg x hδx
    obtain ⟨a, ha, hae⟩ : R (e x) ∈ e '' A := hrange ▸ hRorb (e x) hxO
    change r ((1 - ((1 : I) : ℝ) * cut x) • e x + (((1 : I) : ℝ) * cut x) • R (e x)) ∈ A
    rw [hcut_one x hx.le, Set.Icc.coe_one, mul_one, sub_self, zero_smul, zero_add, one_smul, ← hae,
      hre]
    exact ha
  · exact Metric.infDist_zero_of_mem ⟨x, hx, rfl⟩

/-- **A deformation of `G/H` onto `A = [N(H) ∩ N(K)]/H` near `A`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 239). For a compact Lie group `G` and closed `H ⊆ K` there are
a deformation `F` of `G/H`, a map `δ ≥ 0` vanishing on `A` and `0 < η ≤ 1` such that `F` starts
at the identity, fixes `A`, keeps the cosets fixed by `H` (that is, `N(H)/H`) fixed by `H`, and
moves `{δ < η}` into `A` at time `1`. -/
theorem exists_straighteningDeformation (hG : IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    ∃ (F : C(I × G ⧸ H, G ⧸ H)) (δ : C(G ⧸ H, ℝ)) (η : ℝ), 0 < η ∧ η ≤ 1 ∧
      (∀ x, F (0, x) = x) ∧ (∀ t, ∀ x ∈ straightCore hHK, F (t, x) = x) ∧
      (∀ t, ∀ x ∈ fixedCosets H, F (t, x) ∈ fixedCosets H) ∧
      (∀ x, δ x < η → F (1, x) ∈ straightCore hHK) ∧ (∀ x ∈ straightCore hHK, δ x = 0) := by
  obtain ⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7, -, -⟩ :=
    exists_straighteningDeformation_equivariant hHK hG hH hK
  exact ⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7⟩

end LocalDeformation

end TopComb
