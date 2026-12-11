module

public import TopComb.Unknot.SublevelChart
public import TopComb.Unknot.Model
public import TopComb.PLMfd.Sphere
public import TopComb.RegNbhd.Compare

@[expose] public section

/-!
# Boundary points of embedded cubes in a chart

`image_mem_nhdsWithin_iff`: let `a` be a PL map, injective on `[-1,1]^m`, with image in `M`, and
let `a q` lie in the ball of a chart piece of `M`. Then `a ([-1,1]^m)` is a neighbourhood of
`a q` in `M` if and only if `‖q‖ < 1`.

Route. Cut a small box `Q' = Icc lo hi = [-1,1]^m ∩ closedBall q δ` around `q` (an affine image
`T [0,1]^m` of the unit cube) whose image lies in the chart ball. In the chart, `P' = h a T [0,1]^m`
is a PL `m`-ball in `ℝ^m`, so its PL boundary is its frontier (`plBoundary_eq_frontier`), i.e.
`h (a q)` is interior to `P'` iff `T⁻¹ q` is off the frontier of `[0,1]^m`, iff `‖q‖ < 1`.
Interior points of `P'` pull back to neighbourhoods in `M` (continuity of `h`), and
neighbourhoods in `M` push forward to neighbourhoods of `h (a q)` (continuity of `g` and of the
inverse of `a`).
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb

/-- The inverse of a map continuous and injective on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty X] {s : Set X} (hs : IsCompact s) {f : X → Y}
    (hf : ContinuousOn f s) (hinj : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ s), ((hs.inter_left ht).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, x, hx, rfl⟩
    rw [Set.mem_preimage, hinj.leftInvOn_invFunOn hx] at hyt
    exact ⟨⟨x, ⟨hyt, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    rw [Set.mem_preimage, hinj.leftInvOn_invFunOn hx]
    exact hxt

/-- A point of the closed unit ball (sup norm) is on the sphere iff some coordinate is `±1`. -/
theorem norm_eq_one_iff_exists {m : ℕ} {q : Fin m → ℝ} (hq : ‖q‖ ≤ 1) :
    ‖q‖ = 1 ↔ ∃ i, q i = -1 ∨ q i = 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : ‖q‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
      have h1 := norm_le_pi_norm q i
      rw [Real.norm_eq_abs] at h1 ⊢
      rcases lt_or_eq_of_le (h1.trans hq) with h2 | h2
      · exact h2
      · rcases abs_eq (zero_le_one) |>.1 h2 with h3 | h3
        · exact absurd h3 (hc i).2
        · exact absurd h3 (hc i).1
    linarith
  · rintro ⟨i, hi⟩
    refine le_antisymm hq ?_
    have := norm_le_pi_norm q i
    rw [Real.norm_eq_abs] at this
    rcases hi with hi | hi <;> rw [hi] at this <;> norm_num at this <;> linarith

/-- The box map `v ↦ lo + (hi - lo) * v`. -/
def boxMap {m : ℕ} (lo hi : Fin m → ℝ) : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
  ContinuousAffineMap.const ℝ (Fin m → ℝ) lo +
    (ContinuousLinearMap.pi fun i => (hi i - lo i) • ContinuousLinearMap.proj i).toContinuousAffineMap

theorem boxMap_apply {m : ℕ} (lo hi v : Fin m → ℝ) (i : Fin m) :
    boxMap lo hi v i = lo i + (hi i - lo i) * v i := by
  simp [boxMap]

/-- Points of a box `Icc lo hi` are box images of points of the unit cube, and conversely. -/
theorem boxMap_surj {m : ℕ} {lo hi : Fin m → ℝ} (hlh : ∀ i, lo i < hi i) {w : Fin m → ℝ}
    (hw : ∀ i, lo i ≤ w i ∧ w i ≤ hi i) : ∃ z ∈ unitCube m, boxMap lo hi z = w := by
  refine ⟨fun i => (w i - lo i) / (hi i - lo i), ⟨fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
  · exact div_nonneg (sub_nonneg.2 (hw i).1) (sub_pos.2 (hlh i)).le
  · exact (div_le_one (sub_pos.2 (hlh i))).2 (by linarith [(hw i).2])
  · rw [boxMap_apply]
    field_simp [(sub_pos.2 (hlh i)).ne']
    ring

theorem boxMap_mem {m : ℕ} {lo hi : Fin m → ℝ} (hlh : ∀ i, lo i < hi i) {z : Fin m → ℝ}
    (hz : z ∈ unitCube m) (i : Fin m) : lo i ≤ boxMap lo hi z i ∧ boxMap lo hi z i ≤ hi i := by
  rw [boxMap_apply]
  have h1 := hz.1 i
  have h2 := hz.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
  have h3 := (sub_pos.2 (hlh i)).le
  constructor <;> nlinarith

theorem boxMap_injective {m : ℕ} {lo hi : Fin m → ℝ} (hlh : ∀ i, lo i < hi i) :
    Function.Injective (boxMap lo hi) := fun z z' h => funext fun i => by
  have := congrFun h i
  rw [boxMap_apply, boxMap_apply] at this
  have := (sub_pos.2 (hlh i)).ne'
  have h' : (hi i - lo i) * z i = (hi i - lo i) * z' i := by linarith
  exact mul_left_cancel₀ this h'

/-- **Embedded cubes in a chart: neighbourhoods exactly at interior points.** -/
theorem image_mem_nhdsWithin_iff {s m : ℕ} {M : Set (Fin s → ℝ)} (P : ChartPiece s m M)
    {a : (Fin m → ℝ) → Fin s → ℝ} (ha : TauCeti.IsPLOn a (Cube m)) (hinj : InjOn a (Cube m))
    (haM : a '' Cube m ⊆ M) {q : Fin m → ℝ} (hq : q ∈ Cube m) (hqb : a q ∈ ball P.x P.r) :
    a '' Cube m ∈ 𝓝[M] (a q) ↔ ‖q‖ < 1 := by
  classical
  have hqn : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 hq
  have hqi : ∀ i, -1 ≤ q i ∧ q i ≤ 1 := fun i => by
    have := (norm_le_pi_norm q i).trans hqn
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 this
  have hreg : ∀ y ∈ ball P.x P.r ∩ M, y ∈ P.B := fun y hy =>
    P.ball_sub ⟨ball_subset_closedBall hy.1, hy.2⟩
  -- a radius in the domain keeping the image in the chart ball
  set η := P.r - dist (a q) P.x with hηdef
  have hη : 0 < η := sub_pos.2 (mem_ball.1 hqb)
  obtain ⟨δ₀, hδ₀, hδa⟩ := Metric.continuousWithinAt_iff.1 (ha.continuousOn q hq) η hη
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hball' : ∀ w ∈ Cube m, dist w q ≤ δ → a w ∈ ball P.x P.r ∩ M := fun w hw hwq => by
    refine ⟨?_, haM ⟨w, hw, rfl⟩⟩
    have := hδa hw (lt_of_le_of_lt hwq (by linarith))
    rw [mem_ball]
    linarith [dist_triangle (a w) (a q) P.x]
  -- the box
  set lo : Fin m → ℝ := fun i => max (-1) (q i - δ)
  set hi : Fin m → ℝ := fun i => min 1 (q i + δ)
  have hlh : ∀ i, lo i < hi i := fun i => max_lt (lt_min (by norm_num) (by linarith [(hqi i).1]))
    (lt_min (by linarith [(hqi i).2]) (by linarith))
  set T := boxMap lo hi
  have hTbox : ∀ z ∈ unitCube m, T z ∈ Cube m ∧ dist (T z) q ≤ δ := fun z hz => by
    have hb := boxMap_mem hlh hz
    refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_),
      (dist_pi_le_iff hδ.le).2 fun i => ?_⟩
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨(le_max_left _ _).trans (hb i).1, (hb i).2.trans (min_le_left _ _)⟩
    · rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(le_max_right (-1 : ℝ) (q i - δ)).trans (hb i).1],
        by linarith [(hb i).2.trans (min_le_right (1 : ℝ) (q i + δ))]⟩
  have hqbox : ∀ i, lo i ≤ q i ∧ q i ≤ hi i := fun i =>
    ⟨max_le (hqi i).1 (by linarith), le_min (hqi i).2 (by linarith)⟩
  obtain ⟨z₀, hz₀, hTz₀⟩ := boxMap_surj hlh hqbox
  -- the chart image of the box
  set G : (Fin m → ℝ) → Fin m → ℝ := fun z => P.h (a (T z))
  have hGB : ∀ z ∈ unitCube m, a (T z) ∈ P.B := fun z hz =>
    hreg _ (hball' _ (hTbox z hz).1 (hTbox z hz).2)
  have hGpl : TauCeti.IsPLOn G (unitCube m) :=
    P.h_pl.comp (ha.comp (TauCeti.isPLOn_continuousAffineMap T _) fun z hz => (hTbox z hz).1)
      fun z hz => hGB z hz
  have hhinj : InjOn P.h P.B := fun y hy y' hy' h => by
    rw [← P.gh hy, ← P.gh hy', h]
  have hGinj : InjOn G (unitCube m) := fun z hz z' hz' h =>
    boxMap_injective hlh (hinj (hTbox z hz).1 (hTbox z' hz').1 (hhinj (hGB z hz) (hGB z' hz') h))
  let e := PLEquiv.ofInjOn' (isCell_unitCube m).isCompactPolyhedron hGpl hGinj rfl
  have he : ∀ z : unitCube m, (e.toHomeomorph z : Fin m → ℝ) = G z := fun z =>
    PLEquiv.ofInjOn'_apply (isCell_unitCube m).isCompactPolyhedron hGpl hGinj rfl z
  have hPc : IsClosed (G '' unitCube m) :=
    ((isCompact_unitCube m).image_of_continuousOn hGpl.continuousOn).isClosed
  have hbd : plBoundary m (G '' unitCube m) = frontier (G '' unitCube m) :=
    plBoundary_eq_frontier ⟨e⟩ hPc
  have hGz₀ : G z₀ = P.h (a q) := by show P.h (a (T z₀)) = _; rw [hTz₀]
  have hfr : G z₀ ∈ frontier (G '' unitCube m) ↔ z₀ ∈ frontier (unitCube m) := by
    rw [← hbd, e.plBoundary_eq]
    constructor
    · rintro ⟨z, hzfr, hz⟩
      have hz' : G z₀ = G z := hz.trans (he z)
      rw [hGinj hz₀ z.2 hz']
      exact hzfr
    · intro h
      exact ⟨⟨z₀, hz₀⟩, h, (he ⟨z₀, hz₀⟩).symm⟩
  have hz₀fr : z₀ ∈ frontier (unitCube m) ↔ ‖q‖ = 1 := by
    rw [frontier_unitCube, norm_eq_one_iff_exists hqn]
    have hz : ∀ i, z₀ i = (q i - lo i) / (hi i - lo i) := fun i => by
      have := congrFun hTz₀ i
      rw [boxMap_apply] at this
      field_simp [(sub_pos.2 (hlh i)).ne']
      linarith
    have hlo : ∀ i, q i = lo i ↔ q i = -1 := fun i => by
      constructor
      · intro h
        rcases le_total (-1 : ℝ) (q i - δ) with h' | h'
        · have : lo i = q i - δ := max_eq_right h'
          linarith
        · have : lo i = -1 := max_eq_left h'
          linarith
      · intro h
        show q i = max (-1) (q i - δ)
        rw [max_eq_left (by linarith)]
        exact h
    have hhi : ∀ i, q i = hi i ↔ q i = 1 := fun i => by
      constructor
      · intro h
        rcases le_total (1 : ℝ) (q i + δ) with h' | h'
        · have : hi i = 1 := min_eq_left h'
          linarith
        · have : hi i = q i + δ := min_eq_right h'
          linarith
      · intro h
        show q i = min 1 (q i + δ)
        rw [min_eq_left (by linarith)]
        exact h
    constructor
    · rintro ⟨-, i, h | h⟩
      · refine ⟨i, Or.inl ((hlo i).1 ?_)⟩
        rw [hz, div_eq_zero_iff] at h
        rcases h with h | h
        · linarith
        · exact absurd h (sub_pos.2 (hlh i)).ne'
      · refine ⟨i, Or.inr ((hhi i).1 ?_)⟩
        rw [hz, div_eq_one_iff_eq (sub_pos.2 (hlh i)).ne'] at h
        linarith
    · rintro ⟨i, h | h⟩
      · refine ⟨hz₀, i, Or.inl ?_⟩
        rw [hz, (hlo i).2 h, sub_self, zero_div]
      · refine ⟨hz₀, i, Or.inr ?_⟩
        rw [hz]
        exact (div_eq_one_iff_eq (sub_pos.2 (hlh i)).ne').2 (by rw [(hhi i).2 h])
  have hqB : a q ∈ P.B := hreg _ ⟨hqb, haM ⟨q, hq, rfl⟩⟩
  have hBnhds : P.B ∈ 𝓝[M] (a q) :=
    mem_nhdsWithin.2 ⟨ball P.x P.r, isOpen_ball, hqb, fun y hy => hreg y ⟨hy.1, hy.2⟩⟩
  constructor
  · -- a neighbourhood: `h (a q)` is interior to `(G '' unitCube m)`
    intro hN
    by_contra hge
    have hq1 : ‖q‖ = 1 := le_antisymm hqn (not_lt.1 hge)
    have hGfr := hfr.2 (hz₀fr.2 hq1)
    refine (hPc.frontier_eq ▸ hGfr).2 ?_
    -- `(G '' unitCube m)` is a neighbourhood of `G z₀`
    have hainv := continuousOn_invFunOn_of_isCompact (isCompact_closedBall (0 : Fin m → ℝ) 1)
      ha.continuousOn hinj
    have hainvq : Function.invFunOn a (Cube m) (a q) = q := hinj.leftInvOn_invFunOn hq
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ := Metric.continuousWithinAt_iff.1
      (hainv (a q) ⟨q, hq, rfl⟩) δ hδ
    obtain ⟨κ₂, hκ₂, hκ₂'⟩ := Metric.mem_nhdsWithin_iff.1 hN
    have hhint : P.h (a q) ∈ interior (unitCube m) :=
      P.h_int ⟨ball_subset_closedBall hqb, haM ⟨q, hq, rfl⟩⟩
    have hgc : ContinuousWithinAt P.g (unitCube m) (P.h (a q)) :=
      P.g_pl.continuousOn _ (interior_subset hhint)
    obtain ⟨κ₃, hκ₃, hκ₃'⟩ := Metric.continuousWithinAt_iff.1 hgc (min κ₁ κ₂)
      (lt_min hκ₁ hκ₂)
    obtain ⟨κ₄, hκ₄, hκ₄'⟩ := Metric.isOpen_iff.1 isOpen_interior _ hhint
    rw [hGz₀, mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.2 ⟨min κ₃ κ₄, lt_min hκ₃ hκ₄, fun z hz => ?_⟩
    have hzc : z ∈ unitCube m :=
      interior_subset (hκ₄' (ball_subset_ball (min_le_right _ _) hz))
    have hgz := hκ₃' hzc (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))
    rw [P.gh hqB] at hgz
    set y := P.g z
    have hyM : y ∈ M := P.B_sub (P.g_maps hzc)
    have hyN : y ∈ a '' Cube m :=
      hκ₂' ⟨mem_ball.2 (lt_of_lt_of_le hgz (min_le_right _ _)), hyM⟩
    have hw := hκ₁' hyN (lt_of_lt_of_le hgz (min_le_left _ _))
    rw [hainvq] at hw
    set w := Function.invFunOn a (Cube m) y
    have hwC : w ∈ Cube m := Function.invFunOn_mem hyN
    have hwy : a w = y := Function.invFunOn_eq hyN
    have hwbox : ∀ i, lo i ≤ w i ∧ w i ≤ hi i := fun i => by
      have h1 := (norm_le_pi_norm w i).trans (mem_closedBall_zero_iff.1 hwC)
      have h2 := (dist_le_pi_dist w q i).trans hw.le
      rw [Real.norm_eq_abs, abs_le] at h1
      rw [Real.dist_eq, abs_le] at h2
      exact ⟨max_le h1.1 (by linarith), le_min h1.2 (by linarith)⟩
    obtain ⟨z', hz', hTz'⟩ := boxMap_surj hlh hwbox
    refine ⟨z', hz', ?_⟩
    show P.h (a (T z')) = z
    rw [hTz', hwy, P.hg hzc]
  · -- `‖q‖ < 1`: `h (a q)` is interior to `(G '' unitCube m)`, and pulls back to a neighbourhood
    intro hlt
    have hnfr : G z₀ ∉ frontier (G '' unitCube m) := fun h => (ne_of_lt hlt) (hz₀fr.1 (hfr.1 h))
    have hint : G z₀ ∈ interior (G '' unitCube m) := by
      by_contra h
      exact hnfr ⟨subset_closure ⟨z₀, hz₀, rfl⟩, h⟩
    rw [hGz₀] at hint
    have hpre : P.h ⁻¹' interior (G '' unitCube m) ∈ 𝓝[P.B] (a q) :=
      (P.h_pl.continuousOn _ hqB).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hint)
    refine Filter.mem_of_superset (Filter.inter_mem hBnhds (nhdsWithin_le_of_mem hBnhds hpre))
      fun y ⟨hyB, hyP⟩ => ?_
    obtain ⟨z, hz, hzy⟩ := interior_subset hyP
    refine ⟨T z, (hTbox z hz).1, ?_⟩
    exact hhinj (hGB z hz) hyB hzy

section Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **No plateaus at small levels.** A PL function `ψ ≥ 0` on a compact polyhedron has, for all
small `ε > 0`, no local maximum at the level `ε`. -/
theorem eventually_noPlateau {P : Set E} (hP : IsCompactPolyhedron P) {ψ : E → ℝ}
    (hψ : TauCeti.IsPLOn ψ P) (hψ0 : ∀ x ∈ P, 0 ≤ ψ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ P, ψ x = ε → ∀ U ∈ 𝓝 x, ∃ y ∈ P ∩ U, ε < ψ y := by
  classical
  obtain ⟨K, ⟨hKf, hKP⟩, -, hKA⟩ := hP.exists_triangulation (ι := Empty) (Y := Empty.elim)
    (fun i => i.elim) (fun i => i.elim) (M := Unit) (F := ℝ) (f := fun _ => ψ) (fun _ => hψ)
  set T : Finset E := hKf.toFinset.biUnion id
  have hvP : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ P := fun s hs v hv =>
    hKP ▸ K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  have hT : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ T := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hKf.mem_toFinset.2 hs, hv⟩
  filter_upwards [self_mem_nhdsWithin, TopComb.RegNbhd.eventually_lt_of_finite T (fun _ : Unit => ψ)
    fun _ v hv => by
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      exact hψ0 v (hvP s (hKf.mem_toFinset.1 hs) v hvs)] with ε (hε : 0 < ε) hthr
  intro x hx hxε U hU
  rw [← hKP] at hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨A, hA⟩ := hKA s hs ()
  -- a vertex above the level
  obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, ε < ψ v := by
    by_contra hc
    push Not at hc
    have hle : ∀ v ∈ s, A v ≤ 0 := fun v hv => by
      rw [← hA (subset_convexHull ℝ _ hv)]
      have h1 := hc v hv
      by_contra h2
      exact absurd (hthr () v (hT s hs v hv) (ne_of_gt (not_le.1 h2))) (not_lt.2 h1)
    have : A x ≤ 0 := by
      have hconv : Convex ℝ {y : E | A y ≤ 0} :=
        (convex_Iic (0 : ℝ)).affine_preimage A.toAffineMap
      exact convexHull_min (fun y hy => hle y hy) hconv hxs
    rw [← hA hxs] at this
    linarith
  -- move towards `v`
  have hvc : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap x v t :=
    AffineMap.lineMap_continuous
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x v t ∈ U :=
    nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (by simpa using hU))
  obtain ⟨t, htU, ht⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hyc : AffineMap.lineMap x v t ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).lineMap_mem hxs hvc ⟨ht.1.le, ht.2.le⟩
  refine ⟨_, ⟨hKP ▸ K.convexHull_subset_space hs hyc, htU⟩, ?_⟩
  have hlin : A (AffineMap.lineMap x v t) = AffineMap.lineMap (A x) (A v) t :=
    A.toAffineMap.apply_lineMap x v t
  rw [hA hyc, hlin, ← hA hxs, ← hA hvc, hxε, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  nlinarith [ht.1, ht.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For all small `ε`, the sublevel set of a neighbourhood function lies in any open set
containing the zero set. -/
theorem eventually_sublevel_subset {P : Set E} (hP : IsCompact P) {ψ : E → ℝ}
    (hψ : ContinuousOn ψ P) (hψ0 : ∀ x ∈ P, 0 ≤ ψ x) {U : Set E} (hU : IsOpen U)
    (hZ : ∀ x ∈ P, ψ x = 0 → x ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x ∈ P | ψ x ≤ ε} ⊆ U := by
  set K := P ∩ Uᶜ
  have hK : IsCompact K := hP.inter_right hU.isClosed_compl
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ ψ x := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hψ.mono inter_subset_left)
    refine ⟨ψ x₀, lt_of_le_of_ne (hψ0 x₀ hx₀.1) fun h => hx₀.2 (hZ x₀ hx₀.1 h.symm),
      fun x hx => hmin hx⟩
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  intro x ⟨hxP, hxε⟩
  by_contra hxU
  linarith [hcK x ⟨hxP, hxU⟩, hε.2]

end Plateau

end TopComb
