module

public import TopComb.PLTop.Whitney.WallBox
public import TopComb.PLTop.Whitney.Path
public import TopComb.PLTop.Surgery.GBase

@[expose] public section

/-!
# The straightened generic path of the `F`-box

The box of `F` in the injective Whitney move (`PLTop/Whitney/WallBox.lean`) needs a straight core
segment along which `F` is two-piece. The segment `[u_X, u_Y]` may meet the codimension-two
skeleton of the walls of `F`; the generic two-segment path `a → c → b` (`exists_generic_apex`)
does not, and the bend of `PLTop/Surgery/GBase.lean` (`bend_line`) takes the straight line
`a + t d₁`, `d₁ = 2 (c - a)`, to it.

`exists_straight_path`: for `F` PL on the cube and affine near `a` and `b`, there are an apex `c`
near the midpoint (with the path inside a given open set) and a functional `ℓ` for the bend such
that `F ∘ bend` is two-piece along `d₁` at every point `a + t d₁`, `t ∈ [0, 1]`. The apex is
chosen off the walls of `F` and off the line through `a` and `b` (so that `d₁` and the bend
vector are independent).
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace TopComb

namespace WallBox

variable {p d : ℕ}

/-- A nonzero affine functional vanishing at two distinct points, in dimension `≥ 2`. -/
theorem exists_functional_vanishing (hp : 2 ≤ p) {a b : Fin p → ℝ} (hab : a ≠ b) :
    ∃ g : (Fin p → ℝ) →ᴬ[ℝ] ℝ, (g : (Fin p → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 ∧ g a = 0 ∧ g b = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, (b - a) j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hab (sub_eq_zero.1 (funext hc)).symm
  obtain ⟨i, hij⟩ : ∃ i : Fin p, i ≠ j := by
    by_cases h0 : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
  set v := b - a with hv
  let lam : (Fin p → ℝ) →ₗ[ℝ] ℝ := v j • LinearMap.proj i - v i • LinearMap.proj j
  have hlam : ∀ x, lam x = v j * x i - v i * x j := fun x => by simp [lam]
  let g : (Fin p → ℝ) →ᴬ[ℝ] ℝ := (LinearMap.toContinuousLinearMap lam).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin p → ℝ) (-(lam a))
  have hg : ∀ x, g x = lam x - lam a := fun x => by simp [g, sub_eq_add_neg]
  refine ⟨g, fun h0 => ?_, by rw [hg, sub_self], ?_⟩
  · have h1 := (g : (Fin p → ℝ) →ᵃ[ℝ] ℝ).linear_apply_vsub (a + Pi.single i 1) a
    rw [h0, LinearMap.zero_apply, vsub_eq_sub] at h1
    simp only [ContinuousAffineMap.coe_toAffineMap, hg, hlam, Pi.add_apply] at h1
    have hji : Pi.single (M := fun _ : Fin p => ℝ) i (1 : ℝ) j = 0 := Pi.single_eq_of_ne hij.symm _
    rw [hji, Pi.single_eq_same] at h1
    apply hj
    linarith
  · rw [hg, hlam, hlam]
    simp only [hv, Pi.sub_apply]
    ring

/-- At a point `y = z₀ + τ v` of a line through a point `z₀` where no wall vanishes, off the
skeleton of the walls, a PL map is two-piece along `v`. -/
theorem twoPieceAt_of_line {F : (Fin p → ℝ) → Fin d → ℝ} {ι : Type} {f : ι → (Fin p → ℝ) →ᵃ[ℝ] ℝ}
    (hfl : ∀ i, (f i).linear ≠ 0)
    (hwall : ∀ y ∈ interior (unitCube p), ∀ e : Fin p → ℝ, e ≠ 0 →
      (∀ i, f i y = 0 → (f i).linear e ≠ 0) →
      (∀ i j, f i y = 0 → f j y = 0 → ∃ c : ℝ, f j = c • f i) → TwoPieceAt F y e)
    {z₀ v y : Fin p → ℝ} {τ : ℝ} (hv : v ≠ 0) (hz₀ : ∀ i, f i z₀ ≠ 0) (hy : y = z₀ + τ • v)
    (hyI : y ∈ interior (unitCube p))
    (hskel : ∀ i j, f i y = 0 → f j y = 0 → ¬ LinearIndependent ℝ ![(f i).linear, (f j).linear]) :
    TwoPieceAt F y v := by
  refine hwall y hyI v hv (fun i hi h0 => ?_) (fun i j hi hj => ?_)
  · have := hz₀ i
    rw [hy, aff_add_real, map_smul, h0, smul_zero, add_zero] at hi
    exact this hi
  · obtain ⟨c, -, hc⟩ := Walls.exists_eq_smul_of_not_linearIndependent hi hj (hfl i) (hfl j)
      (hskel i j hi hj)
    exact ⟨c, AffineMap.ext fun x => by rw [hc x]; simp⟩

/-- The bend as an affine map on its far side. -/
def bendAff (a w ℓ : Fin p → ℝ) : (Fin p → ℝ) →ᵃ[ℝ] (Fin p → ℝ) :=
  (LinearMap.id + LinearMap.smulRight ((2 : ℝ) • (dotL ℓ : (Fin p → ℝ) →L[ℝ] ℝ).toLinearMap)
    w).toAffineMap + AffineMap.const ℝ (Fin p → ℝ) (-((2 * (ℓ ⬝ᵥ a) + 1) • w))

theorem bendAff_apply (a w ℓ x : Fin p → ℝ) :
    bendAff a w ℓ x = x + (2 * (ℓ ⬝ᵥ (x - a)) - 1) • w := by
  simp [bendAff, dotL_apply, dotProduct_sub]
  module

theorem bendAff_linear (a w ℓ v : Fin p → ℝ) :
    (bendAff a w ℓ).linear v = v + (2 * (ℓ ⬝ᵥ v)) • w := by
  simp [bendAff, dotL_apply]

/-- The bend agrees with `bendAff` on the far side. -/
theorem bend_eq_bendAff {a w ℓ x : Fin p → ℝ} (h : 1 ≤ 2 * (ℓ ⬝ᵥ (x - a))) :
    GBase.bend a w ℓ x = bendAff a w ℓ x := by
  rw [GBase.bend_of_ge h, bendAff_apply]

/-- The bend is two-piece at a point of its crease. -/
theorem twoPieceAt_bend {a w ℓ x e : Fin p → ℝ} (hx : 2 * (ℓ ⬝ᵥ (x - a)) = 1)
    (he : ℓ ⬝ᵥ e ≠ 0) : TwoPieceAt (GBase.bend a w ℓ) x e := by
  let φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ :=
    ((2 : ℝ) • (dotL ℓ : (Fin p → ℝ) →L[ℝ] ℝ).toLinearMap).toAffineMap +
    AffineMap.const ℝ (Fin p → ℝ) (-(2 * (ℓ ⬝ᵥ a)) - 1)
  have hφ : ∀ y, φ y = 2 * (ℓ ⬝ᵥ (y - a)) - 1 := fun y => by
    simp [φ, dotL_apply, dotProduct_sub]
    ring
  refine ⟨univ, univ_mem, bendAff a w ℓ, AffineMap.id ℝ _, φ, ?_, by rw [hφ, hx, sub_self],
    fun y _ hy => ?_, fun y _ hy => ?_⟩
  · simp only [φ, AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear,
      add_zero, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, dotL_apply, smul_eq_mul]
    exact mul_ne_zero two_ne_zero he
  · rw [hφ] at hy
    exact bend_eq_bendAff (by linarith)
  · rw [hφ] at hy
    rw [GBase.bend_of_le (by linarith)]
    rfl

/-- **The straightened generic path.** For `F` PL on the cube and affine near `a ≠ b`, and an
open set `U` inside the open cube containing the `ε`-balls around `[a, b]`, there are an apex `c`
within `ε` of the midpoint, with the two-segment path in `U`, and a functional `ℓ`
(`ℓ (2 (c - a)) = 1`, `ℓ (b - 2 c + a) = 0`) such that `F ∘ bend` is two-piece along
`d₁ = 2 (c - a)` at each `a + t d₁`, `t ∈ [0, 1]`. -/
theorem exists_straight_path (hp : 2 ≤ p) {F : (Fin p → ℝ) → Fin d → ℝ}
    (hF : TauCeti.IsPiecewiseAffineOn F (unitCube p)) {U : Set (Fin p → ℝ)}
    (hUI : U ⊆ interior (unitCube p)) {a b : Fin p → ℝ} (hab : a ≠ b) {ε : ℝ} (hε : 0 < ε)
    (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, F x = Aa x) (hAb : ∀ x ∈ ball b ρb, F x = Ab x) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      ∃ ℓ : Fin p → ℝ, ℓ ⬝ᵥ ((2 : ℝ) • (c - a)) = 1 ∧ ℓ ⬝ᵥ (b - (2 : ℝ) • c + a) = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, TwoPieceAt (fun w => F (GBase.bend a (b - (2 : ℝ) • c + a) ℓ w))
          (a + t • ((2 : ℝ) • (c - a))) ((2 : ℝ) • (c - a)) := by
  classical
  obtain ⟨ι, _, f, hfl, hwalls⟩ := exists_walls hF
  have hwall := fun y hy => (hwalls y hy).2
  obtain ⟨g', hg'l, hg'a, hg'b⟩ := exists_functional_vanishing hp hab
  let G : Option ι → (Fin p → ℝ) →ᴬ[ℝ] ℝ := fun o =>
    o.elim g' fun i => ⟨f i, (f i).continuous_of_finiteDimensional⟩
  obtain ⟨c, hc, h1, h2, h3⟩ := exists_generic_apex G a b (midpoint ℝ a b) hε
  have hfc : ∀ i, f i c ≠ 0 := fun i => h3 (some i) (hfl i)
  have hg'c : g' c ≠ 0 := h3 none hg'l
  have hγU : ∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U := fun s hs =>
    hUε s hs (mem_ball.2 ((dist_apexPath_le a c b hs).trans_lt (by
      rw [← dist_eq_norm]; exact mem_ball.1 hc)))
  -- the skeleton condition for the walls of `F`
  have hsk : ∀ y, y ∉ skel G → ∀ i j, f i y = 0 → f j y = 0 →
      ¬ LinearIndependent ℝ ![(f i).linear, (f j).linear] := fun y hy i j hi hj hind =>
    hy ⟨some i, some j, hi, hj, hind⟩
  -- `d₁` and the bend vector are independent
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Fin p → ℝ, d₁ = (2 : ℝ) • (c - a) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Fin p → ℝ, w' = b - (2 : ℝ) • c + a := ⟨_, rfl⟩
  set L := (g' : (Fin p → ℝ) →ᵃ[ℝ] ℝ).linear with hLdef
  have hgl : ∀ x y, L (x - y) = g' x - g' y := fun x y => by
    have := (g' : (Fin p → ℝ) →ᵃ[ℝ] ℝ).linear_apply_vsub x y
    simpa using this
  have e1 : L d₁ = 2 * g' c := by rw [hd₁, map_smul, hgl, hg'a, sub_zero, smul_eq_mul]
  have e2 : L w' = -2 * g' c := by
    rw [show w' = (b - a) - (2 : ℝ) • (c - a) by rw [hw']; module, map_sub, map_smul, hgl, hgl,
      hg'a, hg'b, smul_eq_mul]
    ring
  have hind : ∀ α β : ℝ, α • d₁ + β • w' = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have hlin : α * L d₁ + β * L w' = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, h, map_zero]
    rw [e1, e2] at hlin
    have hαβ : α = β := by
      have : (α - β) * (2 * g' c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd (by linarith : g' c = 0) hg'c
    subst hαβ
    have h' : α • (b - a) = 0 := by
      rw [show b - a = d₁ + w' by rw [hd₁, hw']; module, smul_add]
      exact h
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact ⟨h0, h0⟩
    · exact absurd (sub_eq_zero.1 h0).symm hab
  obtain ⟨ℓ, hℓd, hℓw⟩ := GBase.exists_dual hind
  refine ⟨c, hc, hγU, ℓ, hd₁ ▸ hℓd, hw' ▸ hℓw, fun t ht => ?_⟩
  rw [← hd₁, ← hw']
  have hca : c - a ≠ 0 := fun h0 => by
    have := hind 1 0 (by rw [hd₁, h0]; simp)
    exact one_ne_zero this.1
  have hbc : b - c ≠ 0 := fun h0 => by
    have := hind (1 / 2) 1 (by
      rw [hd₁, hw', show b = c from sub_eq_zero.1 h0]; module)
    exact one_ne_zero this.2
  have hd₁0 : d₁ ≠ 0 := by rw [hd₁]; exact smul_ne_zero two_ne_zero hca
  have hx : ℓ ⬝ᵥ (a + t • d₁ - a) = t := by
    rw [add_sub_cancel_left, dotProduct_smul, hℓd, smul_eq_mul, mul_one]
  rcases lt_trichotomy t (1 / 2) with hlt | heq | hgt
  · -- near side: the bend is the identity
    have hev : ∀ᶠ w in 𝓝 (a + t • d₁), GBase.bend a w' ℓ w = AffineMap.id ℝ _ w := by
      have hO : IsOpen {w : Fin p → ℝ | 2 * (ℓ ⬝ᵥ (w - a)) < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hO.mem_nhds (show 2 * (ℓ ⬝ᵥ (a + t • d₁ - a)) < 1 by rw [hx]; linarith)]
        with w hw
      exact GBase.bend_of_le hw.le
    refine TwoPieceAt.comp_affine_right hev ?_
    simp only [AffineMap.id_apply, AffineMap.id_linear, LinearMap.id_apply]
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, zero_smul, add_zero]
      exact TwoPieceAt.of_eventually_eq_affine hd₁0
        (Filter.eventually_of_mem (ball_mem_nhds a hρa) hAa)
    · have hseg : a + t • d₁ = AffineMap.lineMap a c (2 * t) := by
        rw [AffineMap.lineMap_apply_module', hd₁]; module
      have hyI : a + t • d₁ ∈ interior (unitCube p) := by
        refine hUI ?_
        have := hγU t ⟨ht.1, ht.2⟩
        rw [hseg]
        have h2' : t ≤ 2⁻¹ := by linarith
        simpa [apexPath, h2'] using this
      have hT : TwoPieceAt F (a + t • d₁) (c - a) :=
        twoPieceAt_of_line hfl hwall hca hfc (τ := 2 * t - 1)
          (by rw [hd₁]; module) hyI
          (hsk _ (by rw [hseg]; exact h1 (2 * t) ⟨by linarith, by linarith⟩))
      have := hT.smul (two_ne_zero (α := ℝ))
      rwa [← hd₁] at this
  · -- the crease: `F` is affine near the apex
    subst heq
    have hxc : a + (1 / 2 : ℝ) • d₁ = c := by rw [hd₁]; module
    have hcI : c ∈ interior (unitCube p) := by
      have := hγU (1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num [apexPath] at this
      exact hUI this
    obtain ⟨B, hB⟩ := (hwalls c hcI).1 hfc
    have hbc' : GBase.bend a w' ℓ (a + (1 / 2 : ℝ) • d₁) = c := by
      rw [GBase.bend_of_le (by rw [hx]; norm_num), hxc]
    refine TwoPieceAt.comp_affine_left (twoPieceAt_bend (by rw [hx]; norm_num)
      (by rw [hℓd]; exact one_ne_zero)) ((GBase.isPL_bend a w' ℓ).continuousOn.continuousAt
        univ_mem) (by rw [hbc']; exact hB)
  · -- far side: the bend is affine
    have hev : ∀ᶠ w in 𝓝 (a + t • d₁), GBase.bend a w' ℓ w = bendAff a w' ℓ w := by
      have hO : IsOpen {w : Fin p → ℝ | 1 < 2 * (ℓ ⬝ᵥ (w - a))} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hO.mem_nhds (show 1 < 2 * (ℓ ⬝ᵥ (a + t • d₁ - a)) by rw [hx]; linarith)]
        with w hw
      exact bend_eq_bendAff hw.le
    refine TwoPieceAt.comp_affine_right hev ?_
    have hpt : bendAff a w' ℓ (a + t • d₁) = AffineMap.lineMap c b (2 * t - 1) := by
      rw [← bend_eq_bendAff (by rw [hx]; linarith), hd₁, hw', GBase.bend_line (hd₁ ▸ hℓd) t]
      have h2' : ¬ t ≤ 2⁻¹ := not_le.2 (by linarith)
      simp [apexPath, h2']
    have hdir : (bendAff a w' ℓ).linear d₁ = (2 : ℝ) • (b - c) := by
      rw [bendAff_linear, hℓd, mul_one, hw', hd₁]; module
    rw [hpt, hdir]
    rcases eq_or_lt_of_le ht.2 with h1' | hlt1
    · rw [h1', show (2 : ℝ) * 1 - 1 = 1 by norm_num, AffineMap.lineMap_apply_one]
      exact TwoPieceAt.of_eventually_eq_affine (smul_ne_zero two_ne_zero hbc)
        (Filter.eventually_of_mem (ball_mem_nhds b hρb) hAb)
    · have hyI : AffineMap.lineMap c b (2 * t - 1) ∈ interior (unitCube p) := by
        refine hUI ?_
        have := hγU t ⟨ht.1, ht.2⟩
        have h2' : ¬ t ≤ 2⁻¹ := not_le.2 (by linarith)
        simpa [apexPath, h2'] using this
      have hT : TwoPieceAt F (AffineMap.lineMap c b (2 * t - 1)) (b - c) :=
        twoPieceAt_of_line hfl hwall hbc hfc (τ := 2 * t - 1)
          (by rw [AffineMap.lineMap_apply_module']; module) hyI
          (hsk _ (h2 (2 * t - 1) ⟨by linarith, by linarith⟩))
      exact hT.smul two_ne_zero

end WallBox

end TopComb
