module

public import TopComb.HW.FKTL6Emb
public import TopComb.HW.PWZPrep
public import TopComb.HW.FKTL6Cone

@[expose] public section

/-!
# Spanning balls from maps of cubes (input of Weber's Lemma 6, steps 3 and 4)

In the proof of Weber's disjoining move given here, the new
link ball `A'` (step 3) and
the new ball `P₁` of `J` (step 4) are images of proper PL embeddings of cubes obtained by the PWZ
step in a proper ball pair of codimension `≥ 3` (`exists_relEmb_of_isProperBallPair`). This file
turns such embeddings into proper ball pairs, and builds the proper map of step 4 from a homotopy
on the boundary sphere.

* `isPLBallE_image_cube`: the image of the cube under a map PL and injective on it is a PL ball
  whose boundary is the image of the cube sphere.
* `exists_properBall_of_relMap`: **the PWZ step giving a proper ball**: a proper map
  `g : [-1,1]^j → B ∖ D`, a PL embedding on `∂[-1,1]^j`, is homotopic rel `∂` in `B ∖ D` to a
  PL embedding `g'` whose image is a proper `j`-ball of `B` missing `D` with boundary
  `g(∂[-1,1]^j)`.
* `spanPath`, `continuousOn_spanPath`: the map equal to `κ(2s)` on `‖s‖ ≤ ½` and to the homotopy
  `K` at time `2 − 2‖s‖` on the shell `½ ≤ ‖s‖ ≤ 1`.
* `exists_properBall_of_homotopy`: **a sphere of `∂J ∖ D` homotopic to the boundary of a disk
  in `J ∖ D` bounds a proper ball missing `D`** (step 4 of the move): if `γ : ∂[-1,1]^p → ∂J ∖ D`
  is a PL embedding homotopic in `∂J ∖ D` to `κ|∂` for a map `κ : [-1,1]^p → J ∖ D`, then
  `γ(∂[-1,1]^p)` bounds a proper `p`-ball of `J` missing `D` (in the range of the PWZ step). The
  proper map is `χ (max ‖s‖ ½ • χ⁻¹ (spanPath κ K s))` in the cube chart `χ` of `(J, D)`: radial
  scaling keeps the complement of the straight disk.
* `exists_newBall_of_linkHomotopy`: **the new ball `P₁` of `J`** (step 4 with the data of Prop. 4):
  if `∂P₀` meets the ball `Bd ⊆ ∂J` in a proper ball `Q`, `H` is a PL embedding of `Q` into
  `Bd` such that `(∂P₀ ∖ Bd) ∪ H(Q)` bounds a proper ball `Dₐ` of `J` missing `Dᵇ`, and `K` is a
  homotopy rel `∂Q` in `Bd ∖ ∂Dᵇ` from `H` to a PL embedding of `Q` onto `Q'`, then
  `(∂P₀ ∖ Bd) ∪ Q'` bounds a proper ball of `J` missing `Dᵇ`.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Images of cubes -/

/-- **The image of the cube under an injective PL map is a PL ball**, with boundary the image of
the cube sphere. -/
theorem isPLBallE_image_cube [FiniteDimensional ℝ E] {j : ℕ} {g : (Fin j → ℝ) → E}
    (hg : TauCeti.IsPLOn g (MW.R2.Cube j)) (hgi : InjOn g (MW.R2.Cube j)) :
    IsPLBallE j (g '' MW.R2.Cube j) ∧
      plBoundary j (g '' MW.R2.Cube j) = g '' MW.R2.CubeBd j := by
  have hB := isPLBall_closedBall j
  let e : PLEquiv (MW.R2.Cube j) (g '' MW.R2.Cube j) :=
    PLEquiv.ofInjOn' hB.isCompactPolyhedron' hg hgi rfl
  refine ⟨hB.of_plEquiv e, ?_⟩
  rw [e.plBoundary_target hB, plBoundary_closedBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (PLEquiv.ofInjOn'_apply _ _ _ _ x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, sphere_subset_closedBall hx⟩, hx, by simp only [e, PLEquiv.ofInjOn'_apply]⟩

/-- **The PWZ step giving a proper ball.** Let `(B, D)` be a proper `(u + c, u)` ball pair,
`c ≥ 3`, and `g : [-1,1]^j → B ∖ D` continuous, proper (`g⁻¹ ∂B = ∂[-1,1]^j`) and a PL embedding
on `∂[-1,1]^j`, with `j + 3 ≤ u + c`, `u + 2j + 3 ≤ 2(u + c)`, `3j + 3 ≤ 2(u + c)`. Then `g` is
homotopic rel `∂` in `B ∖ D` to a PL embedding `g'`, equal to `g` on `∂[-1,1]^j`, whose image is
a proper `j`-ball of `B` missing `D` with boundary `g(∂[-1,1]^j)`. -/
theorem exists_properBall_of_relMap [FiniteDimensional ℝ E] {u c j : ℕ} {B D : Set E}
    (hBD : IsProperBallPair (u + c) u B D) (hc : 3 ≤ c) (hj : j + 3 ≤ u + c)
    (h2 : u + 2 * j + 3 ≤ 2 * (u + c)) (h3 : 3 * j + 3 ≤ 2 * (u + c)) {g : (Fin j → ℝ) → E}
    (hgc : ContinuousOn g (MW.R2.Cube j)) (hgm : MapsTo g (MW.R2.Cube j) (B \ D))
    (hgp : ∀ s ∈ MW.R2.Cube j, g s ∈ plBoundary (u + c) B ↔ s ∈ MW.R2.CubeBd j)
    (hgpl : TauCeti.IsPLOn g (MW.R2.CubeBd j)) (hgi : InjOn g (MW.R2.CubeBd j)) :
    ∃ g' : (Fin j → ℝ) → E, IsProperBallPair (u + c) j B (g' '' MW.R2.Cube j) ∧
      Disjoint (g' '' MW.R2.Cube j) D ∧
      plBoundary j (g' '' MW.R2.Cube j) = g '' MW.R2.CubeBd j ∧
      TauCeti.IsPLOn g' (MW.R2.Cube j) ∧ InjOn g' (MW.R2.Cube j) ∧
      EqOn g' g (MW.R2.CubeBd j) ∧ MW.R2.AgreeAlong (B \ D) g g' (fun _ => g) := by
  obtain ⟨g', hpl, hi, he, hp, hm, hh⟩ :=
    exists_relEmb_of_isProperBallPair hBD hc hj h2 h3 hgc hgm hgp hgpl hgi
  obtain ⟨hA, hAb⟩ := isPLBallE_image_cube hpl hi
  have hAB : g' '' MW.R2.Cube j ⊆ B := (hm.mono_right sdiff_subset).image_subset
  refine ⟨g', ⟨⟨hBD.1.1, hA, hAB⟩, ?_⟩, ?_, ?_, hpl, hi, he, hh⟩
  · rw [hAb]
    ext y
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      exact ⟨s, (hp s hs).1 hy, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, sphere_subset_closedBall hs, rfl⟩, (hp s (sphere_subset_closedBall hs)).2 hs⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    exact (hm hs).2
  · rw [hAb]
    exact image_congr he

/-! ### The proper map of a null-homotopy -/

/-- `κ(2s)` on `‖s‖ ≤ ½` and the homotopy `K` at time `2 − 2‖s‖` at `s / ‖s‖` on the shell. -/
def spanPath {p : ℕ} (κ : (Fin p → ℝ) → E) (K : ℝ → (Fin p → ℝ) → E) (s : Fin p → ℝ) : E :=
  if ‖s‖ ≤ 1 / 2 then κ ((2 : ℝ) • s) else K (2 - 2 * ‖s‖) (‖s‖⁻¹ • s)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem spanPath_of_le {p : ℕ} {κ : (Fin p → ℝ) → E} {K : ℝ → (Fin p → ℝ) → E}
    {s : Fin p → ℝ} (hs : ‖s‖ ≤ 1 / 2) : spanPath κ K s = κ ((2 : ℝ) • s) := by
  unfold spanPath
  split_ifs with h
  · rfl
  · exact absurd hs h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem spanPath_of_lt {p : ℕ} {κ : (Fin p → ℝ) → E} {K : ℝ → (Fin p → ℝ) → E}
    {s : Fin p → ℝ} (hs : 1 / 2 < ‖s‖) :
    spanPath κ K s = K (2 - 2 * ‖s‖) (‖s‖⁻¹ • s) := by
  unfold spanPath
  split_ifs with h
  · exact absurd h (not_le.2 hs)
  · rfl

theorem norm_two_smul_le {p : ℕ} {s : Fin p → ℝ} (hs : ‖s‖ ≤ 1 / 2) : ‖(2 : ℝ) • s‖ ≤ 1 := by
  rw [norm_smul, Real.norm_two]; linarith

theorem norm_inv_norm_smul {p : ℕ} {s : Fin p → ℝ} (hs : s ≠ 0) : ‖‖s‖⁻¹ • s‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]

omit [NormedSpace ℝ E] in
theorem continuousOn_spanPath {p : ℕ} {κ : (Fin p → ℝ) → E} {K : ℝ → (Fin p → ℝ) → E}
    (hκc : ContinuousOn κ (MW.R2.Cube p))
    (hKc : ContinuousOn (fun q : ℝ × (Fin p → ℝ) => K q.1 q.2) (Icc 0 1 ×ˢ MW.R2.CubeBd p))
    (hK1 : EqOn (K 1) κ (MW.R2.CubeBd p)) : ContinuousOn (spanPath κ K) (MW.R2.Cube p) := by
  have hsub : MW.R2.Cube p ⊆ closedBall 0 (1 / 2) ∪ shell p := fun s hs => by
    by_cases h : ‖s‖ ≤ 1 / 2
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr ⟨(not_le.1 h).le, mem_closedBall_zero_iff.1 hs⟩
  have hshc : IsClosed (shell p) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
      continuous_const)
  refine (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall hshc).mono hsub
  · refine (hκc.comp (continuous_const_smul (2 : ℝ)).continuousOn fun s hs =>
      mem_closedBall_zero_iff.2 (norm_two_smul_le (mem_closedBall_zero_iff.1 hs))).congr
      fun s hs => spanPath_of_le (mem_closedBall_zero_iff.1 hs)
  · have hne : ∀ s ∈ shell p, s ≠ 0 := fun s hs h0 => by
      have := hs.1; rw [h0, norm_zero] at this; linarith
    have hmaps : MapsTo (fun s : Fin p → ℝ => ((2 : ℝ) - 2 * ‖s‖, ‖s‖⁻¹ • s)) (shell p)
        (Icc 0 1 ×ˢ MW.R2.CubeBd p) := fun s hs =>
      ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_sphere_zero_iff_norm.2
        (norm_inv_norm_smul (hne s hs))⟩
    have hc : ContinuousOn (fun s : Fin p → ℝ => ((2 : ℝ) - 2 * ‖s‖, ‖s‖⁻¹ • s)) (shell p) :=
      ((continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn).prodMk
        ((continuous_norm.continuousOn.inv₀ fun s hs => norm_ne_zero_iff.2 (hne s hs)).smul
          continuousOn_id)
    refine (hKc.comp hc hmaps).congr fun s hs => ?_
    by_cases h : ‖s‖ ≤ 1 / 2
    · have hs2 : ‖s‖ = 1 / 2 := le_antisymm h hs.1
      rw [spanPath_of_le h]
      simp only [Function.comp_apply, hs2]
      have h2s : (1 / 2 : ℝ)⁻¹ • s = (2 : ℝ) • s := by norm_num
      have hbd : (2 : ℝ) • s ∈ MW.R2.CubeBd p := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_two, hs2]; norm_num
      rw [h2s, show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num]
      exact (hK1 hbd).symm
    · exact spanPath_of_lt (not_le.1 h)

/-- **A sphere of `∂J ∖ D` homotopic to the boundary of a disk in `J ∖ D` bounds a proper ball
missing `D`** (step 4 of the proof of the disjoining move). Let `(J, D)` be a proper
`(u + c, u)` ball pair, `c ≥ 3`, `p + 3 ≤ u + c`, `u + 2p + 3 ≤ 2(u + c)`, `3p + 3 ≤ 2(u + c)`;
let `γ` be a PL embedding of `∂[-1,1]^p`, `κ : [-1,1]^p → J ∖ D` continuous, and `K` a homotopy
in `∂J ∖ D` from `γ` to `κ` on `∂[-1,1]^p`. Then `γ(∂[-1,1]^p)` bounds a proper `p`-ball of `J`
missing `D`. -/
theorem exists_properBall_of_homotopy [FiniteDimensional ℝ E] {u c p : ℕ} {J D : Set E}
    (hJD : IsProperBallPair (u + c) u J D) (hc : 3 ≤ c) (hj : p + 3 ≤ u + c)
    (h2 : u + 2 * p + 3 ≤ 2 * (u + c)) (h3 : 3 * p + 3 ≤ 2 * (u + c))
    {γ κ : (Fin p → ℝ) → E} {K : ℝ → (Fin p → ℝ) → E}
    (hγpl : TauCeti.IsPLOn γ (MW.R2.CubeBd p)) (hγi : InjOn γ (MW.R2.CubeBd p))
    (hκc : ContinuousOn κ (MW.R2.Cube p)) (hκm : MapsTo κ (MW.R2.Cube p) (J \ D))
    (hKc : ContinuousOn (fun q : ℝ × (Fin p → ℝ) => K q.1 q.2) (Icc 0 1 ×ˢ MW.R2.CubeBd p))
    (hKm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) (MW.R2.CubeBd p) (plBoundary (u + c) J \ D))
    (hK0 : EqOn (K 0) γ (MW.R2.CubeBd p)) (hK1 : EqOn (K 1) κ (MW.R2.CubeBd p)) :
    ∃ P₁ : Set E, IsProperBallPair (u + c) p J P₁ ∧ Disjoint P₁ D ∧
      plBoundary p P₁ = γ '' MW.R2.CubeBd p := by
  have hstd := MW.unknotBallStmt_all' u (u + c) (by omega) E J D hJD
  obtain ⟨χ, χi, hχ, hχi, hχm, hχim, -, hχr, hχD, hχB⟩ := IsStdBallPair.exists_cubeChart hstd
  have hbdJ : plBoundary (u + c) J ⊆ J := plBoundary_subset _ _
  set Φ := spanPath κ K with hΦdef
  have hΦc : ContinuousOn Φ (MW.R2.Cube p) := continuousOn_spanPath hκc hKc hK1
  have hΦm : MapsTo Φ (MW.R2.Cube p) (J \ D) := fun s hs => by
    by_cases h : ‖s‖ ≤ 1 / 2
    · rw [hΦdef, spanPath_of_le h]
      exact hκm (mem_closedBall_zero_iff.2 (norm_two_smul_le h))
    · have hlt := not_le.1 h
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlt; linarith
      rw [hΦdef, spanPath_of_lt hlt]
      have hs1 := mem_closedBall_zero_iff.1 hs
      have hK := hKm (2 - 2 * ‖s‖) ⟨by linarith, by linarith⟩
        (mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hs0))
      exact ⟨hbdJ hK.1, hK.2⟩
  have hΦbd : ∀ s ∈ MW.R2.CubeBd p, Φ s = γ s := fun s hs => by
    have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    rw [hΦdef, spanPath_of_lt (by rw [hs1]; norm_num), hs1]
    simp only [inv_one, one_smul, mul_one, sub_self]
    exact hK0 hs
  have hγbd : ∀ s ∈ MW.R2.CubeBd p, γ s ∈ plBoundary (u + c) J := fun s hs => by
    rw [← hK0 hs]; exact (hKm 0 ⟨le_rfl, zero_le_one⟩ hs).1
  -- the proper map in the chart
  set m : (Fin p → ℝ) → ℝ := fun s => max ‖s‖ (1 / 2) with hm
  have hm0 : ∀ s, 0 < m s := fun s => lt_max_of_lt_right (by norm_num)
  set y : (Fin p → ℝ) → (Fin u → ℝ) × (Fin c → ℝ) := fun s => m s • χi (Φ s) with hy
  have hχiΦ : ∀ s ∈ MW.R2.Cube p, ‖χi (Φ s)‖ ≤ 1 := fun s hs =>
    mem_closedBall_zero_iff.1 (hχim (hΦm hs).1)
  have hyB : MapsTo y (MW.R2.Cube p) (closedBall 0 1) := fun s hs => by
    rw [mem_closedBall_zero_iff, hy, norm_smul, Real.norm_of_nonneg (hm0 s).le]
    calc m s * ‖χi (Φ s)‖ ≤ 1 * 1 :=
          mul_le_mul (max_le (mem_closedBall_zero_iff.1 hs) (by norm_num)) (hχiΦ s hs)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hyc : ContinuousOn y (MW.R2.Cube p) :=
    (by fun_prop : Continuous m).continuousOn.smul
      (hχi.continuousOn.comp hΦc fun s hs => (hΦm hs).1)
  set g : (Fin p → ℝ) → E := fun s => χ (y s) with hg
  have hgeq : ∀ s ∈ MW.R2.CubeBd p, g s = γ s := fun s hs => by
    have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
    have hms : m s = 1 := by rw [hm]; simp only [hs1]; norm_num
    simp only [hg, hy, hms, one_smul, hΦbd s hs]
    exact hχr (hbdJ (hγbd s hs))
  have hgm : MapsTo g (MW.R2.Cube p) (J \ D) := fun s hs => by
    refine ⟨hχm (hyB hs), fun hD => (hΦm hs).2 ?_⟩
    have h0 : (y s).2 = 0 := (hχD _ (hyB hs)).1 hD
    have h0' : (χi (Φ s)).2 = 0 := by
      rw [hy] at h0
      simp only [Prod.smul_snd] at h0
      exact (smul_eq_zero.1 h0).resolve_left (hm0 s).ne'
    rw [← hχr (hΦm hs).1]
    exact (hχD _ (hχim (hΦm hs).1)).2 h0'
  have hgp : ∀ s ∈ MW.R2.Cube p, g s ∈ plBoundary (u + c) J ↔ s ∈ MW.R2.CubeBd p := by
    intro s hs
    rw [hχB _ (hyB hs)]
    constructor
    · intro h1
      rw [hy, norm_smul, Real.norm_of_nonneg (hm0 s).le] at h1
      have hle := hχiΦ s hs
      have hmle : m s ≤ 1 := max_le (mem_closedBall_zero_iff.1 hs) (by norm_num)
      have hm1 : m s = 1 := by nlinarith [norm_nonneg (χi (Φ s)), hm0 s]
      rw [mem_sphere_zero_iff_norm]
      have hm1' : max ‖s‖ (1 / 2) = 1 := hm1
      rcases le_total ‖s‖ (1 / 2) with h | h
      · rw [max_eq_right h] at hm1'; norm_num at hm1'
      · rw [max_eq_left h] at hm1'; exact hm1'
    · intro hs'
      have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs'
      have hms : m s = 1 := by rw [hm]; simp only [hs1]; norm_num
      have hγJ := hbdJ (hγbd s hs')
      have hyγ : y s = χi (γ s) := by simp only [hy, hms, one_smul, hΦbd s hs']
      rw [hyγ]
      refine (hχB _ (hχim hγJ)).1 ?_
      rw [hχr hγJ]
      exact hγbd s hs'
  obtain ⟨g', hP, hPD, hPb, -⟩ := exists_properBall_of_relMap hJD hc hj h2 h3
    (hχ.continuousOn.comp hyc hyB) hgm hgp (hγpl.congr fun s hs => hgeq s hs)
    (hγi.congr fun s hs => (hgeq s hs).symm)
  exact ⟨_, hP, hPD, hPb.trans (image_congr hgeq)⟩

/-! ### The new ball of `J` from a homotopy of the link part (step 4) -/

/-- **The new ball `P₁` of `J`** (step 4 of the proof of the disjoining move). Let `J` be a
PL `(u + c)`-ball (`u + c = M + 1`), `(J, Dᵇ)` a proper `(u + c, u)` ball pair, `(J, P₀)` a proper
`(u + c, P + 1)` ball pair, `Bd ⊆ ∂J` a PL `M`-ball meeting `∂P₀` in a proper `(M, P)` ball `Q`,
with `∂P₀ ∩ ∂Dᵇ ⊆ Bd`. Let `H` be PL and injective on `Q` with `H(Q) ⊆ Bd`, such that
`(∂P₀ ∖ Bd) ∪ H(Q)` bounds a proper `(P + 1)`-ball `Dₐ` of `J` missing `Dᵇ` (Prop. 4), and let `K`
be a homotopy rel `∂Q` in `Bd ∖ ∂Dᵇ` from `H` to a PL embedding of `Q` onto `Q'`. Then in the
range of the PWZ step, `(∂P₀ ∖ Bd) ∪ Q'` bounds a proper `(P + 1)`-ball of `J` missing `Dᵇ`. -/
theorem exists_newBall_of_linkHomotopy [FiniteDimensional ℝ E] {u c M P : ℕ}
    (hM : M + 1 = u + c) (hc : 3 ≤ c) (hj : P + 1 + 3 ≤ u + c)
    (h2 : u + 2 * (P + 1) + 3 ≤ 2 * (u + c)) (h3 : 3 * (P + 1) + 3 ≤ 2 * (u + c))
    {J Db P₀ Bd Q Q' Da : Set E} {H : E → E} {K : ℝ → E → E}
    (hJDb : IsProperBallPair (u + c) u J Db) (hP₀ : IsProperBallPair (u + c) (P + 1) J P₀)
    (hBd : IsPLBallE M Bd) (hBdJ : Bd ⊆ plBoundary (u + c) J) (hQ : IsProperBallPair M P Bd Q)
    (hP₀Bd : plBoundary (P + 1) P₀ ∩ Bd = Q)
    (hSb : plBoundary (P + 1) P₀ ∩ plBoundary u Db ⊆ Bd)
    (hH : TauCeti.IsPLOn H Q) (hHi : InjOn H Q) (hDa : IsProperBallPair (u + c) (P + 1) J Da)
    (hDab : plBoundary (P + 1) Da = (plBoundary (P + 1) P₀ \ Bd) ∪ H '' Q)
    (hDaDb : Disjoint Da Db)
    (hKc : ContinuousOn (fun q : ℝ × E => K q.1 q.2) (Icc 0 1 ×ˢ Q))
    (hKm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) Q (Bd \ plBoundary u Db))
    (hK0 : EqOn (K 0) H Q) (hKfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ plBoundary P Q, K t y = y)
    (hK1 : TauCeti.IsPLOn (K 1) Q) (hK1i : InjOn (K 1) Q) (hK1Q : K 1 '' Q = Q') :
    ∃ P₁ : Set E, IsProperBallPair (u + c) (P + 1) J P₁ ∧ Disjoint P₁ Db ∧
      plBoundary (P + 1) P₁ = (plBoundary (P + 1) P₀ \ Bd) ∪ Q' := by
  classical
  set S := plBoundary (P + 1) P₀ with hSdef
  have hSJ : S ⊆ plBoundary (u + c) J := by rw [hSdef, ← hP₀.2]; exact inter_subset_right
  have hQS : Q ⊆ S := by rw [← hP₀Bd]; exact inter_subset_left
  have hQBd : Q ⊆ Bd := hQ.1.2.2
  have hSQ : ∀ y ∈ S, y ∉ Q → y ∉ Bd := fun y hy hyQ hyB => hyQ (hP₀Bd ▸ ⟨hy, hyB⟩)
  have hS : IsPLSphere P S := hP₀.1.2.1.isPLSphere_plBoundary
  have hSc : IsCompactPolyhedron S := by
    obtain ⟨e⟩ := hS; exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  have hQc : IsCompactPolyhedron Q := hQ.1.2.1.isCompactPolyhedron'
  have hJ' : IsPLBallE (M + 1) J := hM ▸ hJDb.1.1
  have hJS : IsPLSphere M (plBoundary (u + c) J) := hM ▸ hJ'.isPLSphere_plBoundary
  obtain ⟨-, -, hCBd⟩ := UKCollar.ballComplementStmt M E _ Bd hJS hBd hBdJ
  -- the frontier of `Q` in `S` lies in `∂Q`
  have hfr : ∀ y ∈ Q ∩ closure (S \ Q), y ∈ plBoundary P Q := by
    rintro y ⟨hyQ, hyc⟩
    have h1 : closure (S \ Q) ⊆ closure (plBoundary (u + c) J \ Bd) :=
      closure_mono fun x hx => ⟨hSJ hx.1, hSQ x hx.1 hx.2⟩
    have hy' : y ∈ plBoundary M Bd := by rw [← hCBd]; exact ⟨h1 hyc, hQBd hyQ⟩
    rw [← hQ.2]; exact ⟨hyQ, hy'⟩
  -- the moving sphere `ζ t = K t` on `Q`, the identity elsewhere
  set ζ : ℝ → E → E := fun t => Q.piecewise (K t) id with hζ
  have hζQ : ∀ t, ∀ y ∈ Q, ζ t y = K t y := fun t y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hζo : ∀ t, ∀ y, y ∉ Q → ζ t y = y := fun t y hy => Set.piecewise_eq_of_notMem _ _ _ hy
  have hζc : ContinuousOn (fun q : ℝ × E => ζ q.1 q.2) (Icc 0 1 ×ˢ S) := by
    have hsub : Icc (0 : ℝ) 1 ×ˢ S ⊆ (Icc 0 1 ×ˢ Q) ∪ (Icc 0 1 ×ˢ closure (S \ Q)) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      by_cases hyQ : y ∈ Q
      · exact Or.inl ⟨ht, hyQ⟩
      · exact Or.inr ⟨ht, subset_closure ⟨hy, hyQ⟩⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hQc.isCompact.isClosed)
      (isClosed_Icc.prod isClosed_closure)).mono hsub
    · exact hKc.congr fun q hq => hζQ q.1 q.2 hq.2
    · refine continuous_snd.continuousOn.congr fun q hq => ?_
      by_cases hyQ : q.2 ∈ Q
      · rw [hζQ _ _ hyQ]; exact hKfix q.1 hq.1 q.2 (hfr q.2 ⟨hyQ, hq.2⟩)
      · exact hζo _ _ hyQ
  have hζm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (ζ t) S (plBoundary (u + c) J \ Db) := by
    intro t ht y hy
    by_cases hyQ : y ∈ Q
    · rw [hζQ t y hyQ]
      obtain ⟨hB, hnb⟩ := hKm t ht hyQ
      refine ⟨hBdJ hB, fun hD => hnb ?_⟩
      rw [← hJDb.2]; exact ⟨hD, hBdJ hB⟩
    · rw [hζo t y hyQ]
      refine ⟨hSJ hy, fun hD => hSQ y hy hyQ (hSb ⟨hy, ?_⟩)⟩
      rw [← hJDb.2]; exact ⟨hD, hSJ hy⟩
  have hζpl : ∀ t, TauCeti.IsPLOn (K t) Q → (∀ y ∈ Q ∩ closure (S \ Q), K t y = y) →
      TauCeti.IsPLOn (ζ t) S := by
    intro t hKt hfix
    have := isPLOn_union_of_eq_id hQc hSc (hKt.congr fun y hy => hζQ t y hy)
      (fun y hy => hζo t y hy) (fun y hy => by rw [hζQ t y hy.1]; exact hfix y hy)
    rwa [union_eq_self_of_subset_left hQS] at this
  have hζi : ∀ t, InjOn (K t) Q → MapsTo (K t) Q Bd → InjOn (ζ t) S := by
    intro t hi hm y hy y' hy' h
    by_cases hyQ : y ∈ Q <;> by_cases hy'Q : y' ∈ Q
    · rw [hζQ t y hyQ, hζQ t y' hy'Q] at h; exact hi hyQ hy'Q h
    · rw [hζQ t y hyQ, hζo t y' hy'Q] at h
      exact absurd (by rw [← h]; exact hm hyQ) (hSQ y' hy' hy'Q)
    · rw [hζo t y hyQ, hζQ t y' hy'Q] at h
      exact absurd (by rw [h]; exact hm hy'Q) (hSQ y hy hyQ)
    · rwa [hζo t y hyQ, hζo t y' hy'Q] at h
  have hζimg : ∀ t, ζ t '' S = (S \ Bd) ∪ K t '' Q := by
    intro t
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyQ : y ∈ Q
      · exact Or.inr ⟨y, hyQ, (hζQ t y hyQ).symm⟩
      · rw [hζo t y hyQ]; exact Or.inl ⟨hy, hSQ y hy hyQ⟩
    · rintro (⟨hz, hzB⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨z, hz, hζo t z fun hzQ => hzB (hQBd hzQ)⟩
      · exact ⟨y, hQS hy, hζQ t y hy⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfix0 : ∀ y ∈ Q ∩ closure (S \ Q), K 0 y = y := fun y hy => hKfix 0 hI0 y (hfr y hy)
  have hfix1 : ∀ y ∈ Q ∩ closure (S \ Q), K 1 y = y := fun y hy => hKfix 1 hI1 y (hfr y hy)
  have hm0 : MapsTo (K 0) Q Bd := fun y hy => (hKm 0 hI0 hy).1
  have hm1 : MapsTo (K 1) Q Bd := fun y hy => (hKm 1 hI1 hy).1
  have hζ0pl := hζpl 0 (hH.congr hK0) hfix0
  have hζ1pl := hζpl 1 hK1 hfix1
  have hζ0i := hζi 0 (hHi.congr hK0.symm) hm0
  have hζ1i := hζi 1 hK1i hm1
  -- a parametrization of `∂P₀` by the cube sphere
  have hsph : IsPLSphere P (sphere (0 : Fin (P + 1) → ℝ) 1) := by
    have := (isPLBall_closedBall (P + 1)).isPLSphere_plBoundary
    rwa [plBoundary_closedBall] at this
  have hsphc : IsCompactPolyhedron (sphere (0 : Fin (P + 1) → ℝ) 1) := by
    obtain ⟨e⟩ := hsph; exact e.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  obtain ⟨e₁⟩ := hS
  obtain ⟨e₂⟩ := hsph
  obtain ⟨β, β', hβ, -, hβm, hβ'm, hβi, hβr, -, -⟩ := UKCollar.exists_maps' (e₂.symm.trans e₁)
  have hβimg : β '' sphere (0 : Fin (P + 1) → ℝ) 1 = S :=
    Subset.antisymm hβm.image_subset fun y hy => ⟨β' y, hβ'm hy, hβr y hy⟩
  have hβinj : InjOn β (sphere (0 : Fin (P + 1) → ℝ) 1) := fun s hs s' hs' h => by
    rw [← hβi s hs, ← hβi s' hs', h]
  set γ0 : (Fin (P + 1) → ℝ) → E := fun s => ζ 0 (β s) with hγ0
  set γ1 : (Fin (P + 1) → ℝ) → E := fun s => ζ 1 (β s) with hγ1
  have hγ0pl : TauCeti.IsPLOn γ0 (sphere 0 1) := hζ0pl.comp hβ hβm
  have hγ1pl : TauCeti.IsPLOn γ1 (sphere 0 1) := hζ1pl.comp hβ hβm
  have hγ0i : InjOn γ0 (sphere 0 1) := hζ0i.comp hβinj hβm
  have hγ1i : InjOn γ1 (sphere 0 1) := hζ1i.comp hβinj hβm
  have hγ0img : γ0 '' sphere (0 : Fin (P + 1) → ℝ) 1 = plBoundary (P + 1) Da := by
    rw [hDab, hγ0, ← image_image (ζ 0) β, hβimg, hζimg, image_congr hK0]
  have hγ1img : γ1 '' sphere (0 : Fin (P + 1) → ℝ) 1 = (S \ Bd) ∪ Q' := by
    rw [hγ1, ← image_image (ζ 1) β, hβimg, hζimg, hK1Q]
  -- the disk `Dₐ` parametrized with boundary `γ0`
  let h0 : PLEquiv (plBoundary (P + 1) (closedBall (0 : Fin (P + 1) → ℝ) 1))
      (plBoundary (P + 1) Da) :=
    (PLEquiv.ofInjOn' hsphc hγ0pl hγ0i hγ0img).cast (plBoundary_closedBall (P + 1)).symm rfl
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_extend_plBoundary (isPLBall_closedBall (P + 1)) hDa.1.2.1 h0
  obtain ⟨κ, -, hκ, -, hκm, -, -, -, hκe, -⟩ := UKCollar.exists_maps' Φ
  have hκbd : ∀ s ∈ sphere (0 : Fin (P + 1) → ℝ) 1, κ s = γ0 s := by
    intro s hs
    have hs' : s ∈ plBoundary (P + 1) (closedBall (0 : Fin (P + 1) → ℝ) 1) := by
      rw [plBoundary_closedBall]; exact hs
    rw [hκe s (plBoundary_subset _ _ hs'), hΦ s hs']
    simp only [h0, PLEquiv.cast_apply, PLEquiv.ofInjOn'_apply]
  have hκm' : MapsTo κ (MW.R2.Cube (P + 1)) (J \ Db) := fun s hs =>
    ⟨hDa.1.2.2 (hκm hs), fun hD => Set.disjoint_left.1 hDaDb (hκm hs) hD⟩
  -- the homotopy `ζ (1 - t) ∘ β` from `γ1` to `γ0 = κ` on the cube sphere
  have hK'c : ContinuousOn (fun q : ℝ × (Fin (P + 1) → ℝ) => ζ (1 - q.1) (β q.2))
      (Icc 0 1 ×ˢ MW.R2.CubeBd (P + 1)) := by
    have hin : ContinuousOn (fun q : ℝ × (Fin (P + 1) → ℝ) => ((1 : ℝ) - q.1, β q.2))
        (Icc 0 1 ×ˢ MW.R2.CubeBd (P + 1)) :=
      (continuousOn_const.sub continuousOn_fst).prodMk
        (hβ.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    refine hζc.comp hin ?_
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hβm hs⟩
  have hK'm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun s => ζ (1 - t) (β s)) (MW.R2.CubeBd (P + 1))
      (plBoundary (u + c) J \ Db) := fun t ht s hs =>
    hζm (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (hβm hs)
  obtain ⟨P₁, hP₁, hP₁D, hP₁b⟩ := exists_properBall_of_homotopy (p := P + 1) hJDb hc hj h2 h3
    (γ := γ1) (κ := κ) (K := fun t s => ζ (1 - t) (β s)) hγ1pl hγ1i hκ.continuousOn hκm' hK'c
    hK'm (fun s _ => by simp only [sub_zero, hγ1]) (fun s hs => by
      simp only [sub_self]; exact (hκbd s hs).symm)
  exact ⟨P₁, hP₁, hP₁D, hP₁b.trans hγ1img⟩

end TopComb.HW
