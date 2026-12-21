module

public import TopComb.HW.SBFillData
public import TopComb.HW.FKTLemma5Balls
public import TopComb.MW.R2.Basic
public import TopComb.MW.PLB.Support
public import TopComb.Unknot.CubeBridge
public import TopComb.Unknot.CollapsePoly

@[expose] public section

/-!
# The filling map with prescribed contact (single-ball proof of Step B)

For the single-ball proof of Step B of the PL Haefliger–Weber theorem. In the cube model after
Zeeman's straightening (`TopComb.HW.exists_wDiskChart`, `HW/SBFillChart.lean`), the straight disk is
`W = wDisk d q = [-1,1]^d ∩ (ℝ^q × 0)`. Given a PL map `b : ∂[-1,1]^p → ∂[-1,1]^d` whose contact
set `A₀ = b⁻¹(W)` collapses to a point, `TopComb.HW.exists_joinFill` builds a proper PL map
`F : [-1,1]^p → [-1,1]^d` with `F = b` on the boundary sphere and `F⁻¹(W) = A₀`
(`TopComb.HW.joinFillStmt`, the statement `JoinFillStmt`).

Construction. Triangulate the boundary sphere `S₀` with `A₀` a subcomplex and `b`
affine on simplices, and let `J` be the union of the simplices with no vertex in `A₀`
(`TopComb.HW.exists_joinData`).

1. **The contraction of `J`** (`TopComb.HW.exists_fillCore`). For a small `ε`, the sublevel set
   `N = {ψ ≤ ε}` of the normal size `ψ = ‖(b x)_{≥ q}‖` is a ball (`eventually_sublevel_ball`,
   by collapsibility of `A₀`), its closed complement `B'` in the sphere is a ball containing `J`
   (`ballComplementStmt`), and `b(B')` misses `W`. In a chart `B' ≅ [0,1]^{p-1}` the straight
   cone on `J` to the centre is PL, and composing with `b` gives a PL map `G` on the cone `o * J`
   with `G = b` on `J` and `G` off `W`.
2. **The join** (`TopComb.HW.exists_joinFill`). A point `u = r x` of the cube (`r = ‖u‖`) is the
   join point `(1 - λ') x_a + λ' y` of `x_a ∈ A₀` and `y ∈ o * J`, with
   `λ' = 1 - r + r λ(x)`. Put `F₀(u) = r · gam(x) + λ' · G(y)`, the affine join of `b` on `A₀`
   and `G`: all of it is PL through radial extensions and TauCeti's `coneMap`. The normal part
   of `r · gam(x)` vanishes, so the normal part of `F₀(u)` is `λ'` times that of `G(y)`, which is
   nonzero off `S₀`.
3. **Interior values.** `F` truncates every coordinate of `F₀(u)` to `[-(1 + r)/2, (1 + r)/2]`;
   this keeps the sign of each coordinate, so `F⁻¹(W) = F₀⁻¹(W)`, and sends the interior of the
   cube to the interior.

The hypothesis `InjOn b` of `JoinFillStmt` is not used.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

/-- The straight disk `W = [-1,1]^d ∩ (ℝ^q × 0)` of the cube model. -/
def wDisk (d q : ℕ) : Set (Fin d → ℝ) :=
  Cube d ∩ coordSub d q

/-- **Lemma 4, first half, of the single-ball proof**: a PL map of the boundary
sphere into the boundary of `[-1,1]^d`, whose contact set with the straight disk collapses to a
point, extends to a proper PL map of the cube meeting the disk exactly in the contact set. -/
def JoinFillStmt : Prop :=
  ∀ (p q d : ℕ) (b : (Fin p → ℝ) → Fin d → ℝ), 1 ≤ p → q < d →
    TauCeti.IsPiecewiseAffineOn b (CubeBd p) → InjOn b (CubeBd p) →
    MapsTo b (CubeBd p) (CubeBd d) →
    (∃ a ∈ {u ∈ CubeBd p | b u ∈ wDisk d q}, Collapses {u ∈ CubeBd p | b u ∈ wDisk d q} {a}) →
    ∃ F : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F (Cube p) ∧
      EqOn F b (CubeBd p) ∧ MW.R2.IsProperMap F ∧
      ∀ u ∈ Cube p, F u ∈ wDisk d q ↔ (u ∈ CubeBd p ∧ b u ∈ wDisk d q)

/-- The cone `o * J ⊆ [-1,1]^p` from the centre over `J ⊆ ∂[-1,1]^p`. -/
def coneY {p : ℕ} (J : Set (Fin p → ℝ)) : Set (Fin p → ℝ) :=
  insert 0 ((fun z : (Fin p → ℝ) × ℝ => z.2 • z.1) '' (J ×ˢ Icc 0 1))

section Basic

variable {p q d : ℕ}

theorem norm_inv_smul_eq_one {u : Fin p → ℝ} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem isCompact_coneY {J : Set (Fin p → ℝ)} (hJ : IsCompact J) : IsCompact (coneY J) :=
  ((hJ.prod isCompact_Icc).image (by fun_prop)).insert 0

/-- A point of the cone `o * J` off the apex is `t • x` with `x = ‖u‖⁻¹ • u ∈ J`. -/
theorem inv_smul_mem_of_mem_coneY {J : Set (Fin p → ℝ)} (hJ : J ⊆ sphere 0 1) {u : Fin p → ℝ}
    (hu : u ∈ coneY J) (hu0 : u ≠ 0) : ‖u‖⁻¹ • u ∈ J := by
  rcases hu with rfl | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  · exact absurd rfl hu0
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hJ hx)
  have ht0 : t ≠ 0 := fun h => hu0 (by simp [h])
  have hnorm : ‖t • x‖ = t := by rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg ht.1]
  simp only
  rw [hnorm, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  exact hx

theorem smul_mem_coneY {J : Set (Fin p → ℝ)} {x : Fin p → ℝ} (hx : x ∈ J) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • x ∈ coneY J :=
  Or.inr ⟨(x, t), ⟨hx, ht0, ht1⟩, rfl⟩

theorem norm_le_one_of_mem_coneY {J : Set (Fin p → ℝ)} (hJ : J ⊆ sphere 0 1) {u : Fin p → ℝ}
    (hu : u ∈ coneY J) : ‖u‖ ≤ 1 := by
  rcases hu with rfl | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  · simp
  · simp only
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (hJ hx), mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2

/-- Membership in the straight disk, for points of the cube: the normal coordinates vanish. -/
theorem mem_wDisk_iff {y : Fin d → ℝ} (hy : y ∈ Cube d) :
    y ∈ wDisk d q ↔ ∀ i : Fin d, q ≤ (i : ℕ) → y i = 0 :=
  ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- A point of the cube off the straight disk has a nonzero normal coordinate. -/
theorem exists_ne_zero_of_not_mem_wDisk {y : Fin d → ℝ} (hy : y ∈ Cube d)
    (hW : y ∉ wDisk d q) : ∃ i : Fin d, q ≤ (i : ℕ) ∧ y i ≠ 0 := by
  rw [mem_wDisk_iff hy] at hW
  push Not at hW
  exact hW

/-- In dimension one, the boundary sphere `{±1}` minus a nonempty set has at most one point. -/
theorem subsingleton_sphere_diff {A : Set (Fin 1 → ℝ)} {a : Fin 1 → ℝ} (ha : a ∈ A)
    (haS : a ∈ sphere (0 : Fin 1 → ℝ) 1) : (sphere (0 : Fin 1 → ℝ) 1 \ A).Subsingleton := by
  have hval : ∀ z ∈ sphere (0 : Fin 1 → ℝ) 1, z 0 = 1 ∨ z 0 = -1 := by
    intro z hz
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h2 : ‖z‖ = |z 0| := by
      rw [Pi.norm_def]
      simp [Finset.univ_unique]
    rw [h2] at h1
    exact (abs_eq zero_le_one).1 h1
  have hext : ∀ z w : Fin 1 → ℝ, z 0 = w 0 → z = w := fun z w h => funext fun i => by
    rw [Subsingleton.elim i 0]; exact h
  intro x hx y hy
  have hxa : x 0 ≠ a 0 := fun h => hx.2 (hext x a h ▸ ha)
  have hya : y 0 ≠ a 0 := fun h => hy.2 (hext y a h ▸ ha)
  refine hext x y ?_
  rcases hval x hx.1 with h1 | h1 <;> rcases hval y hy.1 with h2 | h2 <;>
    rcases hval a haS with h3 | h3 <;> simp_all

end Basic

/-! ### The contraction of `J` in the complement of the contact set -/

section Core

variable {p q d : ℕ}

/-- **The map `G` on the cone `o * J`** (`J` is contracted inside the complementary
ball). Let `A₀ = b⁻¹(W)` collapse to a point and `J ⊆ ∂[-1,1]^p` be compact and disjoint from
`A₀`. There is a PL map `G` on the cone `o * J` with values in the cube off `W`, with `G = b` on
`J`. -/
theorem exists_fillCore (hp : 1 ≤ p) (hqd : q < d) {b : (Fin p → ℝ) → Fin d → ℝ}
    (hb : TauCeti.IsPiecewiseAffineOn b (CubeBd p)) (hbm : MapsTo b (CubeBd p) (CubeBd d))
    (hcol : ∃ a ∈ {u ∈ CubeBd p | b u ∈ wDisk d q},
      Collapses {u ∈ CubeBd p | b u ∈ wDisk d q} {a})
    {J : Set (Fin p → ℝ)} (hJc : IsCompact J) (hJS : J ⊆ CubeBd p)
    (hJA : Disjoint J {u ∈ CubeBd p | b u ∈ wDisk d q}) :
    ∃ G : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn G (coneY J) ∧
      (∀ y ∈ coneY J, G y ∈ Cube d ∧ ∃ i : Fin d, q ≤ (i : ℕ) ∧ G y i ≠ 0) ∧
      ∀ x ∈ J, G x = b x := by
  set S₀ : Set (Fin p → ℝ) := sphere 0 1 with hS₀
  set A₀ := {u ∈ CubeBd p | b u ∈ wDisk d q} with hA₀
  have hoff : ∀ z ∈ S₀, z ∉ A₀ → b z ∈ Cube d ∧ ∃ i : Fin d, q ≤ (i : ℕ) ∧ b z i ≠ 0 := by
    intro z hz hzA
    have hbz : b z ∈ Cube d := sphere_subset_closedBall (hbm hz)
    exact ⟨hbz, exists_ne_zero_of_not_mem_wDisk hbz fun h => hzA ⟨hz, h⟩⟩
  by_cases hJ1 : J.Subsingleton
  · -- at most one point: a constant map
    rcases J.eq_empty_or_nonempty with hJe | ⟨x₀, hx₀⟩
    · let e : Fin d → ℝ := Pi.single ⟨q, hqd⟩ 1
      refine ⟨fun _ => e, TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ e) _, fun y _ => ⟨?_, ⟨q, hqd⟩, le_rfl, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, show ‖e‖ = 1 by simp [e, Pi.norm_single]]
      · simp [e]
      · intro x hx
        rw [hJe] at hx
        exact absurd hx (notMem_empty x)
    · have hx₀A : x₀ ∉ A₀ := fun h => Set.disjoint_left.1 hJA hx₀ h
      obtain ⟨hc, i, hi, hne⟩ := hoff x₀ (hJS hx₀) hx₀A
      refine ⟨fun _ => b x₀, TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ (b x₀)) _, fun _ _ => ⟨hc, i, hi, hne⟩,
        fun x hx => by rw [hJ1 hx hx₀]⟩
  -- at least two points: then `p ≥ 2`, and `J` lies in a ball off `A₀`
  obtain ⟨a, haA, hcol'⟩ := hcol
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      exact hJ1 ((subsingleton_sphere_diff haA haA.1).anti fun x hx =>
        ⟨hJS hx, fun h => Set.disjoint_left.1 hJA hx h⟩)
    · exact h
  have hJne : J.Nonempty := by
    by_contra h
    exact hJ1 (Set.not_nonempty_iff_eq_empty.1 h ▸ subsingleton_empty)
  have hsph : IsPLSphere n S₀ := isPLSphere_sphere n
  have hA₀S : A₀ ⊆ S₀ := sep_subset _ _
  -- the normal size `ψ`
  let P : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun i =>
    if q ≤ (i : ℕ) then ContinuousLinearMap.proj i else 0
  have hP : ∀ y i, P y i = if q ≤ (i : ℕ) then y i else 0 := fun y i => by
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  set ψ : (Fin (n + 1) → ℝ) → ℝ := fun x => ‖P (b x)‖ with hψ
  have hψpl : TauCeti.IsPLOn ψ S₀ :=
    (isPLOn_norm univ).comp ((isPLOn_clm P univ).comp hb.isPLOn fun _ _ => mem_univ _)
      fun _ _ => mem_univ _
  have hψ0 : ∀ x ∈ S₀, ψ x = 0 ↔ x ∈ A₀ := by
    intro x hx
    have hbx : b x ∈ Cube d := sphere_subset_closedBall (hbm hx)
    rw [hψ, norm_eq_zero]
    constructor
    · intro h
      refine ⟨hx, (mem_wDisk_iff hbx).2 fun i hi => ?_⟩
      have := congrFun h i
      simpa [hP, hi] using this
    · intro h
      funext i
      rw [hP]
      split_ifs with hi
      · exact (mem_wDisk_iff hbx).1 h.2 i hi
      · rfl
  have hnbhd : IsNbhdFn S₀ A₀ ψ := ⟨hψpl, fun _ _ => norm_nonneg _, hψ0⟩
  -- `ψ` is bounded below on `J`
  obtain ⟨x₁, hx₁J, hmin⟩ := hJc.exists_isMinOn hJne (hψpl.continuousOn.mono hJS)
  have hδ : 0 < ψ x₁ := by
    rcases (norm_nonneg _ : 0 ≤ ψ x₁).lt_or_eq with h | h
    · exact h
    · exact absurd ((hψ0 x₁ (hJS hx₁J)).1 h.symm) (Set.disjoint_left.1 hJA hx₁J)
  -- the sublevel ball and its complement
  have hev := eventually_sublevel_ball hsph.isPLManifold hnbhd ⟨a, haA, hcol'⟩ hA₀S
    (fun x hx => IsPLSphere.isPLInteriorPoint hn hsph (hA₀S hx)) isOpen_univ (subset_univ A₀)
  obtain ⟨ε, ⟨hball, -⟩, hε0, hεδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  set N := {x ∈ S₀ | ψ x ≤ ε} with hN
  set B' := closure (S₀ \ N) with hB'
  have hB'ball : IsPLBallE n B' :=
    (UKCollar.ballComplementStmt n (Fin (n + 1) → ℝ) S₀ N hsph hball (sep_subset _ _)).1
  have hB'S : B' ⊆ S₀ := closure_minimal sdiff_subset isClosed_sphere
  have hB'ψ : ∀ z ∈ B', ε ≤ ψ z := by
    have hcl : IsClosed (S₀ ∩ ψ ⁻¹' Ici ε) :=
      hψpl.continuousOn.preimage_isClosed_of_isClosed isClosed_sphere isClosed_Ici
    have : B' ⊆ S₀ ∩ ψ ⁻¹' Ici ε := closure_minimal (fun x hx =>
      ⟨hx.1, le_of_lt (not_le.1 fun h => hx.2 ⟨hx.1, h⟩)⟩) hcl
    exact fun z hz => (this hz).2
  have hJB' : J ⊆ B' := fun x hx => subset_closure
    ⟨hJS hx, fun h => absurd (h.2.trans_lt hεδ) (not_lt.2 (hmin hx))⟩
  have hB'off : ∀ z ∈ B', b z ∈ Cube d ∧ ∃ i : Fin d, q ≤ (i : ℕ) ∧ b z i ≠ 0 := by
    intro z hz
    refine hoff z (hB'S hz) fun hzA => ?_
    have h1 := hB'ψ z hz
    rw [(hψ0 z (hB'S hz)).2 hzA] at h1
    exact absurd h1 (not_le.2 hε0)
  -- a chart of `B'`
  obtain ⟨e⟩ := hB'ball
  obtain ⟨f₁, f₂, hf₁, hf₂, hf₁e, hf₂e⟩ := e.exists_maps
  have hf₁m : ∀ w ∈ unitCube n, f₁ w ∈ B' := fun w hw => by
    rw [hf₁e ⟨w, hw⟩]; exact (e.toHomeomorph ⟨w, hw⟩).2
  have hf₂m : ∀ z ∈ B', f₂ z ∈ unitCube n := fun z hz => by
    rw [hf₂e ⟨z, hz⟩]; exact (e.toHomeomorph.symm ⟨z, hz⟩).2
  have hf₁₂ : ∀ z ∈ B', f₁ (f₂ z) = z := fun z hz => by
    rw [hf₂e ⟨z, hz⟩, hf₁e ⟨_, (e.toHomeomorph.symm ⟨z, hz⟩).2⟩]
    simp
  -- the straight cone to the centre of the chart
  let c : Fin n → ℝ := fun _ => 1 / 2
  have hc : c ∈ unitCube n := ⟨fun _ => by norm_num [c], fun _ => by norm_num [c]⟩
  let g : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun x => f₂ x - c
  have hg : TauCeti.IsPiecewiseAffineOn g J := by
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact ?_ hJc
    exact isPLOn_add' (hf₂.mono hJB') (TauCeti.isPLOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ _ (-c)) J) |>.congr fun x _ => by simp [g, sub_eq_add_neg]
  let Φ : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun y => radExt g y + c
  have hΦ : TauCeti.IsPLOn Φ (coneY J) :=
    isPLOn_add' (isPLOn_radExt hg fun u hu hu0 => inv_smul_mem_of_mem_coneY hJS hu hu0)
      (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ c) _)
  have hΦm : ∀ y ∈ coneY J, Φ y ∈ unitCube n := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa [Φ, radExt_zero] using hc
    have hxJ := inv_smul_mem_of_mem_coneY hJS hy hy0
    have h1 : Φ y = ‖y‖ • f₂ (‖y‖⁻¹ • y) + (1 - ‖y‖) • c := by
      simp only [Φ, radExt, g]
      module
    rw [h1]
    exact convex_unitCube n (hf₂m _ (hJB' hxJ)) hc (norm_nonneg _)
      (sub_nonneg.2 (norm_le_one_of_mem_coneY hJS hy)) (by ring)
  have hΦJ : ∀ x ∈ J, Φ x = f₂ x := by
    intro x hx
    simp only [Φ, radExt_of_norm_eq_one g (mem_sphere_zero_iff_norm.1 (hJS hx)), g]
    abel
  -- the map `G = b ∘ f₁ ∘ Φ`
  refine ⟨fun y => b (f₁ (Φ y)), ?_, fun y hy => hB'off _ (hf₁m _ (hΦm y hy)), fun x hx => ?_⟩
  · refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact ?_ (isCompact_coneY hJc)
    exact hb.isPLOn.comp (hf₁.comp hΦ hΦm) fun y hy => hB'S (hf₁m _ (hΦm y hy))
  · simp only [hΦJ x hx, hf₁₂ x (hJB' hx)]

end Core

/-! ### The filling map -/

section Fill

variable {p q d : ℕ}

/-- **The filling map with prescribed contact**. Let `b : ∂[-1,1]^p → ∂[-1,1]^d`
be PL, with contact set `A₀ = b⁻¹(W)` collapsing to a point. Then there is a proper PL map
`F : [-1,1]^p → [-1,1]^d` with `F = b` on `∂[-1,1]^p` and `F⁻¹(W) = A₀`. -/
theorem exists_joinFill (hp : 1 ≤ p) (hqd : q < d) {b : (Fin p → ℝ) → Fin d → ℝ}
    (hb : TauCeti.IsPiecewiseAffineOn b (CubeBd p)) (hbm : MapsTo b (CubeBd p) (CubeBd d))
    (hcol : ∃ a ∈ {u ∈ CubeBd p | b u ∈ wDisk d q},
      Collapses {u ∈ CubeBd p | b u ∈ wDisk d q} {a}) :
    ∃ F : (Fin p → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F (Cube p) ∧
      EqOn F b (CubeBd p) ∧ MW.R2.IsProperMap F ∧
      ∀ u ∈ Cube p, F u ∈ wDisk d q ↔ (u ∈ CubeBd p ∧ b u ∈ wDisk d q) := by
  set S₀ : Set (Fin p → ℝ) := sphere 0 1 with hS₀
  set A₀ := {u ∈ CubeBd p | b u ∈ wDisk d q} with hA₀
  have hA₀poly : IsCompactPolyhedron A₀ :=
    isCompactPolyhedron_of_collapses_point hcol.choose_spec.2
  obtain ⟨lam, bet, gam, del, J, hlam, hbet, hgam, hJc, hJS, hJA, hpt⟩ :=
    exists_joinData (MW.L4.isCompactPolyhedron_sphere p) hA₀poly (sep_subset _ _) hb.isPLOn
  obtain ⟨G, hG, hGY, hGJ⟩ := exists_fillCore hp hqd hb hbm hcol hJc hJS hJA
  have hbA : ∀ i : Fin d, q ≤ (i : ℕ) → ∀ y ∈ A₀, b y i = 0 := fun i hi y hy => hy.2.2 i hi
  -- the pieces
  let lam' : (Fin p → ℝ) → ℝ := fun u => 1 - ‖u‖ + radExt lam u
  let F₀ : (Fin p → ℝ) → Fin d → ℝ := fun u =>
    radExt gam u + lam' u • G ((lam' u)⁻¹ • radExt bet u)
  let F : (Fin p → ℝ) → Fin d → ℝ := fun u i => clampAt ((1 + ‖u‖) / 2) (F₀ u i)
  have hsph : ∀ u ∈ Cube p, u ≠ 0 → ‖u‖⁻¹ • u ∈ S₀ := fun u _ hu0 =>
    mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hu0)
  -- the join coordinates lie in the cone on `o * J`
  have hkey : ∀ u ∈ Cube p, (radExt bet u, lam' u) ∈ (coneY J).cone ℝ := by
    intro u hu
    refine Set.mem_cone.2 ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · refine Or.inr ⟨by simp [lam', radExt_zero], ?_⟩
      simp only [radExt_zero, smul_zero]
      exact mem_insert 0 _
    set r := ‖u‖ with hr
    set x := r⁻¹ • u with hx
    have hr0 : 0 < r := norm_pos_iff.2 hu0
    have hr1 : r ≤ 1 := mem_closedBall_zero_iff.1 hu
    obtain ⟨hl0, hl1, -, -, hlz, hlp⟩ := hpt x (hsph u hu hu0)
    have hbeta : radExt bet u = r • bet x := rfl
    have hlam'' : lam' u = 1 - r + r * lam x := by simp [lam', radExt, hr, hx, smul_eq_mul]
    rcases hl0.lt_or_eq with hlpos | hlzero
    · obtain ⟨hxj, -⟩ := hlp hlpos
      have hpos : 0 < lam' u := by rw [hlam'']; nlinarith
      refine Or.inr ⟨hpos, ?_⟩
      show (lam' u)⁻¹ • radExt bet u ∈ coneY J
      have heq : (lam' u)⁻¹ • radExt bet u =
          ((lam' u)⁻¹ * (r * lam x)) • ((lam x)⁻¹ • bet x) := by
        rw [hbeta, smul_smul, smul_smul]
        congr 1
        field_simp
      rw [heq]
      refine smul_mem_coneY hxj (by positivity) ?_
      rw [inv_mul_le_iff₀ hpos, mul_one, hlam'']
      linarith
    · obtain ⟨hb0, -⟩ := hlz hlzero.symm
      rw [hbeta, hb0, smul_zero]
      rcases (show 0 ≤ lam' u by rw [hlam'', ← hlzero]; linarith).lt_or_eq with hpos | hz
      · exact Or.inr ⟨hpos, by rw [smul_zero]; exact mem_insert 0 _⟩
      · exact Or.inl (by rw [← hz]; rfl)
  have hlam'pos : ∀ u ∈ Cube p, ‖u‖ < 1 → 0 < lam' u := by
    intro u hu hu1
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [lam', radExt_zero]
    have hl0 := (hpt _ (hsph u hu hu0)).1
    have : 0 ≤ radExt lam u := mul_nonneg (norm_nonneg _) hl0
    simp only [lam']
    linarith
  -- `F₀` is PL
  have hF₀ : TauCeti.IsPLOn F₀ (Cube p) := by
    have hγ := isPLOn_radExt hgam hsph
    have hβ := isPLOn_radExt hbet hsph
    have hlm : TauCeti.IsPLOn lam' (Cube p) :=
      isPLOn_add (isPLOn_add (UKCollar.isPLOn_const' 1 _) (isPLOn_neg (isPLOn_norm _)))
        (isPLOn_radExt hlam hsph) |>.congr fun u _ => by simp [lam', sub_eq_add_neg]
    have hcone := hG.coneMap.isPLOn.comp (hβ.prodMk hlm) hkey
    have hcone1 := (isPLOn_clm (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ) univ).comp hcone
      (fun _ _ => mem_univ _)
    refine (isPLOn_add' hγ hcone1).congr fun u _ => ?_
    simp only [F₀, Function.comp_apply, ContinuousLinearMap.coe_fst', TauCeti.coneMap_fst]
  have hF : TauCeti.IsPLOn F (Cube p) := by
    refine UKCollar.isPLOn_pi fun i => isPLOn_clampAt ?_ ?_
    · exact isPLOn_const_mul (isPLOn_add (UKCollar.isPLOn_const' 1 _) (isPLOn_norm _)) (1 / 2)
        |>.congr fun u _ => by ring
    · exact (isPLOn_clm (ContinuousLinearMap.proj i) univ).comp hF₀ fun _ _ => mem_univ _
  -- `F = b` on the boundary sphere
  have hF₀b : ∀ u ∈ S₀, F₀ u = b u := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    obtain ⟨hl0, -, hsum, -, hlz, hlp⟩ := hpt u hu
    have hl' : lam' u = lam u := by simp [lam', radExt_of_norm_eq_one _ hu1, hu1]
    simp only [F₀, hl', radExt_of_norm_eq_one _ hu1]
    rcases hl0.lt_or_eq with hpos | hzero
    · obtain ⟨hxj, hbx⟩ := hlp hpos
      rw [hGJ _ hxj, hbx, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hsum]
    · obtain ⟨-, hd0⟩ := hlz hzero.symm
      rw [← hzero, zero_smul, add_zero, ← hsum, hd0, add_zero]
  have hFb : EqOn F b S₀ := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    funext i
    simp only [F, hF₀b u hu, hu1]
    refine clampAt_of_abs_le ?_
    have := (norm_le_pi_norm (b u) i).trans_eq (mem_sphere_zero_iff_norm.1 (hbm hu))
    rw [Real.norm_eq_abs] at this
    norm_num
    exact this
  -- the bound by `(1 + ‖u‖) / 2`
  have hFle : ∀ u, ‖F u‖ ≤ (1 + ‖u‖) / 2 := by
    intro u
    have hm : 0 ≤ (1 + ‖u‖) / 2 := by positivity
    refine (pi_norm_le_iff_of_nonneg hm).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact abs_clampAt_le hm _
  have hFcube : MapsTo F (Cube p) (Cube d) := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu ⊢
    linarith [hFle u]
  -- off the boundary sphere, a normal coordinate of `F` is nonzero
  have hFint : ∀ u ∈ Cube p, ‖u‖ < 1 → ∃ i : Fin d, q ≤ (i : ℕ) ∧ F u i ≠ 0 := by
    intro u hu hu1
    have hpos := hlam'pos u hu hu1
    have hy : (lam' u)⁻¹ • radExt bet u ∈ coneY J := by
      rcases Set.mem_cone.1 (hkey u hu) with h | h
      · exact absurd (congrArg Prod.snd h) hpos.ne'
      · exact h.2
    obtain ⟨-, i, hi, hne⟩ := hGY _ hy
    refine ⟨i, hi, clampAt_ne_zero (by positivity) ?_⟩
    have hγ0 : radExt gam u i = 0 := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [radExt_zero]
      · simp only [radExt, Pi.smul_apply, smul_eq_mul]
        rw [(hpt _ (hsph u hu hu0)).2.2.2.1 i (hbA i hi), mul_zero]
    simp only [F₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hγ0, zero_add]
    exact mul_ne_zero hpos.ne' hne
  refine ⟨F, hF.isPiecewiseAffineOn_of_isCompact (isCompact_closedBall _ _), hFb,
    ⟨hF.continuousOn, hFcube, fun u hu => ⟨fun hFu => ?_, fun hu' => hFb hu' ▸ hbm hu'⟩⟩,
    fun u hu => ⟨fun hFu => ?_, fun ⟨hu', hbu⟩ => hFb hu' ▸ hbu⟩⟩
  · by_contra hu'
    have hu1 : ‖u‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hu)
      fun h => hu' (mem_sphere_zero_iff_norm.2 h)
    have h1 : ‖F u‖ = 1 := mem_sphere_zero_iff_norm.1 hFu
    linarith [hFle u]
  · by_cases hu' : u ∈ S₀
    · exact ⟨hu', hFb hu' ▸ hFu⟩
    · have hu1 : ‖u‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hu)
        fun h => hu' (mem_sphere_zero_iff_norm.2 h)
      obtain ⟨i, hi, hne⟩ := hFint u hu hu1
      exact absurd ((mem_wDisk_iff (hFcube hu)).1 hFu i hi) hne

/-- **`JoinFillStmt`** holds. -/
theorem joinFillStmt : JoinFillStmt :=
  fun _ _ _ _ hp hqd hb _ hbm hcol => exists_joinFill hp hqd hb hbm hcol

end Fill

end TopComb.HW
