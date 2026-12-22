module

public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.NewmanSmith
public import TopComb.Cech.Homotopy
public import TopComb.Cech.ManifoldFinitistic

@[expose] public section

/-!
# Free involutions on spheres and maps commuting with them

Bredon, *Introduction to Compact Transformation Groups*, Theorems III.8.3 and III.8.4
(pp. 150–152), in Čech cohomology with coefficients in `ℤ₂`.

* **Smith groups and fixed sets** (`Cech.subsingleton_smithCohomology_of_injective_fixed`): if
  `G` is cyclic of prime order acting on a finitistic `X` and the restrictions
  `Ȟᵐ(X, A) → Ȟᵐ(X^G, A^G)` are injective in every degree, then every Smith group `Ȟᵐ_ρ(X, A)`
  vanishes: the connecting maps of (7.5) are injective on the Smith summand, and the downward
  induction from infinity of p. 144 concludes.
* **Equivariant maps from free spaces** (`Cech.cohomologyMap_eq_zero_of_isEmpty_fixedPoints`):
  let `φ : X → Y` be an equivariant map, `X` free and finitistic with `Ȟᵐ(X) = 0` for `m > n` and
  `g^* = 1` on `Ȟⁿ(X)`, and `Y` finitistic with `Ȟ*(Y) → Ȟ*(Y^G)` injective. Then
  `φ^* = 0` on `Ȟⁿ`: the Smith component of `φ^*(v)` vanishes since `Ȟⁿ_ρ(Y) = 0`, so
  `φ^*(v) = ρ^*(s)` by (7.5) for `X`, and `ρ^*(s) = ρ^* i^*(x) = 0` (as in the proof of the
  vanishing of `π^*` on p. 151).
* **The chord retraction** (`Cech.chordPoint`, Figure III-1): for a unit vector `x` and a point
  `w ≠ x` of the closed unit ball, the line from `x` through `w` meets the unit sphere again in
  `x + (2(1 − ⟪x, w⟫)/‖w − x‖²)(w − x)`. For a map `τ` of the sphere `Sⁿ` without fixed points,
  moving `y` to `τx` along the chords from `x` deforms `Sⁿ × Sⁿ − Δ` onto
  `{(x, τx)}` (`Cech.injective_cohomologyMap_deletedSquare`).
* **Theorem III.8.4** (`Cech.cohomologyMap_eq_zero_of_free_involution`): for a free involution
  `τ` of the unit sphere `Sⁿ`, `n ≥ 1`, of a real inner product space of dimension `n + 1`, a map
  `f` with `τ f(x) ≠ f τ(x)` for all `x` induces `f^* = 0` on `Ȟⁿ(Sⁿ; ℤ₂)`. The proof is the
  book's: `M = Sⁿ × Sⁿ − Δ` with the involution `(x, y) ↦ (τy, τx)`, whose fixed set
  `{(x, τx)}` is a deformation retract, the equivariant map `φ(x) = (f x, τ f τ x)` and
  `f = pr₁ ∘ φ`. `M` is finitistic, being a subspace of a finite-dimensional normed space.
* **Theorem III.8.3** (`Cech.mul_comm_of_free_sphere`): in a group acting freely on `Sⁿ` by
  homeomorphisms, every element of order `2` commutes with every element.
-/

noncomputable section

open Set CategoryTheory Limits MulAction Module
open scoped Pointwise unitInterval RealInnerProductSpace

namespace TopComb.Cech

universe u v

section Vanishing

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A) {p : ℕ} [Fact p.Prime] {g : G}
  (M : ModuleCat.{u} (ZMod p)) (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hAc hG hg in
/-- **Smith groups vanish when the fixed set carries the cohomology** (Bredon, (7.5) and the
proof of Theorem III.7.9, p. 144): for `G` cyclic of prime order acting on a finitistic `X`, if
the restrictions `Ȟᵐ(X, A; M) → Ȟᵐ(X^G, A^G; M)` are injective for all `m`, then
`Ȟⁿ_ρ(X, A; M) = 0` for every `n` and every `ρ = τ^i`, `1 ≤ i ≤ p − 1`. -/
theorem subsingleton_smithCohomology_of_injective_fixed (hX : Finitistic X)
    (hres : ∀ m, Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M m
      (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G X → X)) (fun _ _ => rfl)
      (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _)).hom)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) (n : ℕ) :
    Subsingleton (smithCohomology G X hA .rel p g i M n) := by
  -- the connecting maps of (7.5) are injective on the Smith summand
  have inj : ∀ {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) (m : ℕ) (x y), y = 0 →
      (smithCohomologyConnecting G X hA .rel p g M hG hg hj hjp m).hom (x, y) = 0 → x = 0 := by
    intro j hj hjp m x y hy hx
    subst hy
    obtain ⟨z, hz⟩ :=
      (exact_smithCohomologyInclusion_connecting hA .rel p M hG hg hj hjp m (x, 0)).mp hx
    have h2 : ((smithCohomologyFixedInclusion G X hA p g M hAc (p - j) m).hom z).2 = 0 := by
      change (fixedPointsCohomologyIso (G := G) A M m hAc).hom.hom
        ((smithCohomologyInclusion G X hA .rel p g M (p - j) m).hom z).2 = 0
      rw [hz, map_zero]
    rw [smithCohomologyFixedInclusion_snd] at h2
    have hz0 : z = 0 := (cohomologyIsoCovering (G := G) .rel A M m).toLinearEquiv.injective
      ((hres m (h2.trans (map_zero _).symm)).trans (map_zero _).symm)
    rw [hz0, map_zero] at hz
    exact (congrArg Prod.fst hz).symm
  -- the composite of `r` such maps kills the image of a nerve of dimension `d < m + r`
  have key : ∀ (𝒰 : GCovering G X) (d : ℕ), 𝒰.DimLE d → ∀ r j, 1 ≤ j → j ≤ p - 1 → ∀ m,
      d < m + r → ∀ y, (toSmithCohomology hA .rel p g j M m 𝒰).hom y = 0 := by
    intro 𝒰 d hd r
    induction r with
    | zero =>
      intro j _ _ m hm y
      have := 𝒰.subsingleton_smithCohomology_of_dimLE hA .rel g M hd j (r := m) hm
      rw [Subsingleton.elim y 0, map_zero]
    | succ r ih =>
      intro j hj hjp m hdm y
      obtain ⟨i', hi', hip', rfl⟩ : ∃ i', 1 ≤ i' ∧ i' ≤ p - 1 ∧ j = p - i' :=
        ⟨p - j, by omega, by omega, by omega⟩
      have hc := smithCohomologyConnecting_toSmithCohomology hA .rel p M hG hg hi' hip' m 𝒰 y 0
      rw [ih i' hi' hip' (m + 1) (by omega)] at hc
      exact inj hi' hip' m _ _ (map_zero _) hc
  exact ModuleCat.subsingleton_of_isZero (isZero_smithCohomology_of_finitistic hA .rel g M hX i n
    fun 𝒰 d _ hd y => key 𝒰 d hd (d + 1) i hi hip n (by omega) y)

end Vanishing

section FreeMap

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {g : G}
  (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [ParacompactSpace X] [T2Space X]
  [ParacompactSpace Y] [T2Space Y] (M : ModuleCat.{u} (ZMod p))

include hG hg in
/-- **Equivariant maps from a free space into a space carried by its fixed set** (Bredon, proof
of Theorem III.8.4, p. 151): let `G` be cyclic of prime order `p`, `X` a finitistic free
`G`-space with `Ȟᵐ(X; M) = 0` for `m > n` on which `g^*` is the identity on `Ȟⁿ(X; M)`, and `Y`
a finitistic `G`-space whose restrictions `Ȟᵐ(Y; M) → Ȟᵐ(Y^G; M)` are injective. Then every
equivariant map `φ : X → Y` induces `φ^* = 0 : Ȟⁿ(Y; M) → Ȟⁿ(X; M)`. -/
theorem cohomologyMap_eq_zero_of_isEmpty_fixedPoints [IsEmpty (fixedPoints G X)]
    (hX : Finitistic X) (hY : Finitistic Y) {n : ℕ}
    (hXn : ∀ m, n < m → Subsingleton (cohomology PUnit.{1} X ∅ M m))
    (htriv : cohomologySmul (fun c : G => (smul_set_empty (a := c) : c • (∅ : Set X) = ∅).subset)
      .rel M n g = 𝟙 _)
    (hres : ∀ m, Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M m
      (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G Y → Y)) (fun _ _ => rfl)
      (subset_rfl : (Subtype.val ⁻¹' (∅ : Set Y) : Set (fixedPoints G Y)) ⊆ _)).hom)
    {φ : X → Y} (hφ : Continuous φ) (hφe : ∀ (c : G) x, φ (c • x) = c • φ x) :
    cohomologyMap (G := PUnit.{1}) (B := ∅) .rel M n hφ (fun _ _ => rfl) (empty_subset _) = 0 := by
  have hp1 := Smith.one_le_prime_sub_one p
  have hp2 := (Fact.out : p.Prime).two_le
  have hAX : ∀ c : G, c • (∅ : Set X) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have hAY : ∀ c : G, c • (∅ : Set Y) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have hYs : ∀ j, 1 ≤ j → j ≤ p - 1 → Subsingleton (smithCohomology G Y hAY .rel p g j M n) :=
    fun j hj hjp => subsingleton_smithCohomology_of_injective_fixed hAY isClosed_empty M hG hg hY
      hres hj hjp n
  have hXs := subsingleton_smithCohomology_of_finitistic hAX .rel M hG hg hX (N := n + 1)
    (fun m hm => hXn m (by omega)) (i := 1) le_rfl (by omega) (n := n + 1) le_rfl
  have key : cohomologyMap (B := ∅) .rel M n hφ hφe (empty_subset _) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    set w := (cohomologyMap (B := ∅) .rel M n hφ hφe (empty_subset _)).hom v
    have h1 : ((smithCohomologyInclusion G X hAX .rel p g M (p - (p - 1)) n).hom w).1 = 0 := by
      rw [smithCohomologyInclusion_fst_naturality hAX hAY .rel g M hφ hφe (empty_subset _)]
      have := hYs (p - (p - 1)) (by omega) (by omega)
      rw [Subsingleton.elim ((smithCohomologyInclusion G Y hAY .rel p g M _ n).hom v).1 0,
        map_zero]
    have hinc : (smithCohomologyFixedInclusion G X hAX p g M isClosed_empty (p - (p - 1)) n).hom
        w = 0 := by
      have : Subsingleton (fixedPointsCohomology G X p M ∅ n) :=
        subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) _ .rel M n
      exact Prod.ext h1 (Subsingleton.elim _ _)
    obtain ⟨s, hs⟩ := (exact_smithCohomologyProjection_fixedInclusion X hAX p M isClosed_empty hG
      hg hp1 le_rfl n w).mp hinc
    obtain ⟨x, hx⟩ := (exact_smithCohomologyInclusion_connecting hAX .rel p M hG hg (i := 1)
      le_rfl (by omega) n (s, 0)).mp (Subsingleton.elim _ _)
    have hx1 : ((smithCohomologyInclusion G X hAX .rel p g M (p - 1) n).hom x).1 = s :=
      congrArg Prod.fst hx
    rw [← hs, ← hx1]
    exact smithCohomologyProjection_inclusion_eq_zero hAX .rel g M n htriv hp1 x
  rw [← cancel_epi (cohomologyIsoCovering (G := G) .rel (∅ : Set Y) M n).hom,
    ← cohomologyIsoCovering_naturality .rel M n hφ hφe (empty_subset _), key, zero_comp,
    comp_zero]

end FreeMap

section Chord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The second point of a chord** (Bredon, Figure III-1, p. 151): for a unit vector `x` and a
point `w`, the point `x + (2(1 − ⟪x, w⟫)/‖w − x‖²)(w − x)`. For `⟪x, w⟫ < 1` it is the second
point in which the line from `x` through `w` meets the unit sphere. -/
def chordPoint (x w : E) : E :=
  x + (2 * (1 - ⟪x, w⟫) / ‖w - x‖ ^ 2) • (w - x)

theorem sub_ne_zero_of_inner_lt_one {x w : E} (hx : ‖x‖ = 1) (ha : ⟪x, w⟫ < 1) : w - x ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  subst h
  rw [real_inner_self_eq_norm_sq, hx] at ha
  norm_num at ha

/-- `⟪x, y⟫ < 1` for distinct unit vectors. -/
theorem inner_lt_one_of_ne {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) : ⟪x, y⟫ < 1 := by
  have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h)) 2
  rw [norm_sub_sq_real, hx, hy] at h1
  linarith

/-- **The chord point lies on the unit sphere.** -/
theorem norm_chordPoint {x w : E} (hx : ‖x‖ = 1) (ha : ⟪x, w⟫ < 1) : ‖chordPoint x w‖ = 1 := by
  have hd := sub_ne_zero_of_inner_lt_one hx ha
  have hD : ‖w - x‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have hxd : ⟪x, w - x⟫ = ⟪x, w⟫ - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx, one_pow]
  have h2 : ‖chordPoint x w‖ ^ 2 = 1 ^ 2 := by
    rw [chordPoint, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hxd, hx]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

/-- **The chord point differs from `x`.** -/
theorem chordPoint_ne {x w : E} (hx : ‖x‖ = 1) (ha : ⟪x, w⟫ < 1) : chordPoint x w ≠ x := by
  have hd := sub_ne_zero_of_inner_lt_one hx ha
  have hs : 2 * (1 - ⟪x, w⟫) / ‖w - x‖ ^ 2 ≠ 0 :=
    div_ne_zero (by linarith) (pow_ne_zero _ (norm_ne_zero_iff.2 hd))
  intro h
  rw [chordPoint, add_eq_left] at h
  exact smul_ne_zero hs hd h

/-- **The chord point of a unit vector `w ≠ x` is `w`.** -/
theorem chordPoint_eq_of_norm {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ha : ⟪x, w⟫ < 1) :
    chordPoint x w = w := by
  have hd := sub_ne_zero_of_inner_lt_one hx ha
  have hD : ‖w - x‖ ^ 2 = 2 * (1 - ⟪x, w⟫) := by
    rw [norm_sub_sq_real, hx, hw, real_inner_comm]
    ring
  rw [chordPoint, hD, div_self (by linarith), one_smul, add_sub_cancel]

/-- **Continuity of the chord point.** -/
theorem continuous_chordPoint {α : Type*} [TopologicalSpace α] {f g : α → E} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, g a - f a ≠ 0) :
    Continuous fun a => chordPoint (f a) (g a) :=
  hf.add (((continuous_const.mul (continuous_const.sub (hf.inner hg))).div
    ((hg.sub hf).norm.pow 2) fun a => pow_ne_zero _ (norm_ne_zero_iff.2 (h a))).smul (hg.sub hf))

end Chord

section DeletedSquare

/-- **The deleted square** `S × S − Δ` of a space `S`. -/
abbrev DeletedSquare (S : Type*) : Type _ :=
  {q : S × S // q.1 ≠ q.2}

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem norm_coe_sphere (x : Metric.sphere (0 : E) 1) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

variable {τ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}

/-- The point `t y + (1 − t) τ x` of the chord from `τ x` to `y`, for `q = (x, y)`. -/
def chordTarget (τ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (t : I)
    (q : DeletedSquare (Metric.sphere (0 : E) 1)) : E :=
  (t : ℝ) • (q.1.2 : E) + (1 - (t : ℝ)) • (τ q.1.1 : E)

theorem inner_chordTarget_lt_one (hτ : ∀ x, τ x ≠ x) (t : I)
    (q : DeletedSquare (Metric.sphere (0 : E) 1)) :
    ⟪(q.1.1 : E), chordTarget τ t q⟫ < 1 := by
  have h1 := inner_lt_one_of_ne (norm_coe_sphere q.1.1) (norm_coe_sphere q.1.2)
    fun h => q.2 (Subtype.ext h)
  have h2 := inner_lt_one_of_ne (norm_coe_sphere q.1.1) (norm_coe_sphere (τ q.1.1))
    fun h => hτ q.1.1 (Subtype.ext h).symm
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [chordTarget, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e2 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 ht1)
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0]
    linarith
  · have e1 := mul_lt_mul_of_pos_left h1 h0
    linarith

/-- **The chord homotopy** (Bredon, Figure III-1, p. 151): `(t, (x, y)) ↦ (x, F(t, x, y))`, with
`F(t, x, y)` the second point of the line from `x` through `t y + (1 − t) τ x`. -/
def chordHomotopyFun (hτ : ∀ x, τ x ≠ x) (p : I × DeletedSquare (Metric.sphere (0 : E) 1)) :
    DeletedSquare (Metric.sphere (0 : E) 1) :=
  ⟨(p.2.1.1, ⟨chordPoint (p.2.1.1 : E) (chordTarget τ p.1 p.2), mem_sphere_zero_iff_norm.2
      (norm_chordPoint (norm_coe_sphere _) (inner_chordTarget_lt_one hτ p.1 p.2))⟩),
    fun h => chordPoint_ne (norm_coe_sphere _) (inner_chordTarget_lt_one hτ p.1 p.2)
      (congrArg Subtype.val h).symm⟩

theorem continuous_chordHomotopyFun (hτc : Continuous τ) (hτ : ∀ x, τ x ≠ x) :
    Continuous (chordHomotopyFun hτ) := by
  have h1 : Continuous fun p : I × DeletedSquare (Metric.sphere (0 : E) 1) => (p.2.1.1 : E) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous fun p : I × DeletedSquare (Metric.sphere (0 : E) 1) =>
      chordTarget τ p.1 p.2 := by
    have hy : Continuous fun p : I × DeletedSquare (Metric.sphere (0 : E) 1) => (p.2.1.2 : E) :=
      continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hx : Continuous fun p : I × DeletedSquare (Metric.sphere (0 : E) 1) => (τ p.2.1.1 : E) :=
      continuous_subtype_val.comp (hτc.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    have ht : Continuous fun p : I × DeletedSquare (Metric.sphere (0 : E) 1) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (ht.smul hy).add ((continuous_const.sub ht).smul hx)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd)) (Continuous.subtype_mk ?_ _)) _
  exact continuous_chordPoint h1 h2 fun p =>
    sub_ne_zero_of_inner_lt_one (norm_coe_sphere _) (inner_chordTarget_lt_one hτ p.1 p.2)

theorem chordHomotopyFun_zero (hτ : ∀ x, τ x ≠ x) (q : DeletedSquare (Metric.sphere (0 : E) 1)) :
    (chordHomotopyFun hτ (0, q)).1 = (q.1.1, τ q.1.1) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change chordPoint (q.1.1 : E) (chordTarget τ 0 q) = τ q.1.1
  have e : chordTarget τ 0 q = (τ q.1.1 : E) := by
    simp [chordTarget]
  have h := chordPoint_eq_of_norm (w := chordTarget τ 0 q) (norm_coe_sphere q.1.1)
    (by rw [e]; exact norm_coe_sphere _) (inner_chordTarget_lt_one hτ 0 q)
  rw [h, e]

theorem chordHomotopyFun_one (hτ : ∀ x, τ x ≠ x) (q : DeletedSquare (Metric.sphere (0 : E) 1)) :
    chordHomotopyFun hτ (1, q) = q := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change chordPoint (q.1.1 : E) (chordTarget τ 1 q) = q.1.2
  have e : chordTarget τ 1 q = (q.1.2 : E) := by
    simp [chordTarget]
  have h := chordPoint_eq_of_norm (w := chordTarget τ 1 q) (norm_coe_sphere q.1.1)
    (by rw [e]; exact norm_coe_sphere _) (inner_chordTarget_lt_one hτ 1 q)
  rw [h, e]

variable {R : Type v} [CommRing R]

/-- **The fixed set of `(x, y) ↦ (τy, τx)` is a deformation retract of `Sⁿ × Sⁿ − Δ`** (Bredon,
proof of Theorem III.8.4, p. 150): for a map `τ` of the unit sphere without fixed points and a
set `Z` of the points `(x, τx)`, the restrictions `Ȟᵐ(Sⁿ × Sⁿ − Δ; M) → Ȟᵐ(Z; M)` are injective
(indeed bijective). The retraction is `(x, y) ↦ (x, τx)`, and the chord homotopy
(`Cech.chordHomotopyFun`) joins it to the identity. -/
theorem injective_cohomologyMap_deletedSquare (hτc : Continuous τ) (hτ : ∀ x, τ x ≠ x)
    (M : ModuleCat.{max u v} R) {Z : Set (DeletedSquare (Metric.sphere (0 : E) 1))}
    (hZ : ∀ q, q ∈ Z ↔ q.1.2 = τ q.1.1) (m : ℕ) :
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M m
      (continuous_subtype_val : Continuous (Subtype.val : Z → _)) (fun _ _ => rfl)
      (subset_rfl : (Subtype.val ⁻¹' (∅ : Set (DeletedSquare (Metric.sphere (0 : E) 1))) :
        Set Z) ⊆ _)).hom := by
  let r : C(DeletedSquare (Metric.sphere (0 : E) 1), Z) :=
    ⟨fun q => ⟨⟨(q.1.1, τ q.1.1), fun h => hτ q.1.1 h.symm⟩, (hZ _).2 rfl⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_fst.comp continuous_subtype_val
      · exact hτc.comp (continuous_fst.comp continuous_subtype_val)⟩
  have hr : ∀ z : Z, r z = z := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl
    ((hZ z.1).1 z.2).symm))
  let F : ((⟨Subtype.val, continuous_subtype_val⟩ : C(Z, _)).comp r).Homotopy
      (ContinuousMap.id _) :=
    { toFun := chordHomotopyFun hτ
      continuous_toFun := continuous_chordHomotopyFun hτc hτ
      map_zero_left := fun q => Subtype.ext (chordHomotopyFun_zero hτ q)
      map_one_left := chordHomotopyFun_one hτ }
  have := isIso_cohomologyMap_of_deformationRetract (A := ∅) .rel M m r hr F
    (fun _ h => h.elim) (fun _ _ h => h.elim)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- **`Sⁿ × Sⁿ − Δ` is finitistic**: it is a subspace of the finite-dimensional space `E × E`. -/
theorem finitistic_deletedSquare [FiniteDimensional ℝ E] :
    Finitistic (DeletedSquare (Metric.sphere (0 : E) 1)) := by
  have he : Topology.IsEmbedding
      (fun q : DeletedSquare (Metric.sphere (0 : E) 1) => ((q.1.1 : E), (q.1.2 : E))) :=
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).comp
      Topology.IsEmbedding.subtypeVal
  have hd : coveringDim (E × E) = finrank ℝ (E × E) := coveringDim_eq_of_chartedSpace
  exact finitistic_of_coveringDimLE (n := finrank ℝ (E × E))
    (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 (he.coveringDim_le.trans hd.le)))

end DeletedSquare

section Involution

variable {α : Type*} (τ : α → α) (hτ : Function.Involutive τ)

/-- **The action of `ℤˣ` through an involution** `τ`: `-1` acts by `τ`. -/
@[instance_reducible]
def involutionAction : MulAction ℤˣ α where
  smul c x := if c = 1 then x else τ x
  one_smul x := by
    change (if (1 : ℤˣ) = 1 then x else τ x) = x
    simp
  mul_smul c d x := by
    let f (a : ℤˣ) (y : α) := if a = 1 then y else τ y
    change f (c * d) x = f c (f d x)
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
      simp [f, hτ x]

theorem involutionAction_smul (c : ℤˣ) (x : α) :
    (letI := involutionAction τ hτ; c • x) = if c = 1 then x else τ x :=
  rfl

theorem involutionAction_neg_one_smul (x : α) :
    (letI := involutionAction τ hτ; (-1 : ℤˣ) • x) = τ x := by
  change (if (-1 : ℤˣ) = 1 then x else τ x) = τ x
  simp [show (-1 : ℤˣ) ≠ 1 by decide]

theorem continuousConstSMul_involutionAction [TopologicalSpace α] (hτc : Continuous τ) :
    letI := involutionAction τ hτ
    ContinuousConstSMul ℤˣ α :=
  letI := involutionAction τ hτ
  ⟨fun c => by
    by_cases hc : c = 1
    · simp only [involutionAction_smul, hc, ite_true]
      exact continuous_id
    · simp only [involutionAction_smul, hc, ite_false]
      exact hτc⟩

theorem mem_fixedPoints_involutionAction {x : α} :
    (letI := involutionAction τ hτ; x ∈ fixedPoints ℤˣ α) ↔ τ x = x := by
  let _ := involutionAction τ hτ
  refine ⟨fun h => (involutionAction_neg_one_smul τ hτ x).symm.trans (h (-1)), fun h c => ?_⟩
  rw [involutionAction_smul]
  split_ifs
  · rfl
  · exact h

theorem nat_card_units_int : Nat.card ℤˣ = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

theorem mem_zpowers_neg_one (c : ℤˣ) : c ∈ Subgroup.zpowers (-1 : ℤˣ) := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

end Involution

section Theorems

/-- **The involution `(x, y) ↦ (τy, τx)`** of the deleted square (Bredon, proof of Theorem III.8.4,
p. 150). -/
def deletedSquareSwap {S : Type*} (τ : S → S) (hτ : Function.Involutive τ) (q : DeletedSquare S) :
    DeletedSquare S :=
  ⟨(τ q.1.2, τ q.1.1), fun h => q.2 (hτ.injective h).symm⟩

theorem deletedSquareSwap_involutive {S : Type*} (τ : S → S) (hτ : Function.Involutive τ) :
    Function.Involutive (deletedSquareSwap τ hτ) := fun _ =>
  Subtype.ext (Prod.ext (hτ _) (hτ _))

theorem continuous_deletedSquareSwap {S : Type*} [TopologicalSpace S] {τ : S → S}
    (hτc : Continuous τ) (hτ : Function.Involutive τ) : Continuous (deletedSquareSwap τ hτ) :=
  Continuous.subtype_mk (Continuous.prodMk (hτc.comp (continuous_snd.comp continuous_subtype_val))
    (hτc.comp (continuous_fst.comp continuous_subtype_val))) _

/-- The fixed points of `(x, y) ↦ (τy, τx)` are the points `(x, τx)`. -/
theorem deletedSquareSwap_eq_self_iff {S : Type*} {τ : S → S} (hτ : Function.Involutive τ)
    (q : DeletedSquare S) : deletedSquareSwap τ hτ q = q ↔ q.1.2 = τ q.1.1 := by
  refine ⟨fun h => (congrArg (fun r : DeletedSquare S => r.1.2) h).symm, fun h => ?_⟩
  refine Subtype.ext (Prod.ext ?_ h.symm)
  change τ q.1.2 = q.1.1
  rw [h, hτ]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- **Theorem III.8.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.8.4,
p. 150, with "`f` has even degree" read as `f^* = 0` on `Ȟⁿ(Sⁿ; ℤ₂)`): let `τ` be a homeomorphism
of period `2` without fixed points of the unit sphere `Sⁿ`, `n ≥ 1`, of a real inner product space
of dimension `n + 1`, and let `f : Sⁿ → Sⁿ` be a map with `τ f(x) ≠ f τ(x)` for all `x`. Then `f`
induces the zero map on `Ȟⁿ(Sⁿ; ℤ₂)`. -/
theorem cohomologyMap_eq_zero_of_free_involution (hE : finrank ℝ E = n + 1) (hn : n ≠ 0)
    {τ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} (hτc : Continuous τ)
    (hτ : Function.Involutive τ) (hfix : ∀ x, τ x ≠ x)
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} (hf : Continuous f)
    (hfτ : ∀ x, τ (f x) ≠ f (τ x)) :
    cohomologyMap (G := PUnit.{1}) (B := ∅) .rel (Smith.fieldCoeff.{0, u} (ZMod 2)) n hf
      (fun _ _ => rfl) (empty_subset _) = 0 := by
  have hS := isModCohomologySphere_sphere 2 hE hn
  let sw := deletedSquareSwap τ hτ
  have hsw : Function.Involutive sw := deletedSquareSwap_involutive τ hτ
  let _ := involutionAction τ hτ
  let _ := involutionAction sw hsw
  have _ := continuousConstSMul_involutionAction τ hτ hτc
  have _ := continuousConstSMul_involutionAction sw hsw (continuous_deletedSquareSwap hτc hτ)
  have : IsEmpty (fixedPoints ℤˣ (Metric.sphere (0 : E) 1)) :=
    ⟨fun x => hfix x.1 ((mem_fixedPoints_involutionAction τ hτ).1 x.2)⟩
  -- the equivariant map `φ(x) = (f x, τ f τ x)`
  let φ : Metric.sphere (0 : E) 1 → DeletedSquare (Metric.sphere (0 : E) 1) := fun x =>
    ⟨(f x, τ (f (τ x))), fun h => hfτ x (by simp only at h; rw [h]; exact hτ _)⟩
  have hφc : Continuous φ :=
    Continuous.subtype_mk (hf.prodMk (hτc.comp (hf.comp hτc))) _
  have hφe : ∀ (c : ℤˣ) x, φ (c • x) = c • φ x := by
    intro c x
    rcases Int.units_eq_one_or c with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [involutionAction_neg_one_smul τ hτ, involutionAction_neg_one_smul sw hsw]
      refine Subtype.ext (Prod.ext (hτ _).symm ?_)
      change τ (f (τ (τ x))) = τ (f x)
      rw [hτ x]
  have hZ : ∀ q : DeletedSquare (Metric.sphere (0 : E) 1),
      q ∈ fixedPoints ℤˣ (DeletedSquare (Metric.sphere (0 : E) 1)) ↔ q.1.2 = τ q.1.1 :=
    fun q => (mem_fixedPoints_involutionAction sw hsw).trans (deletedSquareSwap_eq_self_iff hτ q)
  have h1 := rank_cohomology_of_isModCohomologySphere (G := ℤˣ) hS hn (j := n) (Or.inr rfl)
  have htriv := cohomologySmul_eq_id_of_rank_eq_one
    (fun c : ℤˣ => (smul_set_empty (a := c) : c • (∅ : Set (Metric.sphere (0 : E) 1)) = ∅).subset)
    .rel n (Smith.fieldCoeff.{0, u} (ZMod 2)) (g := (-1 : ℤˣ)) (by decide) h1
  have h0 := cohomologyMap_eq_zero_of_isEmpty_fixedPoints (G := ℤˣ) (g := -1) nat_card_units_int
    mem_zpowers_neg_one (Smith.fieldCoeff.{0, u} (ZMod 2)) finitistic_of_compactSpace
    finitistic_deletedSquare
    (fun m hm => subsingleton_of_isModCohomologySphere hS (by omega) (by omega)) htriv
    (fun m => injective_cohomologyMap_deletedSquare hτc hfix _ hZ m) hφc hφe
  have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := Smith.fieldCoeff.{0, u} (ZMod 2))
    (n := n) (A := ∅) (B := ∅) (C := ∅) hφc (fun _ _ => rfl)
    (continuous_fst.comp continuous_subtype_val :
      Continuous fun q : DeletedSquare (Metric.sphere (0 : E) 1) => q.1.1) (fun _ _ => rfl)
    hf (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  exact e.trans (by rw [h0, comp_zero])

/-- **Theorem III.8.3** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.8.3,
p. 150): let a group `G` act freely by homeomorphisms on the unit sphere `Sⁿ` of a real inner
product space of dimension `n + 1`. Then every element of order `2` of `G` lies in the center of
`G`. -/
theorem mul_comm_of_free_sphere (hE : finrank ℝ E = n + 1) {G : Type*} [Group G]
    [MulAction G (Metric.sphere (0 : E) 1)] [ContinuousConstSMul G (Metric.sphere (0 : E) 1)]
    (hfree : ∀ (h : G) (x : Metric.sphere (0 : E) 1), h • x = x → h = 1) {g : G}
    (hg : orderOf g = 2) (h : G) :
    g * h = h * g := by
  have hg1 : g ≠ 1 := fun h1 => by
    rw [h1, orderOf_one] at hg
    norm_num at hg
  have hgg : ∀ x : Metric.sphere (0 : E) 1, g • g • x = x := fun x => by
    rw [smul_smul, ← sq, ← hg, pow_orderOf_eq_one, one_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `S⁰ = {v, -v}`: `h` fixes `x₀` or moves it to `g x₀`
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    let x₀ : Metric.sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
    have hspan := (finrank_eq_one_iff_of_ne_zero' v hv0).1 hE
    have hpm : ∀ y : Metric.sphere (0 : E) 1, (y : E) = v ∨ (y : E) = -v := fun y => by
      obtain ⟨c, hc⟩ := hspan y
      have hc1 : |c| = 1 := by
        have := norm_coe_sphere y
        rwa [← hc, norm_smul, hv, mul_one, Real.norm_eq_abs] at this
      rcases (abs_eq zero_le_one).1 hc1 with h1 | h1
      · left
        rw [← hc, h1, one_smul]
      · right
        rw [← hc, h1, neg_one_smul]
    have hgx : ((g • x₀ : Metric.sphere (0 : E) 1) : E) = -v :=
      (hpm _).resolve_left fun h' => hg1 (hfree g x₀ (Subtype.ext h'))
    rcases hpm (h • x₀) with h1 | h1
    · obtain rfl := hfree h x₀ (Subtype.ext h1)
      rw [mul_one, one_mul]
    · have hx : (g⁻¹ * h) • x₀ = x₀ := by
        rw [mul_smul, show h • x₀ = g • x₀ from Subtype.ext (h1.trans hgx.symm), inv_smul_smul]
      obtain rfl := inv_mul_eq_one.1 (hfree _ x₀ hx)
      rfl
  · by_contra hne
    have hfτ : ∀ x : Metric.sphere (0 : E) 1, g • h • x ≠ h • g • x := fun x hx => hne <| by
      rw [smul_smul, smul_smul] at hx
      have h2 := hfree _ x (by rw [mul_smul, hx, inv_smul_smul] : ((h * g)⁻¹ * (g * h)) • x = x)
      exact inv_mul_eq_one.1 h2 |>.symm
    have h0 := cohomologyMap_eq_zero_of_free_involution hE hn.ne' (τ := (g • ·))
      (continuous_const_smul g) hgg (fun x hx => hg1 (hfree g x hx)) (f := (h • ·))
      (continuous_const_smul h) hfτ
    have hb := bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{0, u} (ZMod 2)) n
      (Homeomorph.smul h : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1)
      (A := ∅) (B := ∅) (preimage_empty)
    have hS := isModCohomologySphere_sphere 2 hE hn.ne'
    have hnt : Nontrivial (cohomology PUnit.{1} (Metric.sphere (0 : E) 1) ∅
        (Smith.fieldCoeff.{0, u} (ZMod 2)) n) := by
      refine not_subsingleton_iff_nontrivial.1 fun hs => ?_
      have h1 := hS n
      rw [rankENat_eq_zero] at h1
      simp [hn.ne'] at h1
    obtain ⟨y, hy⟩ := exists_ne (0 : cohomology PUnit.{1} (Metric.sphere (0 : E) 1) ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) n)
    refine hy (hb.1 ?_)
    rw [map_zero]
    exact congrArg (fun φ => φ.hom y) h0

end Theorems

end TopComb.Cech
