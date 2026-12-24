module

public import TopComb.TransformationGroups.EquivariantFibration.Basic
public import TopComb.TransformationGroups.EquivariantFibration.PartialLifts
public import TopComb.TransformationGroups.InvariantPartitions
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.HomogeneousRetract
public import TauCeti.Topology.PartitionOfUnity.Shrink

/-!
# Equivariant transport along homotopies in a homogeneous space

Let `G` be a compact Lie group and `H` a closed subgroup. For every `G`-homotopy
`φ : [0, 1] × X → G/H` there is a continuous map `γ : [0, 1] × X → G` with
`φ(t, x) = γ(t, x) φ(0, x)`, `γ(0, x) = 1` and `γ(t, g x) = g γ(t, x) g⁻¹`
(`TopComb.exists_transport_homogeneous`). Consequently every `G`-map into `G/H` is a `G`-fibration
(`TopComb.isEquivariantFibration_of_homogeneous`; T. tom Dieck, *Transformation Groups*, Exercise
I.(7.5).7).

The map `γ` is constructed locally from a **diagonal section**: a continuous map `s` from an
invariant neighbourhood of the diagonal of `G/H × G/H` to `G` with `s(y, x) x = y` and
`s(g y, g x) = g s(y, x) g⁻¹` (`TopComb.exists_diagonalSection_homogeneous`). It comes from the
slice theorem for the action `(h, k) g = h g k⁻¹` of `H × H` on `G`. The local maps are put
together by `TopComb.exists_lift_of_liftsOver`; no condition on the `G`-space `X` is needed.
-/

@[expose] public section

open Set Topology unitInterval Filter Function MulAction

namespace TopComb

/-! ### A partition of unity from countably many functions -/

/-- Countably many continuous functions `f_n ≥ 0` without common zero have a locally finite
partition of unity `(ρ_n)` with `{ρ_n ≠ 0} ⊆ {f_n ≠ 0}` whose values at a point depend only on the
values of the `f_n` there. -/
theorem exists_partitionOfUnity_of_countable {X : Type*} [TopologicalSpace X] (f : ℕ → C(X, ℝ))
    (h0 : ∀ n x, 0 ≤ f n x) (hpos : ∀ x, ∃ n, 0 < f n x) :
    ∃ ρ : PartitionOfUnity ℕ X, (∀ n, support (ρ n) ⊆ support (f n)) ∧
      ∀ x y, (∀ n, f n x = f n y) → ∀ n, ρ n x = ρ n y := by
  classical
  -- bound the functions by `1` and subtract multiples of the earlier functions
  let b : ℕ → C(X, ℝ) := fun n => ⟨fun x => min 1 (f n x), by fun_prop⟩
  have hb0 (n : ℕ) (x : X) : 0 ≤ b n x := le_min zero_le_one (h0 n x)
  let c : ℕ → C(X, ℝ) := fun n =>
    ⟨fun x => max 0 (b n x - n * ∑ j ∈ Finset.range n, b j x), by fun_prop⟩
  have hcb (n : ℕ) (x : X) (h : c n x ≠ 0) : f n x ≠ 0 := by
    intro hf
    refine h (max_eq_left ?_)
    have : b n x = 0 := by change min 1 (f n x) = 0; rw [hf]; exact min_eq_right zero_le_one
    rw [this, zero_sub, neg_nonpos]
    exact mul_nonneg n.cast_nonneg (Finset.sum_nonneg fun j _ => hb0 j x)
  have hlf : LocallyFinite fun n => support (c n) := by
    intro x
    obtain ⟨k, hk⟩ := hpos x
    have hbk : 0 < b k x := lt_min one_pos hk
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / b k x)
    refine ⟨{y | b k x / 2 < b k y},
      (b k).continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hbk)),
      (finite_lt_nat (max (k + 1) N)).subset ?_⟩
    rintro n ⟨y, hy, hky⟩
    rw [mem_ofPred_eq] at hky ⊢
    by_contra hn
    rw [not_lt] at hn
    have hkn : k < n := (Nat.lt_succ_self k).trans_le ((le_max_left _ _).trans hn)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    refine hy (max_eq_left (sub_nonpos.2 ?_))
    have h1 : b k x / 2 ≤ ∑ j ∈ Finset.range n, b j y :=
      hky.le.trans (Finset.single_le_sum (fun j _ => hb0 j y) (Finset.mem_range.2 hkn))
    calc b n y ≤ 1 := min_le_left _ _
      _ = (2 / b k x) * (b k x / 2) := by field_simp
      _ ≤ n * ∑ j ∈ Finset.range n, b j y :=
        mul_le_mul (hN.le.trans hNn) h1 (half_pos hbk).le n.cast_nonneg
  have hcpos (x : X) : ∃ n, 0 < c n x := by
    let n := Nat.find (hpos x)
    refine ⟨n, lt_max_of_lt_right ?_⟩
    have : ∑ j ∈ Finset.range n, b j x = 0 := Finset.sum_eq_zero fun j hj => by
      have hj' := Nat.find_min (hpos x) (Finset.mem_range.1 hj)
      have : f j x = 0 := le_antisymm (not_lt.1 hj') (h0 j x)
      change min 1 (f j x) = 0
      rw [this]
      exact min_eq_right zero_le_one
    rw [this, mul_zero, sub_zero]
    exact lt_min one_pos (Nat.find_spec (hpos x))
  refine ⟨PartitionOfUnity.ofExistsPos c hlf (fun n x => le_max_left _ _) hcpos,
    fun n x hx => hcb n x fun h => hx ?_, fun x y hxy n => ?_⟩
  · rw [PartitionOfUnity.ofExistsPos_apply, h, zero_div]
  · have hc (k : ℕ) : c k x = c k y := by
      change max 0 (min 1 (f k x) - k * ∑ j ∈ Finset.range k, min 1 (f j x)) =
        max 0 (min 1 (f k y) - k * ∑ j ∈ Finset.range k, min 1 (f j y))
      simp only [hxy]
    simp only [PartitionOfUnity.ofExistsPos_apply, hc]

/-! ### Transport from a diagonal section -/

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Type*}
  [TopologicalSpace B] [MulAction G B]

/-- **Transport along a homotopy.** Let `u ≥ 0` be an invariant function on `B × B`, positive on the
diagonal, and `s : {u > 0} → G` a continuous map with `s(y, x) x = y` and
`s(g y, g x) = g s(y, x) g⁻¹`. Then for every `G`-homotopy `φ : [0, 1] × X → B` there is a
continuous map `γ : [0, 1] × X → G` with `γ(0, x) = 1`, `φ(t, x) = γ(t, x) φ(0, x)` and
`γ(t, g x) = g γ(t, x) g⁻¹`. -/
theorem exists_transport_of_diagonalSection (u : C(B × B, ℝ)) (hu0 : ∀ z, 0 ≤ u z)
    (hu1 : ∀ b, 0 < u (b, b)) (hui : ∀ (g : G) a b, u (g • a, g • b) = u (a, b))
    (s : C({z : B × B // 0 < u z}, G)) (hs : ∀ z, s z • z.1.2 = z.1.1)
    (hse : ∀ (g : G) a b (h : 0 < u (a, b)) (h' : 0 < u (g • a, g • b)),
      s ⟨(g • a, g • b), h'⟩ = g * s ⟨(a, b), h⟩ * g⁻¹)
    {X : Type*} [TopologicalSpace X] [MulAction G X] (φ : C(I × X, B))
    (hφ : ∀ (g : G) t x, φ (t, g • x) = g • φ (t, x)) :
    ∃ γ : C(I × X, G), (∀ (g : G) t x, γ (t, g • x) = g * γ (t, x) * g⁻¹) ∧
      (∀ x, γ (0, x) = 1) ∧ ∀ t x, γ (t, x) • φ (0, x) = φ (t, x) := by
  -- a countable invariant partition of unity on `X × I`, subordinate to the sets of all `(x, t)`
  -- for which `(φ(t, x), φ(q, x))` lies in the domain of `s`, for `q` in a countable dense set
  let q : ℕ → I := TopologicalSpace.denseSeq I
  let f : ℕ → C(X × I, ℝ) := fun n => ⟨fun z => u (φ (z.2, z.1), φ (q n, z.1)), by fun_prop⟩
  obtain ⟨ρ, hρ, hρe⟩ := exists_partitionOfUnity_of_countable f (fun n z => hu0 _) fun ⟨x, t⟩ => by
    have ho : IsOpen {r : I | 0 < u (φ (t, x), φ (r, x))} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨n, hr⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open ho
      ⟨t, hu1 (φ (t, x))⟩
    exact ⟨n, hr⟩
  -- `G` acts on itself by conjugation
  let act : MulAction G G :=
    { smul := fun g a => g * a * g⁻¹
      one_smul := fun a => by change 1 * a * 1⁻¹ = a; group
      mul_smul := fun g h a => by change g * h * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹; group }
  let actE : MulAction G (G × X) :=
    { smul := fun g z => (g * z.1 * g⁻¹, g • z.2)
      one_smul := fun z => Prod.ext (one_smul G z.1) (one_smul G z.2)
      mul_smul := fun g h z => Prod.ext (mul_smul g h z.1) (mul_smul g h z.2) }
  let p : G × X → B × X := fun z => (z.1 • φ (0, z.2), z.2)
  let H : I × X → B × X := fun z => (φ z, z.2)
  have hlift (n : ℕ) : LiftsOver G p H (support (ρ n)) := by
    -- over the set belonging to `q`, transport from `φ(θ(0, x), x)` through `φ(q, x)`
    intro O hO θ hθ hW k hk h0
    have hW' (r : I) (x : O) : 0 < u (φ (θ (r, x), x), φ (q n, x)) :=
      (hu0 _).lt_of_ne' (hρ n (hW r x))
    let a : C(I × O, G) := ⟨fun z => s ⟨(φ (θ z, z.2), φ (q n, z.2)), hW' z.1 z.2⟩, by fun_prop⟩
    have ha (g : G) (r : I) (x : O) : a (r, g • x) = g * a (r, x) * g⁻¹ := by
      refine Eq.trans ?_ (hse g _ _ (hW' r x) (by rw [hui]; exact hW' r x))
      refine congrArg s (Subtype.ext (Prod.ext ?_ (hφ g _ _)))
      change φ (θ (r, g • x), g • (x : X)) = _
      rw [hθ, hφ]
    have hk1 (x : O) : (k x).1 • φ (0, (k x).2) = φ (θ (0, x), x) := congrArg Prod.fst (h0 x)
    have hk2 (x : O) : (k x).2 = x := congrArg Prod.snd (h0 x)
    refine ⟨⟨fun z => (a z * (a (0, z.2))⁻¹ * (k z.2).1, z.2), by fun_prop⟩, fun g r x => ?_,
      fun r x => ?_, fun x => ?_⟩
    · refine Prod.ext ?_ rfl
      change a (r, g • x) * (a (0, g • x))⁻¹ * (k (g • x)).1 =
        g * (a (r, x) * (a (0, x))⁻¹ * (k x).1) * g⁻¹
      rw [ha, ha, hk]
      change _ * (g * (k x).1 * g⁻¹) = _
      group
    · refine Prod.ext ?_ rfl
      change (a (r, x) * (a (0, x))⁻¹ * (k x).1) • φ (0, x) = φ (θ (r, x), x)
      have h1 := hk1 x
      rw [hk2] at h1
      rw [mul_smul, mul_smul, h1]
      have h3 : a (0, x) • φ (q n, x) = φ (θ (0, x), x) := hs ⟨_, hW' 0 x⟩
      rw [← h3, inv_smul_smul]
      exact hs ⟨_, hW' r x⟩
    · refine Prod.ext ?_ (hk2 x).symm
      change a (0, x) * (a (0, x))⁻¹ * (k x).1 = (k x).1
      rw [mul_inv_cancel, one_mul]
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := exists_lift_of_liftsOver (G := G) (E := G × X) (p := p) (H := H)
    (f := fun x => (1, x)) ρ (fun n g x t => hρe _ _ (fun k => by
      change u (φ (t, g • x), φ (q k, g • x)) = u (φ (t, x), φ (q k, x))
      rw [hφ, hφ, hui]) n) hlift (by fun_prop)
    (fun g x => Prod.ext (show (1 : G) = g * 1 * g⁻¹ by group) rfl)
    (fun x => Prod.ext (one_smul G _).symm rfl)
  have h2 (z : I × X) : (Φ z).2 = z.2 := congrArg Prod.snd (hΦp z)
  refine ⟨⟨fun z => (Φ z).1, by fun_prop⟩, fun g t x => congrArg Prod.fst (hΦe g t x),
    fun x => congrArg Prod.fst (hΦ0 x), fun t x => ?_⟩
  have h1 := congrArg Prod.fst (hΦp (t, x))
  change (Φ (t, x)).1 • φ (0, (Φ (t, x)).2) = φ (t, x) at h1
  rwa [h2] at h1

end Transport

/-! ### The diagonal section of a homogeneous space -/

section Homogeneous

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A neighbourhood of a closed subgroup `H` of a compact Lie group, invariant under left and right
translation by `H`, has a continuous map `r` to `G` with `r(v) ∈ v H`, `r(v h) = r(v)` and
`r(h v) = h r(v) h⁻¹`. -/
theorem exists_conj_equivariant_section (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (V : Set G) (r : G → G), IsOpen V ∧ 1 ∈ V ∧ ContinuousOn r V ∧
      (∀ v ∈ V, ∀ h ∈ H, v * h ∈ V ∧ r (v * h) = r v) ∧
      (∀ v ∈ V, ∀ h ∈ H, h * v ∈ V ∧ r (h * v) = h * r v * h⁻¹) ∧
      ∀ v ∈ V, v⁻¹ * r v ∈ H := by
  classical
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hL : TopologicalGroup.IsFiniteDimRealLieGroup (H × H) :=
    isFiniteDimRealLieGroup_prod (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
  let act : MulAction (H × H) G :=
    { smul := fun l g => l.1 * g * (l.2 : G)⁻¹
      one_smul := fun g => by
        change ((1 : H) : G) * g * ((1 : H) : G)⁻¹ = g
        simp
      mul_smul := fun l l' g => by
        change ((l.1 * l'.1 : H) : G) * g * ((l.2 * l'.2 : H) : G)⁻¹ =
          l.1 * (l'.1 * g * (l'.2 : G)⁻¹) * (l.2 : G)⁻¹
        simp only [Subgroup.coe_mul]
        group }
  have hact (h k : H) (g : G) : (h, k) • g = h * g * (k : G)⁻¹ := rfl
  have : ContinuousSMul (H × H) G := ⟨by
    change Continuous fun z : (H × H) × G => (z.1.1 : G) * z.2 * (z.1.2 : G)⁻¹
    fun_prop⟩
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hL (1 : G)
  obtain ⟨f, hf, -, -⟩ := hS.exists_retraction
  let V := saturation (H × H) S
  have hVo : IsOpen (V : Set G) := ((isSlice_iff hS.mem).1 hS).2.1
  have hfH (v : V) : (f v : G) ∈ H := by
    obtain ⟨l, hl⟩ := (f v).2
    rw [← hl]
    change (l.1 : G) * 1 * (l.2 : G)⁻¹ ∈ H
    exact H.mul_mem (H.mul_mem l.1.2 H.one_mem) (H.inv_mem l.2.2)
  let r : G → G := fun g => if h : g ∈ V then g * (f ⟨g, h⟩ : G)⁻¹ else 1
  have hr (g : G) (h : g ∈ V) : r g = g * (f ⟨g, h⟩ : G)⁻¹ := dite_eq_left h
  have hfl (h k : H) (v : G) (hv : v ∈ V) (hv' : (h : G) * v * (k : G)⁻¹ ∈ V) :
      (f ⟨(h : G) * v * (k : G)⁻¹, hv'⟩ : G) = h * (f ⟨v, hv⟩ : G) * (k : G)⁻¹ :=
    congrArg Subtype.val (hf (h, k) ⟨v, hv⟩)
  have hmem (h k : H) (v : G) (hv : v ∈ V) : (h : G) * v * (k : G)⁻¹ ∈ V :=
    V.smul_mem (h, k) hv
  refine ⟨V, r, hVo, subset_saturation S hS.mem, ?_, fun v hv h hh => ?_, fun v hv h hh => ?_,
    fun v hv => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : Continuous fun v : V => (v : G) * (f v : G)⁻¹ := by fun_prop
    exact h.congr fun v => (hr v v.2).symm
  · have h1 : (1 : G) * v * h⁻¹⁻¹ = v * h := by group
    have h2 := hmem 1 ⟨h⁻¹, H.inv_mem hh⟩ v hv
    have h3 := hfl 1 ⟨h⁻¹, H.inv_mem hh⟩ v hv h2
    simp only [Subgroup.coe_one, one_mul, inv_inv] at h2 h3
    refine ⟨h2, ?_⟩
    rw [hr _ h2, hr _ hv, h3]
    group
  · have h2 := hmem ⟨h, hh⟩ 1 v hv
    have h3 := hfl ⟨h, hh⟩ 1 v hv h2
    simp only [Subgroup.coe_one, inv_one, mul_one] at h2 h3
    refine ⟨h2, ?_⟩
    rw [hr _ h2, hr _ hv, h3]
    group
  · rw [hr _ hv, inv_mul_cancel_left]
    exact H.inv_mem (hfH _)

/-- **The diagonal section of `G/H`** for a closed subgroup `H` of a compact Lie group `G`: an
invariant function `u ≥ 0` on `G/H × G/H`, positive on the diagonal, and a continuous map
`s : {u > 0} → G` with `s(y, x) x = y` and `s(g y, g x) = g s(y, x) g⁻¹`. -/
theorem exists_diagonalSection_homogeneous (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ (u : C((G ⧸ H) × (G ⧸ H), ℝ)) (s : C({z : (G ⧸ H) × (G ⧸ H) // 0 < u z}, G)),
      (∀ z, 0 ≤ u z) ∧ (∀ b, 0 < u (b, b)) ∧ (∀ (g : G) a b, u (g • a, g • b) = u (a, b)) ∧
      (∀ z, s z • z.1.2 = z.1.1) ∧
      ∀ (g : G) a b (h : 0 < u (a, b)) (h' : 0 < u (g • a, g • b)),
        s ⟨(g • a, g • b), h'⟩ = g * s ⟨(a, b), h⟩ * g⁻¹ := by
  classical
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (H : Set G) := hH
  have : T2Space (G ⧸ H) := inferInstance
  obtain ⟨V, r, hVo, h1V, hrc, hrr, hrl, hrH⟩ := exists_conj_equivariant_section hG H hH
  let π : G × G → (G ⧸ H) × (G ⧸ H) := Prod.map QuotientGroup.mk QuotientGroup.mk
  have hπ : IsOpenQuotientMap π :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  -- the values of the section on representatives
  let s₀ : G × G → G := fun z => z.2 * r (z.2⁻¹ * z.1) * z.2⁻¹
  have hwd (z z' : G × G) (h : π z = π z') (hz : z.2⁻¹ * z.1 ∈ V) :
      z'.2⁻¹ * z'.1 ∈ V ∧ s₀ z' = s₀ z := by
    obtain ⟨a, b⟩ := z
    obtain ⟨a', b'⟩ := z'
    have ha : a⁻¹ * a' ∈ H := QuotientGroup.eq.1 (congrArg Prod.fst h)
    have hb : b⁻¹ * b' ∈ H := QuotientGroup.eq.1 (congrArg Prod.snd h)
    have h1 := hrr _ hz _ ha
    have h2 := hrl _ h1.1 _ (H.inv_mem hb)
    have h3 : (b⁻¹ * b')⁻¹ * (b⁻¹ * a * (a⁻¹ * a')) = b'⁻¹ * a' := by group
    simp only at h2
    rw [h3] at h2
    refine ⟨h2.1, ?_⟩
    change b' * r (b'⁻¹ * a') * b'⁻¹ = b * r (b⁻¹ * a) * b⁻¹
    rw [h2.2, h1.2]
    group
  let U : Set ((G ⧸ H) × (G ⧸ H)) := π '' {z | z.2⁻¹ * z.1 ∈ V}
  have hUo : IsOpen U := hπ.isOpenMap _ (hVo.preimage (by fun_prop))
  have hUi (g : G) (z : (G ⧸ H) × (G ⧸ H)) (hz : z ∈ U) : g • z ∈ U := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz
    refine ⟨(g * a, g * b), ?_, rfl⟩
    change (g * b)⁻¹ * (g * a) ∈ V
    rw [show (g * b)⁻¹ * (g * a) = b⁻¹ * a by group]
    exact hab
  have hUr (z : G × G) (hz : π z ∈ U) : z.2⁻¹ * z.1 ∈ V := by
    obtain ⟨z', hz', h⟩ := hz
    exact (hwd z' z h hz').1
  -- an invariant function which is `1` on the diagonal and vanishes outside `U`
  have hD : IsClosed (diagonal (G ⧸ H)) := isClosed_diagonal
  obtain ⟨w, hw0, hw1, hw⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hD
    (disjoint_left.2 fun z hz hd => hz (by
      obtain ⟨a, b⟩ := z
      obtain rfl : a = b := hd
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨(g, g), by simpa using h1V, rfl⟩))
  let u := invariantAverage G w
  have hu1 (b : G ⧸ H) : u (b, b) = 1 := by
    have : orbitFunction G w (b, b) = 1 := by
      ext g
      exact hw1 (show (g • b, g • b) ∈ diagonal _ from rfl)
    change haarIntegral G (orbitFunction G w (b, b)) = 1
    rw [this, haarIntegral_one]
  have huU (z : (G ⧸ H) × (G ⧸ H)) (hz : 0 < u z) : z ∈ U := by
    obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hz.ne'
    by_contra h
    refine hg (hw0 fun h' => h ?_)
    simpa using hUi g⁻¹ _ h'
  let D := {z : (G ⧸ H) × (G ⧸ H) // 0 < u z}
  let s : D → G := fun z => s₀ (surjInv hπ.surjective z.1)
  have hs (z : G × G) (hz : 0 < u (π z)) : s ⟨π z, hz⟩ = s₀ z := by
    have h : π (surjInv hπ.surjective (π z)) = π z := surjInv_eq hπ.surjective _
    refine (hwd z _ h.symm (hUr z (huU _ hz))).2
  have hsc : Continuous s := by
    have hq := hπ.isQuotientMap.restrictPreimage_isOpen
      (isOpen_lt continuous_const u.continuous : IsOpen {z | 0 < u z})
    refine hq.continuous_iff.2 ?_
    have h : Continuous fun z : π ⁻¹' {z | 0 < u z} => s₀ z.1 := by
      have h1 : Continuous fun z : π ⁻¹' {z | 0 < u z} => r (z.1.2⁻¹ * z.1.1) :=
        hrc.comp_continuous (by fun_prop) fun z => hUr z.1 (huU _ z.2)
      have h2 : Continuous fun z : π ⁻¹' {z | 0 < u z} => z.1.2 := by fun_prop
      exact (h2.mul h1).mul h2.inv
    exact h.congr fun z => (hs z.1 z.2).symm
  refine ⟨u, ⟨s, hsc⟩, invariantAverage_nonneg fun z => (hw z).1, fun b => (hu1 b).symm ▸ one_pos,
    fun g a b => invariantAverage_smul w g (a, b), fun z => ?_, fun g a b h h' => ?_⟩
  · obtain ⟨z, hz⟩ := z
    obtain ⟨⟨a, b⟩, rfl⟩ := hπ.surjective z
    change s _ • (b : G ⧸ H) = (a : G ⧸ H)
    rw [hs (a, b) hz]
    change ((b * r (b⁻¹ * a) * b⁻¹ * b : G) : G ⧸ H) = (a : G ⧸ H)
    refine (QuotientGroup.eq.2 ?_).symm
    have h1 := hrH _ (hUr (a, b) (huU _ hz))
    have h2 : (b⁻¹ * a)⁻¹ * r (b⁻¹ * a) = a⁻¹ * (b * r (b⁻¹ * a) * b⁻¹ * b) := by group
    rwa [← h2]
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    refine (hs (g * a, g * b) h').trans (Eq.trans ?_
      (congrArg (fun x => g * x * g⁻¹) (hs (a, b) h)).symm)
    change g * b * r ((g * b)⁻¹ * (g * a)) * (g * b)⁻¹ = g * (b * r (b⁻¹ * a) * b⁻¹) * g⁻¹
    rw [show (g * b)⁻¹ * (g * a) = b⁻¹ * a by group]
    group

/-- **Equivariant transport in `G/H`.** Let `G` be a compact Lie group and `H` a closed subgroup.
For every `G`-homotopy `φ : [0, 1] × X → G/H` there is a continuous map `γ : [0, 1] × X → G` with
`γ(0, x) = 1`, `φ(t, x) = γ(t, x) φ(0, x)` and `γ(t, g x) = g γ(t, x) g⁻¹`. The `G`-space `X` is
arbitrary. -/
theorem exists_transport_homogeneous (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) {X : Type*} [TopologicalSpace X] [MulAction G X]
    (φ : C(I × X, G ⧸ H)) (hφ : ∀ (g : G) t x, φ (t, g • x) = g • φ (t, x)) :
    ∃ γ : C(I × X, G), (∀ (g : G) t x, γ (t, g • x) = g * γ (t, x) * g⁻¹) ∧
      (∀ x, γ (0, x) = 1) ∧ ∀ t x, γ (t, x) • φ (0, x) = φ (t, x) := by
  have := hG.isTopologicalGroup
  obtain ⟨u, s, hu0, hu1, hui, hs, hse⟩ := exists_diagonalSection_homogeneous hG H hH
  exact exists_transport_of_diagonalSection u hu0 hu1 hui s hs hse φ hφ

/-- **`G`-maps into `G/H` are `G`-fibrations** (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).7), for a closed subgroup `H` of a compact Lie group `G` and test spaces in every
universe. -/
theorem isEquivariantFibration_of_homogeneous (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) {E : Type*} [TopologicalSpace E] [MulAction G E]
    [ContinuousSMul G E] (p : EquivariantMap G E (G ⧸ H)) :
    IsEquivariantFibration p := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨γ, hγe, hγ0, hγ⟩ := exists_transport_homogeneous hG H hH φ hφ
  refine ⟨⟨fun z => γ z • f z.2, by fun_prop⟩, fun g t x => ?_, fun z => ?_, fun x => ?_⟩
  · change γ (t, g • x) • f (g • x) = g • γ (t, x) • f x
    rw [hγe, f.map_smul, smul_smul, smul_smul, inv_mul_cancel_right]
  · change p (γ z • f z.2) = φ z
    rw [p.map_smul, ← h0]
    exact hγ z.1 z.2
  · change γ (0, x) • f x = f x
    rw [hγ0, one_smul]

end Homogeneous

end TopComb
