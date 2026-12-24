module

public import TopComb.TransformationGroups.EquivariantFibration.Shrinkable
public import TopComb.TransformationGroups.InvariantPartitions
public import Mathlib.Topology.Homotopy.Basic

/-!
# Equivariant fibre homotopy equivalences are recognized locally

Let `p : E → B` and `p' : E' → B` be `G`-maps and `f : E → E'` a `G`-map over `B`. It is a
**`G`-fibre homotopy equivalence** if it has a homotopy inverse in the category of `G`-spaces over
`B` (`TopComb.IsEquivariantFiberHomotopyEquiv`).

**Theorem** (A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. 78 (1963),
Theorem 3.3; T. tom Dieck, *Transformation Groups*, Exercise I.(7.5).9). If the restrictions of `f`
over the members of a numerable covering of `B` by `G`-subsets are `G`-fibre homotopy equivalences,
so is `f`. This is `TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity`, for an arbitrary
group and invariant partitions of unity, and
`TopComb.isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace`, for a compact group
and arbitrary partitions of unity.

## The argument

Let `W` be the space of pairs `(x, w)` of a point `x ∈ E` and a path `w` in the fibre of `p'`
through `f(x)` with `w(0) = f(x)`, and `q : W → E'`, `(x, w) ↦ w(1)`. Then `f` is a `G`-fibre
homotopy equivalence exactly when `q` is shrinkable
(`TopComb.isEquivariantFiberHomotopyEquiv_iff_shrinkable`), and shrinkable maps are recognized
locally (`TopComb.isEquivariantlyShrinkable_of_partitionOfUnity`).
-/

@[expose] public section

open Set Topology unitInterval Function

namespace TopComb

/-! ### Homotopies over the base -/

section Over

variable {G : Type*} [Group G] {X Y E E' B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace E'] [MulAction G X] [MulAction G Y] [MulAction G E]
  [MulAction G E']

/-- Two `G`-maps `f₀, f₁ : X → E` are **`G`-homotopic over `B`**, for `p : E → B` and `b : X → B`,
if there is a homotopy from `f₀` to `f₁` through `G`-maps `h : X → E` with `p h = b`. -/
def EquivariantHomotopicOver (p : E → B) (b : X → B) (f₀ f₁ : EquivariantMap G X E) : Prop :=
  ContinuousMap.HomotopicWith f₀.toContinuousMap f₁.toContinuousMap fun h =>
    (∀ (g : G) x, h (g • x) = g • h x) ∧ ∀ x, p (h x) = b x

/-- A `G`-homotopy over `B` is a map `H : [0, 1] × X → E`, equivariant and over `B` for all
times. -/
theorem equivariantHomotopicOver_iff {p : E → B} {b : X → B} {f₀ f₁ : EquivariantMap G X E} :
    EquivariantHomotopicOver p b f₀ f₁ ↔ ∃ H : C(I × X, E),
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ t x, p (H (t, x)) = b x) ∧
        (∀ x, H (0, x) = f₀ x) ∧ ∀ x, H (1, x) = f₁ x := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap, fun g t x => (H.prop' t).1 g x, fun t x => (H.prop' t).2 x,
      H.map_zero_left, H.map_one_left⟩
  · rintro ⟨H, he, hb, h0, h1⟩
    exact ⟨⟨⟨H, h0, h1⟩, fun t => ⟨fun g x => he g t x, fun x => hb t x⟩⟩⟩

namespace EquivariantHomotopicOver

variable {p : E → B} {b : X → B} {f₀ f₁ f₂ : EquivariantMap G X E}

/-- Homotopies over `B` can be reversed. -/
protected theorem symm (h : EquivariantHomotopicOver p b f₀ f₁) :
    EquivariantHomotopicOver p b f₁ f₀ :=
  ContinuousMap.HomotopicWith.symm h

/-- Homotopies over `B` can be composed. -/
protected theorem trans (h : EquivariantHomotopicOver p b f₀ f₁)
    (h' : EquivariantHomotopicOver p b f₁ f₂) : EquivariantHomotopicOver p b f₀ f₂ :=
  ContinuousMap.HomotopicWith.trans h h'

/-- A homotopy over `B` followed by a `G`-map over `B`. -/
theorem comp_left (h : EquivariantHomotopicOver p b f₀ f₁) {p' : E' → B}
    (u : EquivariantMap G E E') (hu : ∀ e, p' (u e) = p e) :
    EquivariantHomotopicOver p' b (u.comp f₀) (u.comp f₁) := by
  obtain ⟨H, he, hb, h0, h1⟩ := equivariantHomotopicOver_iff.1 h
  exact equivariantHomotopicOver_iff.2 ⟨u.toContinuousMap.comp H,
    fun g t x => (congrArg u (he g t x)).trans (u.map_smul g _),
    fun t x => (hu _).trans (hb t x), fun x => congrArg u (h0 x), fun x => congrArg u (h1 x)⟩

/-- A homotopy over `B` preceded by a `G`-map over `B`. -/
theorem comp_right (h : EquivariantHomotopicOver p b f₀ f₁) {c : Y → B}
    (u : EquivariantMap G Y X) (hu : ∀ y, b (u y) = c y) :
    EquivariantHomotopicOver p c (f₀.comp u) (f₁.comp u) := by
  obtain ⟨H, he, hb, h0, h1⟩ := equivariantHomotopicOver_iff.1 h
  exact equivariantHomotopicOver_iff.2 ⟨⟨fun z => H (z.1, u z.2), by fun_prop⟩,
    fun g t y => (congrArg (fun x => H (t, x)) (u.map_smul g y)).trans (he g t _),
    fun t y => (hb t _).trans (hu y), fun y => h0 _, fun y => h1 _⟩

end EquivariantHomotopicOver

end Over

/-! ### Fibre homotopy equivalences -/

section Equivalence

variable {G : Type*} [Group G] {E E' B : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [MulAction G E] [MulAction G E'] [MulAction G B]

/-- A `G`-map `f : E → E'` over `B`, for `G`-maps `p : E → B` and `p' : E' → B`, is a **`G`-fibre
homotopy equivalence** if there is a `G`-map `k : E' → E` over `B` such that `k f` and `f k` are
homotopic to the identities through `G`-maps over `B`. -/
def IsEquivariantFiberHomotopyEquiv (p : EquivariantMap G E B) (p' : EquivariantMap G E' B)
    (f : EquivariantMap G E E') : Prop :=
  (∀ x, p' (f x) = p x) ∧ ∃ k : EquivariantMap G E' E, (∀ y, p (k y) = p' y) ∧
    EquivariantHomotopicOver p p (k.comp f) (EquivariantMap.id G E) ∧
      EquivariantHomotopicOver p' p' (f.comp k) (EquivariantMap.id G E')

/-- The restriction `p⁻¹(V) → p'⁻¹(V)` of a `G`-map `f : E → E'` over `B` to the parts over a
`G`-subset `V` of `B`. -/
def equivariantRestrictOver {p : EquivariantMap G E B} {p' : EquivariantMap G E' B}
    (f : EquivariantMap G E E') (hf : ∀ x, p' (f x) = p x) (V : SubMulAction G B) :
    EquivariantMap G (equivariantPreimage p V) (equivariantPreimage p' V) :=
  ⟨⟨fun x => ⟨f x, by rw [mem_equivariantPreimage, hf]; exact x.2⟩, by fun_prop⟩,
    fun g x => Subtype.ext (f.map_smul g x)⟩

/-- The value of the restriction of `f` over `V`. -/
@[simp]
theorem coe_equivariantRestrictOver {p : EquivariantMap G E B}
    {p' : EquivariantMap G E' B} (f : EquivariantMap G E E') (hf : ∀ x, p' (f x) = p x)
    (V : SubMulAction G B) (x : equivariantPreimage p V) :
    (equivariantRestrictOver f hf V x : E') = f x :=
  rfl

variable [ContinuousConstSMul G E']

/-- The space of pairs `(x, w)` of a point `x ∈ E` and a path `w` in the fibre of `p'` over `p(x)`
with `w(0) = f(x)`, as a `G`-invariant subset of `E × C([0, 1], E')`. -/
def fiberPathSub (p : EquivariantMap G E B) (p' : EquivariantMap G E' B)
    (f : EquivariantMap G E E') : SubMulAction G (E × C(I, E')) where
  carrier := {z | z.2 0 = f z.1 ∧ ∀ t, p' (z.2 t) = p z.1}
  smul_mem' g z hz := by
    refine ⟨?_, fun t => ?_⟩
    · change g • z.2 0 = f (g • z.1)
      rw [f.map_smul, hz.1]
    · change p' (g • z.2 t) = p (g • z.1)
      rw [p'.map_smul, p.map_smul, hz.2]

/-- Membership in the space of pairs `(x, w)`. -/
theorem mem_fiberPathSub {p : EquivariantMap G E B} {p' : EquivariantMap G E' B}
    {f : EquivariantMap G E E'} {z : E × C(I, E')} :
    z ∈ fiberPathSub p p' f ↔ z.2 0 = f z.1 ∧ ∀ t, p' (z.2 t) = p z.1 :=
  Iff.rfl

/-- The end point map `(x, w) ↦ w(1)`. -/
def fiberPathEnd (p : EquivariantMap G E B) (p' : EquivariantMap G E' B)
    (f : EquivariantMap G E E') : EquivariantMap G (fiberPathSub p p' f) E' :=
  ⟨⟨fun z => z.1.2 1, by fun_prop⟩, fun _ _ => rfl⟩

/-- The value of the end point map. -/
theorem fiberPathEnd_apply {p : EquivariantMap G E B} {p' : EquivariantMap G E' B}
    {f : EquivariantMap G E E'} (z : fiberPathSub p p' f) : fiberPathEnd p p' f z = z.1.2 1 :=
  rfl

/-- If the end point map of `f` is shrinkable, `f` is a `G`-fibre homotopy equivalence. -/
theorem isEquivariantFiberHomotopyEquiv_of_shrinkable {p : EquivariantMap G E B}
    {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'} (hf : ∀ x, p' (f x) = p x)
    (h : IsEquivariantlyShrinkable (fiberPathEnd p p' f)) :
    IsEquivariantFiberHomotopyEquiv p p' f := by
  obtain ⟨s, H, hs, hHe, hHq, hH0, hH1⟩ := h
  have hs1 (y : E') : (s y).1.2 1 = y := hs y
  have hsp (y : E') : p (s y).1.1 = p' y := by rw [← (s y).2.2 1, hs1]
  -- the pair of `x` and the constant path
  let i : C(E, fiberPathSub p p' f) :=
    ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl, fun _ => hf x⟩, by
      refine (continuous_id.prodMk ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : E × I => f z.1
        fun_prop)⟩
  have hi (g : G) (x : E) : i (g • x) = g • i x :=
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => f.map_smul g x))
  refine ⟨hf, ⟨⟨fun y => (s y).1.1, by fun_prop⟩, fun g y => ?_⟩, hsp, ?_, ?_⟩
  · change (s (g • y)).1.1 = _
    rw [s.map_smul]
    rfl
  · refine (equivariantHomotopicOver_iff.2 ⟨⟨fun z => (H (z.1, i z.2)).1.1, by fun_prop⟩,
      fun g t x => ?_, fun t x => ?_, fun x => ?_, fun x => ?_⟩).symm
    · change (H (t, i (g • x))).1.1 = _
      rw [hi, hHe]
      rfl
    · change p (H (t, i x)).1.1 = p x
      rw [← (H (t, i x)).2.2 1]
      exact (congrArg p' (hHq t (i x))).trans (hf x)
    · change (H (0, i x)).1.1 = x
      rw [hH0]
      rfl
    · change (H (1, i x)).1.1 = _
      rw [hH1]
      rfl
  · refine equivariantHomotopicOver_iff.2 ⟨⟨fun z => (s z.2).1.2 z.1, by fun_prop⟩,
      fun g t y => ?_, fun t y => ?_, fun y => (s y).2.1, hs1⟩
    · change (s (g • y)).1.2 t = _
      rw [s.map_smul]
      rfl
    · exact ((s y).2.2 t).trans (hsp y)

/-- The end point map of a `G`-fibre homotopy equivalence is shrinkable. The homotopy inverse and
the homotopy `f k ≃ id` define a section `s`, and `s q` is homotopic to the identity over `B` by a
homotopy `K`. The homotopy `K`, followed by the reverse of `s q K`, runs in `E'` along a path and
back; continuing the paths `w` along the way back gives a homotopy over `E'`. -/
theorem IsEquivariantFiberHomotopyEquiv.shrinkable {p : EquivariantMap G E B}
    {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'}
    (h : IsEquivariantFiberHomotopyEquiv p p' f) :
    IsEquivariantlyShrinkable (fiberPathEnd p p' f) := by
  classical
  obtain ⟨hf, k, hk, hkf, hfk⟩ := h
  obtain ⟨F, hFe, hFb, hF0, hF1⟩ := equivariantHomotopicOver_iff.1 hfk
  let q := fiberPathEnd p p' f
  let b : fiberPathSub p p' f → B := fun z => p z.1.1
  have hqb (z : fiberPathSub p p' f) : p' (q z) = b z := z.2.2 1
  -- the first component, and the pair of a point and the constant path
  let r : EquivariantMap G (fiberPathSub p p' f) E :=
    ⟨⟨fun z => z.1.1, by fun_prop⟩, fun _ _ => rfl⟩
  let i : EquivariantMap G E (fiberPathSub p p' f) :=
    ⟨⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl, fun _ => hf x⟩, by
      refine (continuous_id.prodMk ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : E × I => f z.1
        fun_prop)⟩, fun g x =>
      Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => f.map_smul g x))⟩
  -- the section
  let s : EquivariantMap G E' (fiberPathSub p p' f) :=
    ⟨⟨fun y => ⟨(k y, ⟨fun t => F (t, y), by fun_prop⟩), hF0 y, fun t =>
      (hFb t y).trans (hk y).symm⟩, by
      refine (k.continuous.prodMk ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : E' × I => F (z.2, z.1)
        fun_prop)⟩, fun g y =>
      Subtype.ext (Prod.ext (k.map_smul g y) (ContinuousMap.ext fun t => hFe g t y))⟩
  have hsq (y : E') : q (s y) = y := hF1 y
  -- `s q` is homotopic to the identity over `B`
  have h1 : EquivariantHomotopicOver b b (EquivariantMap.id G _) (i.comp r) := by
    refine equivariantHomotopicOver_iff.2 ⟨⟨fun z => ⟨(z.2.1.1, ⟨fun t => z.2.1.2 (σ z.1 * t),
      by fun_prop⟩), ?_, fun t => z.2.2.2 _⟩, ?_⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun z => ?_,
      fun z => ?_⟩
    · change z.2.1.2 (σ z.1 * 0) = _
      rw [mul_zero]
      exact z.2.2.1
    · refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : (I × fiberPathSub p p' f) × I => z.1.2.1.2 (σ z.1.1 * z.2)
        fun_prop)
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change z.1.2 (σ 0 * t) = z.1.2 t
      rw [symm_zero, one_mul]
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change z.1.2 (σ 1 * t) = f z.1.1
      rw [symm_one, zero_mul]
      exact z.2.1
  have h2 : EquivariantHomotopicOver b b (i.comp r) (i.comp ((k.comp f).comp r)) :=
    (hkf.symm.comp_right r fun _ => rfl).comp_left i fun _ => rfl
  have h3 : EquivariantHomotopicOver b b (i.comp ((k.comp f).comp r)) (i.comp (k.comp q)) := by
    refine equivariantHomotopicOver_iff.2 ⟨⟨fun z => i (k (z.2.1.2 z.1)), by fun_prop⟩,
      fun g t z => ?_, fun t z => ?_, fun z => ?_, fun z => rfl⟩
    · change i (k (g • z.1.2 t)) = _
      rw [k.map_smul, i.map_smul]
      rfl
    · exact (hk _).trans (z.2.2 t)
    · exact congrArg (fun y => i (k y)) z.2.1
  have h4 : EquivariantHomotopicOver b b (i.comp (k.comp q)) (s.comp q) := by
    refine equivariantHomotopicOver_iff.2 ⟨⟨fun z => ⟨(k (q z.2), ⟨fun t => F (z.1 * t, q z.2),
      by fun_prop⟩), ?_, fun t => (hFb _ _).trans (hk _).symm⟩, ?_⟩, fun g t z => ?_,
      fun t z => (hk _).trans (hqb z), fun z => ?_, fun z => ?_⟩
    · change F (z.1 * 0, q z.2) = _
      rw [mul_zero]
      exact hF0 _
    · refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : (I × fiberPathSub p p' f) × I => F (z.1.1 * z.2, q z.1.2)
        fun_prop)
    · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
      · change k (q (g • z)) = g • k (q z)
        rw [q.map_smul, k.map_smul]
      · change F (t * u, q (g • z)) = g • F (t * u, q z)
        rw [q.map_smul, hFe]
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change F (0 * t, q z) = f (k (q z))
      rw [zero_mul]
      exact hF0 _
    · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
      change F (1 * t, q z) = F (t, q z)
      rw [one_mul]
  obtain ⟨K, hKe, hKb, hK0, hK1⟩ :=
    equivariantHomotopicOver_iff.1 (((h1.trans h2).trans h3).trans h4)
  have hK0' (z : fiberPathSub p p' f) : K (0, z) = z := hK0 z
  have hK1' (z : fiberPathSub p p' f) : K (1, z) = s (q z) := hK1 z
  -- the homotopy `K` followed by the reverse of `s q K`
  let c : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hc0 : c 0 = 0 := projIcc_left zero_le_one
  have hc1 : c 1 = 1 := projIcc_right zero_le_one
  have hcc (t : I) : c t = t := projIcc_val zero_le_one t
  let Γ₀ : I × fiberPathSub p p' f → fiberPathSub p p' f := fun z =>
    if (z.1 : ℝ) ≤ 1 / 2 then K (c (2 * z.1), z.2) else s (q (K (c (2 - 2 * z.1), z.2)))
  have hΓc : Continuous Γ₀ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, hc1, hK1',
      hsq]
  let Γ : C(I × fiberPathSub p p' f, fiberPathSub p p' f) := ⟨Γ₀, hΓc⟩
  -- the time in the homotopy `q K` which is reached by `q Γ`
  let m : C(I, I) := ⟨fun t => c (min (2 * t) (2 - 2 * t)), by fun_prop⟩
  have hm0 : m 0 = 0 := by
    change c (min (2 * ((0 : I) : ℝ)) (2 - 2 * ((0 : I) : ℝ))) = 0
    rw [Icc.coe_zero, mul_zero, sub_zero, min_eq_left zero_le_two, hc0]
  have hm1 : m 1 = 0 := by
    change c (min (2 * ((1 : I) : ℝ)) (2 - 2 * ((1 : I) : ℝ))) = 0
    rw [Icc.coe_one, mul_one, sub_self, min_eq_right zero_le_two, hc0]
  have hΓq (t : I) (z : fiberPathSub p p' f) : q (Γ (t, z)) = q (K (m t, z)) := by
    change q (if (t : ℝ) ≤ 1 / 2 then K (c (2 * t), z) else s (q (K (c (2 - 2 * t), z)))) =
      q (K (c (min (2 * t) (2 - 2 * t)), z))
    split_ifs with ht
    · rw [min_eq_left (by linarith)]
    · rw [hsq, min_eq_right (by linarith)]
  have hΓe (g : G) (t : I) (z : fiberPathSub p p' f) : Γ (t, g • z) = g • Γ (t, z) := by
    change (if (t : ℝ) ≤ 1 / 2 then K (c (2 * t), g • z) else s (q (K (c (2 - 2 * t), g • z)))) =
      g • if (t : ℝ) ≤ 1 / 2 then K (c (2 * t), z) else s (q (K (c (2 - 2 * t), z)))
    split_ifs with ht
    · exact hKe g _ z
    · rw [hKe, q.map_smul, s.map_smul]
  have hΓ0 (z : fiberPathSub p p' f) : Γ (0, z) = z := by
    refine (ite_eq_left (by simp)).trans ?_
    change K (c (2 * ((0 : I) : ℝ)), z) = z
    rw [Icc.coe_zero, mul_zero, hc0, hK0']
  have hΓ1 (z : fiberPathSub p p' f) : Γ (1, z) = s (q z) := by
    refine (ite_eq_right (by norm_num)).trans ?_
    change s (q (K (c (2 - 2 * ((1 : I) : ℝ)), z))) = _
    rw [Icc.coe_one, mul_one, sub_self, hc0, hK0']
  have hΓb (t : I) (z : fiberPathSub p p' f) : p (Γ (t, z)).1.1 = b z :=
    (hqb (Γ (t, z))).symm.trans ((congrArg p' (hΓq t z)).trans ((hqb _).trans (hKb _ z)))
  -- continue the paths along the way back
  let P : (I × fiberPathSub p p' f) × I → E' := fun z =>
    if (z.2 : ℝ) * (1 + m z.1.1) ≤ 1 then (Γ z.1).1.2 (c (z.2 * (1 + m z.1.1)))
    else q (K (c (1 + m z.1.1 - z.2 * (1 + m z.1.1)), z.1.2))
  have hPc : Continuous P := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [hz, hc1, add_sub_cancel_left, hcc]
    exact hΓq z.1.1 z.1.2
  have hP0 (z : I × fiberPathSub p p' f) : P (z, 0) = f (Γ z).1.1 := by
    refine (ite_eq_left (by simp)).trans ?_
    change (Γ z).1.2 (c (((0 : I) : ℝ) * _)) = _
    rw [Icc.coe_zero, zero_mul, hc0]
    exact (Γ z).2.1
  have hPb (z : I × fiberPathSub p p' f) (t : I) : p' (P (z, t)) = p (Γ z).1.1 := by
    change p' (if (t : ℝ) * (1 + m z.1) ≤ 1 then _ else _) = _
    split_ifs
    · exact (Γ z).2.2 _
    · exact (hqb _).trans ((hKb _ _).trans (hΓb z.1 z.2).symm)
  have hP1 (t : I) (z : fiberPathSub p p' f) : P ((t, z), 1) = q z := by
    change (if ((1 : I) : ℝ) * (1 + m t) ≤ 1 then (Γ (t, z)).1.2 (c (((1 : I) : ℝ) * (1 + m t)))
      else q (K (c (1 + m t - ((1 : I) : ℝ) * (1 + m t)), z))) = q z
    rw [Icc.coe_one, one_mul, sub_self, hc0, hK0']
    split_ifs with ht
    · have hm : m t = 0 := le_antisymm (show (m t : ℝ) ≤ 0 by linarith) unitInterval.nonneg'
      rw [hm, Icc.coe_zero, add_zero, hc1]
      change q (Γ (t, z)) = q z
      rw [hΓq, hm, hK0']
    · rfl
  have hPm (t : I) (ht : m t = 0) (z : fiberPathSub p p' f) (u : I) :
      P ((t, z), u) = (Γ (t, z)).1.2 u := by
    have h1 : (u : ℝ) * (1 + m t) = u := by rw [ht, Icc.coe_zero, add_zero, mul_one]
    change (if (u : ℝ) * (1 + m t) ≤ 1 then (Γ (t, z)).1.2 (c (u * (1 + m t))) else _) = _
    rw [h1, hcc]
    exact ite_eq_left u.2.2
  let T : C(I × fiberPathSub p p' f, fiberPathSub p p' f) :=
    ⟨fun z => ⟨((Γ z).1.1, ⟨fun t => P (z, t), by fun_prop⟩), hP0 z, hPb z⟩, by
      refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ hPc⟩
  refine ⟨s, T, hsq, fun g t z => ?_, hP1, fun z => ?_, fun z => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
    · change (Γ (t, g • z)).1.1 = _
      rw [hΓe]
      rfl
    · change (if (u : ℝ) * (1 + m t) ≤ 1 then (Γ (t, g • z)).1.2 (c (u * (1 + m t)))
        else q (K (c (1 + m t - u * (1 + m t)), g • z))) =
          g • if (u : ℝ) * (1 + m t) ≤ 1 then (Γ (t, z)).1.2 (c (u * (1 + m t)))
            else q (K (c (1 + m t - u * (1 + m t)), z))
      split_ifs
      · rw [hΓe]
        rfl
      · rw [hKe, q.map_smul]
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
    · change (Γ (0, z)).1.1 = _
      rw [hΓ0]
    · refine (hPm 0 hm0 z u).trans ?_
      rw [hΓ0]
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u => ?_))
    · change (Γ (1, z)).1.1 = _
      rw [hΓ1]
    · refine (hPm 1 hm1 z u).trans ?_
      rw [hΓ1]

/-- **Fibre homotopy equivalences and shrinkable maps.** A `G`-map `f : E → E'` over `B` is a
`G`-fibre homotopy equivalence exactly when the end point map `(x, w) ↦ w(1)` on the space of pairs
of a point `x ∈ E` and a path `w` in a fibre of `E' → B` with `w(0) = f(x)` is shrinkable. -/
theorem isEquivariantFiberHomotopyEquiv_iff_shrinkable {p : EquivariantMap G E B}
    {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'} (hf : ∀ x, p' (f x) = p x) :
    IsEquivariantFiberHomotopyEquiv p p' f ↔
      IsEquivariantlyShrinkable (fiberPathEnd p p' f) :=
  ⟨fun h => h.shrinkable, isEquivariantFiberHomotopyEquiv_of_shrinkable hf⟩

/-- If the end point map of the restriction of `f` over a `G`-subset `V` of `B` is shrinkable, the
end point map of `f` is shrinkable over the part of `E'` over `V`. -/
theorem shrinksOver_fiberPathEnd {p : EquivariantMap G E B} {p' : EquivariantMap G E' B}
    {f : EquivariantMap G E E'} (hf : ∀ x, p' (f x) = p x) (V : SubMulAction G B)
    (h : IsEquivariantlyShrinkable (fiberPathEnd (p.restrictPreimage V) (p'.restrictPreimage V)
      (equivariantRestrictOver f hf V))) :
    ShrinksOver (fiberPathEnd p p' f) (equivariantPreimage p' V) := by
  obtain ⟨s, H, hs, hHe, hHq, hH0, hH1⟩ := h
  -- pairs over `V` are pairs for the restriction of `f`
  let β : EquivariantMap G (fiberPathSub (p.restrictPreimage V) (p'.restrictPreimage V)
      (equivariantRestrictOver f hf V)) (fiberPathSub p p' f) :=
    ⟨⟨fun z => ⟨(z.1.1, ⟨fun t => (z.1.2 t : E'), by fun_prop⟩), congrArg Subtype.val z.2.1,
      fun t => congrArg Subtype.val (z.2.2 t)⟩, by
      refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun z : fiberPathSub (p.restrictPreimage V) (p'.restrictPreimage V)
          (equivariantRestrictOver f hf V) × I => (z.1.1.2 z.2 : E')
        fun_prop)⟩, fun _ _ => rfl⟩
  have hV (z : equivariantPreimage (fiberPathEnd p p' f) (equivariantPreimage p' V)) :
      p z.1.1.1 ∈ V := by
    rw [← z.1.2.2 1]
    exact z.2
  have hV' (z : equivariantPreimage (fiberPathEnd p p' f) (equivariantPreimage p' V)) (t : I) :
      p' (z.1.1.2 t) ∈ V := by
    rw [z.1.2.2 t]
    exact hV z
  let α : C(equivariantPreimage (fiberPathEnd p p' f) (equivariantPreimage p' V),
      fiberPathSub (p.restrictPreimage V) (p'.restrictPreimage V)
        (equivariantRestrictOver f hf V)) :=
    ⟨fun z => ⟨(⟨z.1.1.1, hV z⟩, ⟨fun t => ⟨z.1.1.2 t, hV' z t⟩, by fun_prop⟩),
      Subtype.ext z.1.2.1, fun t => Subtype.ext (z.1.2.2 t)⟩, by
      refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      exact ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk (by
        change Continuous fun z : equivariantPreimage (fiberPathEnd p p' f)
          (equivariantPreimage p' V) × I => z.1.1.1.2 z.2
        fun_prop) _)⟩
  refine ⟨β.comp s, ⟨fun z => β (H (z.1, α z.2)), by fun_prop⟩,
    fun y => congrArg Subtype.val (hs y), fun g t z => ?_,
    fun t z => congrArg Subtype.val (hHq t (α z)), fun z => ?_, fun z => ?_⟩
  · exact (congrArg β (hHe g t (α z))).trans (β.map_smul g _)
  · exact congrArg β (hH0 (α z))
  · exact congrArg β (hH1 (α z))

/-- **Dold's theorem on fibre homotopy equivalences, equivariantly** (tom Dieck, *Transformation
Groups*, Exercise I.(7.5).9, for every group `G`). Let `f : E → E'` be a `G`-map over `B`, `(V_j)` a
family of `G`-subsets of `B` and `(ρ_j)` a locally finite partition of unity on `B` by
`G`-invariant functions with `{ρ_j ≠ 0} ⊆ V_j`. If each restriction `p⁻¹(V_j) → p'⁻¹(V_j)` of `f`
is a `G`-fibre homotopy equivalence over `V_j`, then `f` is a `G`-fibre homotopy equivalence. -/
theorem isEquivariantFiberHomotopyEquiv_of_partitionOfUnity {ι : Type*} {p : EquivariantMap G E B}
    {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'} (hf : ∀ x, p' (f x) = p x)
    (V : ι → SubMulAction G B) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i (g : G) b, ρ i (g • b) = ρ i b) (hρV : ∀ i, support (ρ i) ⊆ V i)
    (h : ∀ i, IsEquivariantFiberHomotopyEquiv (p.restrictPreimage (V i))
      (p'.restrictPreimage (V i)) (equivariantRestrictOver f hf (V i))) :
    IsEquivariantFiberHomotopyEquiv p p' f := by
  let π : PartitionOfUnity ι E' :=
    { toFun := fun i => (ρ i).comp p'.toContinuousMap
      locallyFinite' := ρ.locallyFinite.preimage_continuous p'.continuous
      nonneg' := fun i y => ρ.nonneg i (p' y)
      sum_eq_one' := fun y _ => ρ.sum_eq_one (mem_univ (p' y))
      sum_le_one' := fun y => ρ.sum_le_one (p' y) }
  refine isEquivariantFiberHomotopyEquiv_of_shrinkable hf
    (isEquivariantlyShrinkable_of_partitionOfUnity (fun i => equivariantPreimage p' (V i)) π
      (fun i g y => ?_) (fun i y hy => hρV i hy)
      fun i => shrinksOver_fiberPathEnd hf (V i) (h i).shrinkable)
  change ρ i (p' (g • y)) = ρ i (p' y)
  rw [p'.map_smul, hρ]

/-- **Dold's theorem on fibre homotopy equivalences for a compact group** (tom Dieck,
*Transformation Groups*, Exercise I.(7.5).9). Let `G` be a compact group, `f : E → E'` a `G`-map
over `B` and `(V_j)` a numerable covering of `B` by `G`-subsets: there is a locally finite
partition of unity `(ρ_j)` with `{ρ_j ≠ 0} ⊆ V_j`. If each restriction `p⁻¹(V_j) → p'⁻¹(V_j)` of
`f` is a `G`-fibre homotopy equivalence over `V_j`, then `f` is a `G`-fibre homotopy
equivalence. -/
theorem isEquivariantFiberHomotopyEquiv_of_partitionOfUnity_of_compactSpace [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G B] {ι : Type*}
    {p : EquivariantMap G E B} {p' : EquivariantMap G E' B} {f : EquivariantMap G E E'}
    (hf : ∀ x, p' (f x) = p x) (V : ι → SubMulAction G B) (ρ : PartitionOfUnity ι B)
    (hρV : ∀ i, support (ρ i) ⊆ V i)
    (h : ∀ i, IsEquivariantFiberHomotopyEquiv (p.restrictPreimage (V i))
      (p'.restrictPreimage (V i)) (equivariantRestrictOver f hf (V i))) :
    IsEquivariantFiberHomotopyEquiv p p' f := by
  refine isEquivariantFiberHomotopyEquiv_of_partitionOfUnity hf V
    (averagePartitionOfUnity (G := G) ρ)
    (fun i g b => invariantAverage_smul _ g b) (fun i b hb => ?_) h
  obtain ⟨g, hg⟩ := exists_ne_zero_of_invariantAverage_ne_zero hb
  simpa using (V i).smul_mem g⁻¹ (hρV i hg)

end Equivalence

end TopComb
