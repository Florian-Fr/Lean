module

public import TopComb.OddFunctionTubes.TubeLevel
public import TopComb.TransformationGroups.InvolutionOrder.OddPush

/-!
# Cutting a space along an odd function

Let `T` be an involution of a Hausdorff space `X`, `f` a function with `f ∘ T = -f`, `e` a tube as
in `TopComb.OddFunctionTubes.IsTubeOf`, and let `X` have a collar at infinity along which `f` is
constant (`TopComb.OddFunctionTubes.IsCollarOf`), with the level function `r` and the tube in `{r <
a}`. For small `δ > 0` let `g` be the invariant function `min(δ, -δ + (A + W) / 8)` on the tube,
extended by `δ`. The sets

* `low = {f < g, r < a + 3}` (`TopComb.OddFunctionTubes.IsTubeOf.low`),
* `part = {A + W < S} ∪ {r > a + 2}` (`TopComb.OddFunctionTubes.IsTubeOf.part`),
* `core = {f < -g, r < a + 4} ∪ {a + 3 < r < a + 4}` (`TopComb.OddFunctionTubes.IsTubeOf.core`)

are open, `X = low ∪ T(low) ∪ part`, and `core` is disjoint from `T(low)`. If `f` is a coordinate
function near its zeros outside of the zero section of the tube, then `low ∪ part` can be deformed
in itself into `core` (`TopComb.OddFunctionTubes.IsTubeOf.exists_homotopic_core`). The deformation
is the composition of a contraction in the tube, of a push of the zeros of `f` in the direction of
negative values, and of a movement along the collar.
-/

@[expose] public section

noncomputable section

open Set Filter Topology unitInterval

namespace TopComb.OddFunctionTubes

/-- **Collars at infinity** for an involution `T` and a function `f` with `f ∘ T = -f`: a proper
invariant function `r`, and a point `c x q` with `r = q` for each `x` with `r(x) ≥ a` and each
`q ≥ a`, with the same value of `f`. -/
structure IsCollarOf {X : Type*} [TopologicalSpace X] (T : X → X) (f r : X → ℝ) (a : ℝ)
    (c : X → ℝ → X) : Prop where
  continuous_invol : Continuous T
  invol : ∀ x, T (T x) = x
  continuous : Continuous f
  odd : ∀ x, f (T x) = -f x
  continuous_level : Continuous r
  level_invol : ∀ x, r (T x) = r x
  isCompact_le : ∀ q, IsCompact {x | r x ≤ q}
  continuousOn : ContinuousOn (fun p : X × ℝ => c p.1 p.2) {p | a ≤ r p.1 ∧ a ≤ p.2}
  apply_self : ∀ x, a ≤ r x → c x (r x) = x
  level_apply : ∀ x q, a ≤ r x → a ≤ q → r (c x q) = q
  value_apply : ∀ x q, a ≤ r x → a ≤ q → f (c x q) = f x

/-- **The movement along the collar**: a homotopy of the identity that preserves `f` and moves
the points with `r ≥ a + 1` to the level `m`. -/
theorem IsCollarOf.exists_movement {X : Type*} [TopologicalSpace X] {T : X → X} {f r : X → ℝ}
    {a : ℝ} {c : X → ℝ → X} (h : IsCollarOf T f r a c) {m : ℝ} (hm : a + 1 ≤ m) :
    ∃ (β : ℝ → ℝ) (B : C(X × I, X)), (∀ x, B (x, 0) = x) ∧ (∀ x t, r x ≤ a → B (x, t) = x) ∧
      (∀ x t, a ≤ r x → f (B (x, t)) = f x ∧ r (B (x, t)) = (1 - t) * r x + t * β (r x)) ∧
      (∀ q, a ≤ q → q ≤ m → q ≤ β q) ∧ (∀ q, a ≤ q → β q ≤ m) ∧ ∀ q, a + 1 ≤ q → β q = m := by
  classical
  let β : ℝ → ℝ := fun q => min m (q + (m - a - 1) * max 0 (q - a))
  have hβc : Continuous β := by fun_prop
  have hβ1 : ∀ q, a ≤ q → q ≤ m → q ≤ β q := fun q hq hqm => le_min hqm
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (le_max_left _ _)))
  have hβa : ∀ q, a ≤ q → a ≤ β q := fun q hq => le_min (by linarith)
    (hq.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (le_max_left _ _))))
  let q : X × I → ℝ := fun p => (1 - p.2) * r p.1 + p.2 * β (r p.1)
  have hr := h.continuous_level
  have hqc : Continuous q := by fun_prop
  have hqa : ∀ p : X × I, a ≤ r p.1 → a ≤ q p := fun p hp => by
    have h1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 p.2.2.2)
    have h2 := mul_le_mul_of_nonneg_left (hβa _ hp) p.2.2.1
    change a ≤ (1 - p.2) * r p.1 + p.2 * β (r p.1)
    linarith
  let B : X × I → X := fun p => if r p.1 ≤ a then p.1 else c p.1 (q p)
  have hBa : ∀ p : X × I, a ≤ r p.1 → B p = c p.1 (q p) := fun p hp => by
    by_cases h1 : r p.1 ≤ a
    · have h2 : r p.1 = a := h1.antisymm hp
      have h3 : q p = r p.1 := by
        change (1 - (p.2 : ℝ)) * r p.1 + p.2 * β (r p.1) = r p.1
        have h4 : β (r p.1) = r p.1 := by
          simp only [β, h2, sub_self, max_self, mul_zero, add_zero]
          exact min_eq_right (by linarith)
        rw [h4]
        ring
      rw [h3, h.apply_self _ hp]
      exact ite_eq_left h1
    · exact ite_eq_right h1
  have hB : Continuous B := by
    refine continuous_if_le (by fun_prop) continuous_const continuous_fst.continuousOn ?_
      fun p hp => ((hBa p hp.ge).symm.trans (ite_eq_left hp.le)).symm
    exact h.continuousOn.comp (continuous_fst.prodMk hqc).continuousOn fun p hp => ⟨hp, hqa p hp⟩
  refine ⟨β, ⟨B, hB⟩, fun x => ?_, fun x t hx => ite_eq_left hx, fun x t hx => ?_, hβ1,
    fun _ _ => min_le_left _ _, fun q hq => min_eq_left ?_⟩
  · by_cases hx : a ≤ r x
    · refine (hBa (x, 0) hx).trans ?_
      have h1 : q (x, 0) = r x := by simp [q]
      rw [h1, h.apply_self x hx]
    · exact ite_eq_left (not_le.1 hx).le
  · have h1 : (⟨B, hB⟩ : C(X × I, X)) (x, t) = c x (q (x, t)) := hBa (x, t) hx
    rw [h1]
    exact ⟨h.value_apply x _ hx (hqa (x, t) hx), h.level_apply x _ hx (hqa (x, t) hx)⟩
  · rw [max_eq_right (by linarith)]
    nlinarith

namespace IsTubeOf

section

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {T : X → X} {f r : X → ℝ}
  {A W : P → ℝ} {k : ℝ → P → P} {τ : P → P} {e : P → X} {S : ℝ}

/-- The function `min(δ, -δ + (A + W) / 8)` on the tube, extended by `δ`. -/
def threshold (h : IsTubeOf T f A W k τ e S) (δ : ℝ) (x : X) : ℝ := min δ (-δ + h.level x / 8)

/-- The set `{f < g, r < a + 3}`. -/
def low (h : IsTubeOf T f A W k τ e S) (r : X → ℝ) (a δ : ℝ) : Set X :=
  {x | f x < h.threshold δ x ∧ r x < a + 3}

/-- The set `{A + W < S} ∪ {r > a + 2}`. -/
def part (h : IsTubeOf T f A W k τ e S) (r : X → ℝ) (a : ℝ) : Set X :=
  {x | h.level x < S ∨ a + 2 < r x}

/-- The set `{f < -g, r < a + 4} ∪ {a + 3 < r < a + 4}`. -/
def core (h : IsTubeOf T f A W k τ e S) (r : X → ℝ) (a δ : ℝ) : Set X :=
  {x | (f x < -h.threshold δ x ∧ r x < a + 4) ∨ (a + 3 < r x ∧ r x < a + 4)}

variable (h : IsTubeOf T f A W k τ e S) {a δ : ℝ} {c : X → ℝ → X}

theorem continuous_threshold [T2Space X] : Continuous (h.threshold δ) := by
  have := h.continuous_level
  unfold threshold
  fun_prop

theorem isOpen_low [T2Space X] (hc : IsCollarOf T f r a c) : IsOpen (h.low r a δ) :=
  (isOpen_lt hc.continuous h.continuous_threshold).inter
    (isOpen_lt hc.continuous_level continuous_const)

theorem isOpen_part [T2Space X] (hc : IsCollarOf T f r a c) : IsOpen (h.part r a) :=
  (isOpen_lt h.continuous_level continuous_const).union
    (isOpen_lt continuous_const hc.continuous_level)

theorem isOpen_core [T2Space X] (hc : IsCollarOf T f r a c) : IsOpen (h.core r a δ) :=
  ((isOpen_lt hc.continuous h.continuous_threshold.neg).inter
    (isOpen_lt hc.continuous_level continuous_const)).union
      ((isOpen_lt continuous_const hc.continuous_level).inter
        (isOpen_lt hc.continuous_level continuous_const))

theorem threshold_invol (hT : ∀ x, T (T x) = x) (x : X) :
    h.threshold δ (T x) = h.threshold δ x := by rw [threshold, threshold, h.level_invol hT]

theorem mapsTo_part (hc : IsCollarOf T f r a c) : MapsTo T (h.part r a) (h.part r a) :=
  fun x hx => by
    change h.level (T x) < S ∨ a + 2 < r (T x)
    rwa [h.level_invol hc.invol, hc.level_invol]

/-- The set `{r > a + 4}` lies in `part`. -/
theorem fin_subset_part : {x | a + 4 < r x} ⊆ h.part r a := fun x hx => by
  have h1 : a + 4 < r x := hx
  exact .inr (by linarith)

/-- **The points with `g ≤ 0` lie in the tube**, near the zero section. -/
theorem level_le_of_threshold_nonpos (hδ : 0 < δ) {x : X} (hx : h.threshold δ x ≤ 0) :
    h.level x ≤ 8 * δ := by
  rcases min_le_iff.1 hx with h1 | h1
  · exact absurd h1 (not_le.2 hδ)
  · linarith

/-- Away from the zero section `g = δ`. -/
theorem threshold_eq {x : X} (hδ : 16 * δ ≤ h.level x) : h.threshold δ x = δ :=
  min_eq_left (by linarith)

/-- **The three sets cover the space.** -/
theorem cover (hc : IsCollarOf T f r a c) (hδ : 0 < δ) (hδS : 8 * δ < S) (x : X) :
    x ∈ h.low r a δ ∨ T x ∈ h.low r a δ ∨ x ∈ h.part r a := by
  by_cases h1 : r x < a + 3
  · by_cases h2 : f x < h.threshold δ x
    · exact .inl ⟨h2, h1⟩
    · by_cases h3 : f (T x) < h.threshold δ (T x)
      · exact .inr (.inl ⟨h3, by rwa [hc.level_invol]⟩)
      · rw [h.threshold_invol hc.invol, hc.odd] at h3
        have := h.level_le_of_threshold_nonpos hδ (x := x) (by linarith)
        exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inr (.inr (by linarith)))

/-- The set `core` is disjoint from `T(low)`. -/
theorem invol_notMem_low (hc : IsCollarOf T f r a c) {x : X} (hx : x ∈ h.core r a δ) :
    T x ∉ h.low r a δ := by
  rintro ⟨h1, h2⟩
  rw [h.threshold_invol hc.invol, hc.odd] at h1
  rw [hc.level_invol] at h2
  rcases hx with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith

theorem threshold_mono {x y : X} (hxy : h.level x ≤ h.level y) :
    h.threshold δ x ≤ h.threshold δ y := min_le_min le_rfl (by linarith)

theorem threshold_sub_le {x y : X} {d : ℝ} (hd : 0 ≤ d) (hxy : h.level y - d ≤ h.level x) :
    h.threshold δ y - d / 8 ≤ h.threshold δ x := by
  have h1 : h.threshold δ y ≤ δ := min_le_left _ _
  have h2 : h.threshold δ y ≤ -δ + h.level y / 8 := min_le_right _ _
  exact le_min (by linarith) (by linarith)

theorem threshold_le (x : X) : h.threshold δ x ≤ δ := min_le_left _ _

theorem threshold_le_level (x : X) : h.threshold δ x ≤ -δ + h.level x / 8 := min_le_right _ _

/-- The collar has the level `2 S`. -/
theorem level_of_le (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) {x : X} (hx : a ≤ r x) :
    h.level x = 2 * S := h.level_of_notMem fun ⟨p, hp, hpx⟩ => by
  have := hr p hp
  rw [hpx] at this
  linarith

end

/-- A homotopy of the identity of `X` that preserves the image of a map to `Q` gives a homotopy
of maps to `Q`. -/
theorem exists_homotopic_of_mem {X : Type*} [TopologicalSpace X] {Q : Set X} (φ : C(Q, Q))
    (F : C(X × I, X)) (h0 : ∀ x, F (x, 0) = x) (hm : ∀ (x : Q) t, F (φ x, t) ∈ Q) :
    ∃ ψ : C(Q, Q), φ.Homotopic ψ ∧ ∀ x, (ψ x : X) = F (φ x, 1) :=
  ⟨⟨fun x => ⟨F (φ x, 1), hm x 1⟩, by fun_prop⟩, ⟨{
    toFun := fun p => ⟨F (φ p.2, p.1), hm p.2 p.1⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (h0 _)
    map_one_left := fun _ => rfl }⟩, fun _ => rfl⟩

section Deformation

variable {X : Type} {P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {T : X → X}
  {f r : X → ℝ} {A W : P → ℝ} {k : ℝ → P → P} {τ : P → P} {e : P → X} {S : ℝ}
  {a : ℝ} {c : X → ℝ → X}

/-- **The contraction in the tube** decreases `f - g` and preserves the level sets. -/
theorem exists_contraction_low (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) :
    ∃ K : C(X × I, X), (∀ x, K (x, 0) = x) ∧
      (∀ x t, ∃ d, 0 ≤ d ∧ f (K (x, t)) = f x - d / 4 ∧ h.level (K (x, t)) ≤ h.level x ∧
        h.level x - d ≤ h.level (K (x, t)) ∧ (K (x, t) = x ∨ r (K (x, t)) < a ∧ r x < a)) ∧
      (∀ x, h.level x < S → r (K (x, 1)) < a ∧ f (K (x, 1)) = -h.level (K (x, 1)) / 4) ∧
      ∀ x t δ, 0 ≤ δ → S ≤ h.level x → f x ≤ δ → S / 2 - 2 * δ ≤ h.level (K (x, t)) := by
  obtain ⟨K, h1, h2, h3, h4⟩ := h.exists_contraction
  have hS := h.pos
  have key : ∀ p, A p + W p < 4 * S → ∀ t : I, ∃ d, 0 ≤ d ∧ d ≤ W p ∧
      f (K (e p, t)) = f (e p) - d / 4 ∧ r (K (e p, t)) < a ∧
        h.level (K (e p, t)) = min (A p + W p - d) (2 * S) := fun p hp t => by
    obtain ⟨s, hs0, hs1, hs⟩ := h3 p hp t
    have h5 := h.contract_mem hp hs0 hs1
    have h6 := h.snd_nonneg p
    refine ⟨W p - (1 - s) ^ 2 * W p, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hs0 h6, mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) h6]
    · nlinarith [mul_nonneg (sq_nonneg (1 - s)) h6]
    · rw [hs, h.apply_eq _ h5, h.apply_eq _ hp, h.fst_contract, h.snd_contract]
      ring
    · rw [hs]
      exact hr _ h5
    · rw [hs, h.level_apply h5, h.fst_contract, h.snd_contract]
      congr 1
      ring
  refine ⟨K, h1, fun x t => ?_, fun x hx => ?_, fun x t δ hδ hx hf => ?_⟩
  · by_cases hx : x ∈ e '' {p | A p + W p < 4 * S}
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨d, hd, -, h5, h6, h7⟩ := key p hp t
      refine ⟨d, hd, h5, ?_, ?_, .inr ⟨h6, hr p hp⟩⟩
      · rw [h7, h.level_apply hp]
        exact min_le_min (by linarith) le_rfl
      · rw [h7, h.level_apply hp]
        exact le_min (by linarith [min_le_left (A p + W p) (2 * S)])
          (by linarith [min_le_right (A p + W p) (2 * S)])
    · have h5 := h2 x t (h.level_of_notMem hx)
      exact ⟨0, le_rfl, by rw [h5]; ring, by rw [h5], by rw [h5]; linarith, .inl h5⟩
  · obtain ⟨p, hp, rfl, h5⟩ := h.exists_of_level_lt (x := x) (by linarith)
    have h6 : A (k 1 p) + W (k 1 p) = A p := by
      rw [h.fst_contract, h.snd_contract]
      ring
    have h7 : A (k 1 p) + W (k 1 p) < 2 * S := by linarith [h.snd_nonneg p]
    rw [h4 p (by linarith), h.apply_eq _ (by linarith), h.level_apply (by linarith),
      min_eq_left h7.le]
    refine ⟨hr _ (by linarith), ?_⟩
    rw [h6, h.fst_contract, h.snd_contract]
    ring
  · by_cases hx' : x ∈ e '' {p | A p + W p < 4 * S}
    · obtain ⟨p, hp, rfl⟩ := hx'
      obtain ⟨d, hd, hd', -, -, h7⟩ := key p hp t
      rw [h.level_apply hp] at hx
      rw [h.apply_eq p hp] at hf
      rw [h7]
      have h8 := hx.trans (min_le_left _ _)
      exact le_min (by linarith) (by linarith)
    · rw [h2 x t (h.level_of_notMem hx'), h.level_of_notMem hx']
      linarith

/-- **Pushing the zeros of `f` away from the zero section**: the push does not move the points with
`A + W ≤ S / 8` or `r ≥ a + 2`, and for small `δ` it moves the points with `f ≤ δ` and `A + W ≥ S /
4` to points with `f < -δ` or `r > a + 1`. -/
theorem exists_push_low (h : IsTubeOf T f A W k τ e S) (hc : IsCollarOf T f r a c)
    (hf : ∀ x, f x = 0 → 0 < h.level x →
      HasFlatChart (fun p : X × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (x, 0)) :
    ∃ (Q : C(X × I, X)) (δ₀ : ℝ), 0 < δ₀ ∧ 128 * δ₀ ≤ S ∧ (∀ x, Q (x, 0) = x) ∧
      (∀ x t, Q (x, t) = x ∨ S / 8 < h.level x ∧ r x < a + 2 ∧
        S / 8 < h.level (Q (x, t)) ∧ r (Q (x, t)) < a + 2 ∧ f (Q (x, t)) ≤ f x) ∧
      ∀ x δ, δ ≤ δ₀ → S / 4 ≤ h.level x → f x ≤ δ → r (Q (x, 1)) ≤ a + 1 →
        f (Q (x, 1)) < -δ := by
  have hS := h.pos
  let O : Set X := {x | S / 8 < h.level x ∧ r x < a + 2}
  have hO : IsOpen O := (isOpen_lt continuous_const h.continuous_level).inter
    (isOpen_lt hc.continuous_level continuous_const)
  have hC : IsCompact {x | r x ≤ a + 1 ∧ S / 4 ≤ h.level x} :=
    (hc.isCompact_le (a + 1)).inter_right (isClosed_le continuous_const h.continuous_level)
  obtain ⟨Q, hQ, hQC⟩ := exists_isPush_real hc.continuous (t := -1) (by simp) hO hC
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx h0 => hf x h0 (by linarith [hx.2]))
  have hQf : ∀ x t, f (Q (x, t)) ≤ f x ∧ (f (Q (x, t)) = f x → Q (x, t) = x) := fun x t => by
    obtain ⟨s, hs, h1, h2⟩ := hQ.exists_eq x t
    have h3 : f (Q (x, t)) = f x - s := by
      have : (f (Q (x, t)) : ℂ) = ((f x - s : ℝ) : ℂ) := by rw [h1]; push_cast; simp; ring
      exact_mod_cast this
    exact ⟨by linarith, fun h4 => h2 (by linarith)⟩
  have hQO : ∀ x t, Q (x, t) = x ∨ x ∈ O ∧ Q (x, t) ∈ O := fun x t => by
    by_cases hx : x ∈ O
    · exact .inr ⟨hx, hQ.mem x t hx⟩
    · exact .inl (hQ.eq_self x t hx)
  let D : Set X := {x | S / 4 ≤ h.level x ∧ r (Q (x, 1)) ≤ a + 1}
  have hQ1 : Continuous fun x => Q (x, 1) := by fun_prop
  have hD : IsCompact D := by
    refine (hc.isCompact_le (a + 2)).of_isClosed_subset
      ((isClosed_le continuous_const h.continuous_level).inter
        (isClosed_le (hc.continuous_level.comp hQ1) continuous_const)) fun x hx => ?_
    change r x ≤ a + 2
    rcases hQO x 1 with h1 | h1
    · have := hx.2
      rw [h1] at this
      linarith
    · exact h1.1.2.le
  let φ : X → ℝ := fun x => max (f x) (-f (Q (x, 1)))
  have hφc : Continuous φ := hc.continuous.max (hc.continuous.comp hQ1).neg
  have hφ : ∀ x ∈ D, 0 < φ x := fun x hx => by
    by_contra! h1
    have h2 : f x ≤ 0 := (le_max_left _ _).trans h1
    have h3 : -f (Q (x, 1)) ≤ 0 := (le_max_right _ _).trans h1
    have h4 := (hQf x 1).1
    have h5 := (hQf x 1).2 (by linarith)
    have h6 := hx.2
    rw [h5] at h6 h3
    obtain ⟨s, hs, h7⟩ := hQC x ⟨h6, hx.1⟩ (by exact_mod_cast (show f x = 0 by linarith))
    have h8 : f x = -s := by
      rw [h5] at h7
      have : (f x : ℂ) = ((-s : ℝ) : ℂ) := by rw [h7]; simp
      exact_mod_cast this
    linarith
  obtain ⟨m, hm, hmD⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ D, m ≤ φ x := by
    rcases D.eq_empty_or_nonempty with h1 | h1
    · exact ⟨1, one_pos, by simp [h1]⟩
    · obtain ⟨x, hx, h2⟩ := hD.exists_isMinOn h1 hφc.continuousOn
      exact ⟨φ x, hφ x hx, fun y hy => h2 hy⟩
  refine ⟨Q, min (m / 2) (S / 128), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (m / 2) (S / 128)], hQ.zero, fun x t => ?_,
    fun x δ hδ hx hfx hrx => ?_⟩
  · exact (hQO x t).imp_right fun h1 => ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2, (hQf x t).1⟩
  · have h1 := hδ.trans (min_le_left _ _)
    rcases le_max_iff.1 (hmD x ⟨hx, hrx⟩) with h2 | h2 <;> linarith

/-- **The deformation into `core`.** Let `f` be a coordinate function near its zeros outside of the
zero section of the tube, and let the tube lie in `{r < a}`. For small `δ > 0` the identity of
`low ∪ part` is homotopic, in `low ∪ part`, to a map with values in `core`. -/
theorem exists_homotopic_core (h : IsTubeOf T f A W k τ e S) (hc : IsCollarOf T f r a c)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a)
    (hf : ∀ x, f x = 0 → 0 < h.level x →
      HasFlatChart (fun p : X × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (x, 0)) :
    ∃ δ₀, 0 < δ₀ ∧ 128 * δ₀ ≤ S ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ ψ : C(↥(h.low r a δ ∪ h.part r a), ↥(h.low r a δ ∪ h.part r a)),
        (ContinuousMap.id _).Homotopic ψ ∧ ∀ x, (ψ x : X) ∈ h.core r a δ := by
  have hS := h.pos
  obtain ⟨K, hK0, hK, hKS, hKl⟩ := h.exists_contraction_low hr
  obtain ⟨Q, δ₀, hδ₀, hδS, hQ0, hQ, hQδ⟩ := h.exists_push_low hc hf
  obtain ⟨β, B, hB0, hBa, hB, hβ1, hβm, hβe⟩ := hc.exists_movement (m := a + 7 / 2) (by linarith)
  refine ⟨δ₀, hδ₀, hδS, fun δ hδ hδ' => ?_⟩
  have hfar : ∀ x, S / 8 < h.level x → h.threshold δ x = δ := fun x hx =>
    h.threshold_eq (by linarith)
  have hcol : ∀ x, a ≤ r x → h.threshold δ x = δ := fun x hx =>
    hfar x (by rw [h.level_of_le hr hx]; linarith)
  -- the contraction in the tube
  obtain ⟨φ₁, hφ₁, h₁⟩ := exists_homotopic_of_mem (Q := h.low r a δ ∪ h.part r a) (.id _) K hK0
    (fun x t => by
      change K ((x : X), t) ∈ _
      obtain ⟨d, hd, h1, h2, h3, h4⟩ := hK x t
      rcases x.2 with ⟨h5, h6⟩ | h5 | h5
      · refine .inl ⟨?_, ?_⟩
        · linarith [h.threshold_sub_le (δ := δ) hd h3]
        · rcases h4 with h4 | h4
          · rwa [h4]
          · linarith [h4.1]
      · exact .inr (.inl (h2.trans_lt h5))
      · rcases h4 with h4 | h4
        · exact .inr (.inr (by rwa [h4]))
        · linarith [h4.2])
  have h₁' : ∀ x, (φ₁ x : X) = K (x, 1) := h₁
  -- the points of the image are of three kinds
  have key : ∀ x, (r (φ₁ x) < a ∧ f (φ₁ x) = -h.level (φ₁ x) / 4) ∨
      (S / 4 ≤ h.level (φ₁ x) ∧ f (φ₁ x) < δ) ∨ a + 2 < r (φ₁ x) := fun x => by
    rw [h₁']
    by_cases h5 : h.level (x : X) < S
    · exact .inl (hKS x h5)
    · obtain ⟨d, hd, h1, h2, h3, h4⟩ := hK x 1
      rcases x.2 with ⟨h6, h7⟩ | h6 | h6
      · have h8 : f x < δ := h6.trans_le (h.threshold_le _)
        exact .inr (.inl ⟨by linarith [hKl x 1 δ hδ.le (not_lt.1 h5) h8.le], by linarith⟩)
      · exact absurd h6 h5
      · rcases h4 with h4 | h4
        · exact .inr (.inr (by rwa [h4]))
        · linarith [h4.2]
  -- the push
  obtain ⟨φ₂, hφ₂, h₂⟩ := exists_homotopic_of_mem φ₁ Q hQ0 (fun x t => by
    rcases hQ (φ₁ x) t with h1 | ⟨h1, h2, h3, h4, h5⟩
    · rw [h1]
      exact (φ₁ x).2
    · refine .inl ⟨?_, by linarith⟩
      rw [hfar _ h3]
      rcases key x with h6 | h6 | h6
      · linarith [h6.2, h.level_nonneg (φ₁ x : X)]
      · linarith [h6.2]
      · linarith)
  have key₂ : ∀ x, f (φ₂ x) < -h.threshold δ (φ₂ x) ∨ a + 1 < r (φ₂ x) := fun x => by
    rw [h₂]
    rcases key x with h6 | h6 | h6
    · refine .inl ?_
      have h7 := h.threshold_le_level (δ := δ) (φ₁ x : X)
      have h7' := h.level_nonneg (φ₁ x : X)
      rcases hQ (φ₁ x) 1 with h1 | ⟨h1, h2, h3, h4, h5⟩
      · rw [h1]
        linarith [h6.2]
      · rw [hfar _ h3]
        rw [hfar _ h1] at h7
        linarith [h6.2]
    · by_cases h7 : r (Q (φ₁ x, 1)) ≤ a + 1
      · refine .inl ?_
        linarith [hQδ _ δ hδ' h6.1 h6.2.le h7, h.threshold_le (δ := δ) (Q (φ₁ x, 1))]
      · exact .inr (not_le.1 h7)
    · refine .inr ?_
      rcases hQ (φ₁ x) 1 with h1 | h1
      · rw [h1]
        linarith
      · linarith [h1.2.1]
  -- the movement along the collar
  have hBr : ∀ x (t : I), a ≤ r x → a ≤ r (B (x, t)) := fun x t hx => by
    rw [(hB x t hx).2]
    have h1 : a ≤ β (r x) := by
      by_cases h2 : r x ≤ a + 7 / 2
      · exact hx.trans (hβ1 _ hx h2)
      · rw [hβe _ (by linarith)]
        linarith
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 t.2.2), mul_le_mul_of_nonneg_left h1 t.2.1]
  obtain ⟨φ₃, hφ₃, h₃⟩ := exists_homotopic_of_mem φ₂ B hB0 (fun x t => by
    rcases le_total (r (φ₂ x)) a with h1 | h1
    · rw [hBa _ _ h1]
      exact (φ₂ x).2
    · obtain ⟨h2, h3⟩ := hB (φ₂ x) t h1
      have h4 := hBr _ t h1
      rcases (φ₂ x).2 with ⟨h5, h6⟩ | h5 | h5
      · by_cases h7 : r (B (φ₂ x, t)) < a + 3
        · refine .inl ⟨?_, h7⟩
          rw [hcol _ h4, h2]
          rwa [hcol _ h1] at h5
        · exact .inr (.inr (by linarith))
      · rw [h.level_of_le hr h1] at h5
        linarith
      · refine .inr (.inr ?_)
        rw [h3, hβe _ (by linarith)]
        rcases t.2.2.lt_or_eq with h6 | h6
        · linarith [mul_pos (sub_pos.2 h6) (sub_pos.2 h5), t.2.1]
        · rw [h6]
          linarith)
  refine ⟨φ₃, (hφ₁.trans hφ₂).trans hφ₃, fun x => ?_⟩
  rw [h₃]
  rcases le_total (r (φ₂ x)) a with h1 | h1
  · rw [hBa _ _ h1]
    exact .inl ⟨(key₂ x).resolve_right (by linarith), by linarith⟩
  · obtain ⟨h2, h3⟩ := hB (φ₂ x) 1 h1
    rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at h3
    rcases key₂ x with h4 | h4
    · refine .inl ⟨?_, by linarith [hβm _ h1]⟩
      rw [hcol _ (hBr _ 1 h1), h2]
      rwa [hcol _ h1] at h4
    · rw [hβe _ h4.le] at h3
      exact .inr ⟨by linarith, by linarith⟩

end Deformation

section Tube

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {T : X → X} {f r : X → ℝ}
  {A W : P → ℝ} {k : ℝ → P → P} {τ : P → P} {e : P → X} {S a δ : ℝ}

/-- **The set** `low` **in the tube** `{A + W < 2 S}`, by inequalities for `A` and `W`. -/
theorem apply_mem_low_iff (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) {p : P} (hp : A p + W p < 2 * S) :
    e p ∈ h.low r a δ ↔ W p < A p + 4 * δ ∧ W p + 8 * δ < 3 * A p := by
  have h1 : A p + W p < 4 * S := by linarith [h.pos]
  have h2 : r (e p) < a + 3 := by linarith [hr p h1]
  change f (e p) < min δ (-δ + h.level (e p) / 8) ∧ r (e p) < a + 3 ↔ _
  rw [and_iff_left h2, lt_min_iff, h.level_apply h1, min_eq_left hp.le, h.apply_eq p h1]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- The points of `low` in the tube have `A > 0`. -/
theorem fst_pos_of_mem_low (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) (hδ : 0 < δ) {p : P} (hp : A p + W p < 2 * S)
    (hpl : e p ∈ h.low r a δ) : 0 < A p := by
  linarith [((h.apply_mem_low_iff hr hp).1 hpl).2, h.snd_nonneg p]

/-- The set `low` contains with a point of the tube each point with the same or a larger `A` and
the same or a smaller `W`. -/
theorem mem_low_of_le (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) {p q : P} (hp : A p + W p < 2 * S)
    (hq : A q + W q < 2 * S) (hA : A p ≤ A q) (hW : W q ≤ W p) (hpl : e p ∈ h.low r a δ) :
    e q ∈ h.low r a δ := by
  rw [h.apply_mem_low_iff hr hp] at hpl
  rw [h.apply_mem_low_iff hr hq]
  constructor <;> linarith [hpl.1, hpl.2]

/-- The set `low` contains the points of the tube with `W = 0` and `A > 8 δ / 3`. -/
theorem mem_low_of_snd_eq_zero (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) (hδ : 0 < δ) {p : P} (hp : A p < 2 * S)
    (hW : W p = 0) (hA : 8 * δ < 3 * A p) : e p ∈ h.low r a δ := by
  rw [h.apply_mem_low_iff hr (by linarith), hW]
  constructor <;> linarith

/-- The points of the tube with `A + W < 2 S` lie in `part` if and only if `A + W < S`. -/
theorem apply_mem_part_iff (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) {p : P} (hp : A p + W p < 2 * S) :
    e p ∈ h.part r a ↔ A p + W p < S := by
  have h1 : A p + W p < 4 * S := by linarith [h.pos]
  change h.level (e p) < S ∨ a + 2 < r (e p) ↔ _
  rw [h.level_apply h1, min_eq_left hp.le]
  exact or_iff_left (by linarith [hr p h1])

/-- **The set** `low` **in the collar** `{r ≥ a}`: the points with `f < δ` and `r < a + 3`. -/
theorem mem_low_iff_of_le (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) (hδ : 8 * δ ≤ S) {x : X} (hx : a ≤ r x) :
    x ∈ h.low r a δ ↔ f x < δ ∧ r x < a + 3 := by
  change f x < h.threshold δ x ∧ _ ↔ _
  rw [h.threshold_eq (by rw [h.level_of_le hr hx]; linarith)]

/-- The first piece of `part` is the image of `{A + W < S}`. -/
theorem setOf_level_lt (h : IsTubeOf T f A W k τ e S) :
    {x | h.level x < S} = e '' {p | A p + W p < S} := by
  have hS := h.pos
  ext x
  constructor
  · intro (hx : h.level x < S)
    obtain ⟨p, -, hpx, h1⟩ := h.exists_of_level_lt (x := x) (by linarith)
    exact ⟨p, h1.symm.trans_lt hx, hpx⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 : A p + W p < S := hp
    change h.level (e p) < S
    rw [h.level_apply (by linarith)]
    exact (min_le_left _ _).trans_lt h1

/-- The two pieces `{A + W < S}` and `{r > a + 2}` of `part` are disjoint. -/
theorem disjoint_part (h : IsTubeOf T f A W k τ e S)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a) :
    Disjoint {x | h.level x < S} {x | a + 2 < r x} :=
  Set.disjoint_left.2 fun x (hx : h.level x < S) (hx' : a + 2 < r x) => by
    rw [h.level_of_le hr (by linarith)] at hx
    linarith [h.pos]

end Tube

end IsTubeOf

end TopComb.OddFunctionTubes
