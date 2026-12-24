module

public import TopComb.Cech.AbelianTorsors
public import TopComb.Manifold.TopologicalSurface.PointWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Normed.Module.Connected
public import TopComb.TransformationGroups.CodimensionTwo

@[expose] public section

/-!
# Principal bundles from functions to the circle with singularities

Let `W : U → S¹` be a map on an open subset `U` of `M` and let `a₀` be an element of the abelian
group `A`. The logarithms of `W` form a principal `ℤ`-bundle over `U`, and `1 ↦ a₀` turns it into a
principal `A`-bundle. This file constructs these bundles, extends them over `M` where they are
trivial near the complement of `U`, and computes them for branched functions.

* `TopComb.Cech.exists_isTorsorData_of_localSections`: principal bundles from local sections.
* `TopComb.Cech.IsLogSection`: the local sections of the bundle of `W`.
* `TopComb.Cech.exists_isTorsorData_isLogSection`: the bundle over `M`.
* `TopComb.Cech.exists_log_of_rotation`, `TopComb.Cech.natAbs_eq_one_of_isWindingAt`: a function on
  `ℂ - 0` which is invariant under the rotations of order `k` and comes from a function that winds
  once around the branch point has a logarithm on the universal cover which changes by `± 2 π`
  along the rotation by `2 π / k`.
* `TopComb.Cech.exists_isLogSection_of_branched`: for `k a₀ = 0` the bundle of such a function is
  trivial near the branch points.
-/

noncomputable section

open Set Filter Topology

namespace TopComb.Cech

/-! ### Extension of principal bundles -/

section Extension

variable {A : Type*} [AddCommGroup A] {X : Type*} [TopologicalSpace X]

/-- **Principal bundles from local sections off a small closed set.** Let `U ⊆ X` be a set whose
complement does not locally separate `X`. A family of functions `m x`, defined near `x` on `U`,
with locally constant differences on `U` defines a principal bundle over `X`. -/
theorem exists_isTorsorData_of_localSections {U : Set X}
    (hloc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ U))
    (m : X → X → A) (N : X → Set X) (hN : ∀ x, IsOpen (N x)) (hxN : ∀ x, x ∈ N x)
    (hm : ∀ x y, ∀ z ∈ N x ∩ N y ∩ U, ∀ᶠ z' in 𝓝 z, m x z' - m y z' = m x z - m y z) :
    ∃ t : X → X → A, IsTorsorData univ t ∧ ∀ x, ∀ y ∈ N x ∩ U, t x y = m x y - m y y := by
  classical
  have key : ∀ x y, ∃ (c : A) (V : Set X), y ∈ N x → IsOpen V ∧ y ∈ V ∧ V ⊆ N x ∩ N y ∧
      ∀ z ∈ V ∩ U, m x z - m y z = c := fun x y => by
    by_cases hy : y ∈ N x
    · obtain ⟨V, hV, hyV, hVN, hVc⟩ := hloc y (N x ∩ N y)
        (((hN x).inter (hN y)).mem_nhds ⟨hy, hxN y⟩)
      obtain ⟨z₀, hz₀⟩ := hVc.nonempty
      refine ⟨m x z₀ - m y z₀, V, fun _ => ⟨hV, hyV, hVN, fun z hz => ?_⟩⟩
      let _ : TopologicalSpace A := ⊥
      have : DiscreteTopology A := ⟨rfl⟩
      refine hVc.isPreconnected.constant (f := fun z => m x z - m y z) (fun z' hz' => ?_) hz hz₀
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, nhds_discrete A, tendsto_pure]
      exact hm x y z' ⟨hVN hz'.1, hz'.2⟩
    · exact ⟨0, ∅, fun h => absurd h hy⟩
  choose c V hcV using key
  have hself : ∀ x, c x x = 0 := fun x => by
    obtain ⟨hV, hxV, -, hc⟩ := hcV x x (hxN x)
    obtain ⟨W, -, -, hWV, hWc⟩ := hloc x _ (hV.mem_nhds hxV)
    obtain ⟨z, hz⟩ := hWc.nonempty
    rw [← hc z ⟨hWV hz.1, hz.2⟩, sub_self]
  refine ⟨c, fun x _ => ?_, fun x y hy => ?_⟩
  · filter_upwards [(hN x).mem_nhds (hxN x)] with y hy
    obtain ⟨hV, hyV, hVN, hc⟩ := hcV x y hy
    filter_upwards [hV.mem_nhds hyV] with z hz
    obtain ⟨hV₁, hzV₁, -, hc₁⟩ := hcV x z (hVN hz).1
    obtain ⟨hV₂, hzV₂, -, hc₂⟩ := hcV y z (hVN hz).2
    obtain ⟨W, -, -, hWV, hWc⟩ := hloc z _ (inter_mem (hV.mem_nhds hz)
      (inter_mem (hV₁.mem_nhds hzV₁) (hV₂.mem_nhds hzV₂)))
    obtain ⟨p, hp⟩ := hWc.nonempty
    rw [hself, ← hc p ⟨(hWV hp.1).1, hp.2⟩, ← hc₁ p ⟨(hWV hp.1).2.1, hp.2⟩,
      ← hc₂ p ⟨(hWV hp.1).2.2, hp.2⟩]
    abel
  · obtain ⟨-, hyV, -, hc⟩ := hcV x y hy.1
    exact (hc y ⟨hyV, hy.2⟩).symm

end Extension

/-! ### Logarithms -/

section Log

variable {A : Type*} [AddCommGroup A] (a₀ : A)

/-- The multiple `n • a₀` for a real number `r = 2 π n`. -/
def turns (r : ℝ) : A := round (r / (2 * Real.pi)) • a₀

theorem turns_int_mul (n : ℤ) : turns a₀ (n * (2 * Real.pi)) = n • a₀ := by
  rw [turns, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast]

@[simp]
theorem turns_zero : turns a₀ 0 = 0 := by simpa using turns_int_mul a₀ 0

theorem turns_add {r s : ℝ} (hr : Circle.exp r = 1) (hs : Circle.exp s = 1) :
    turns a₀ (r + s) = turns a₀ r + turns a₀ s := by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 hr
  obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 hs
  rw [← add_mul, ← Int.cast_add, turns_int_mul, turns_int_mul, turns_int_mul, add_zsmul]

variable {M : Type*} [TopologicalSpace M]

/-- A real function that is continuous at `z`, with values in `2 π ℤ` near `z`, is constant near
`z`. -/
theorem eventually_eq_of_exp_eq_one {f : M → ℝ} {z : M} (hf : ContinuousAt f z)
    (h : ∀ᶠ y in 𝓝 z, Circle.exp (f y) = 1) : ∀ᶠ y in 𝓝 z, f y = f z := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h.self_of_nhds
  filter_upwards [h, hf (Metric.ball_mem_nhds _ Real.two_pi_pos)] with y hy hy'
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hy
  have h1 : |f y - f z| < 2 * Real.pi := by simpa [Real.dist_eq] using hy'
  rw [hm, hn, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos, ← Int.cast_sub, ← Int.cast_abs] at h1
  have h2 : |m - n| < 1 := by
    have := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h1
    exact_mod_cast this
  rw [hm, hn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]

variable (W : M → Circle) (l : M → ℝ)

/-- **Sections of the bundle of logarithms**: `m` is, near `z` and up to a constant, the
number of turns between a continuous logarithm of `W` and the logarithm `l`. -/
def IsLogSection (m : M → A) (z : M) : Prop :=
  ∃ L : M → ℝ, ContinuousAt L z ∧ (∀ᶠ y in 𝓝 z, Circle.exp (L y) = W y) ∧
    ∀ᶠ y in 𝓝 z, m y - turns a₀ (L y - l y) = m z - turns a₀ (L z - l z)

variable {a₀ W l}

/-- The number of turns between two continuous logarithms is locally constant. -/
theorem eventually_turns_sub_eq (hl : ∀ y, Circle.exp (l y) = W y) {L L' : M → ℝ} {z : M}
    (hL : ContinuousAt L z) (hL' : ContinuousAt L' z) (h : ∀ᶠ y in 𝓝 z, Circle.exp (L y) = W y)
    (h' : ∀ᶠ y in 𝓝 z, Circle.exp (L' y) = W y) : ∀ᶠ y in 𝓝 z,
      turns a₀ (L y - l y) - turns a₀ (L' y - l y) =
        turns a₀ (L z - l z) - turns a₀ (L' z - l z) := by
  have h1 : ∀ᶠ y in 𝓝 z, turns a₀ (L y - l y) - turns a₀ (L' y - l y) =
      turns a₀ (L y - L' y) := by
    filter_upwards [h, h'] with y hy hy'
    rw [sub_eq_iff_eq_add, ← turns_add, sub_add_sub_cancel]
    · rw [Circle.exp_sub, hy, hy', div_self']
    · rw [Circle.exp_sub, hy', hl, div_self']
  have h2 := eventually_eq_of_exp_eq_one (hL.sub hL') (by
    filter_upwards [h, h'] with y hy hy'
    rw [Pi.sub_apply, Circle.exp_sub, hy, hy', div_self'])
  filter_upwards [h1, h2] with y hy hy'
  rw [hy, h1.self_of_nhds]
  exact congrArg _ hy'

theorem IsLogSection.eventually_sub_eq (hl : ∀ y, Circle.exp (l y) = W y) {m m' : M → A} {z : M}
    (h : IsLogSection a₀ W l m z) (h' : IsLogSection a₀ W l m' z) :
    ∀ᶠ y in 𝓝 z, m y - m' y = m z - m' z := by
  obtain ⟨L, hL, hLW, hm⟩ := h
  obtain ⟨L', hL', hLW', hm'⟩ := h'
  filter_upwards [hm, hm', eventually_turns_sub_eq (a₀ := a₀) hl hL hL' hLW hLW'] with y h1 h2 h3
  rw [sub_eq_iff_eq_add] at h1 h2 h3
  rw [h1, h2, h3]
  abel

/-- Near a point of continuity of `W` there is a section of the bundle of logarithms. -/
theorem exists_isLogSection (hl : ∀ y, Circle.exp (l y) = W y) {U : Set M} (hU : IsOpen U)
    (hW : ContinuousOn W U) {x : M} (hx : x ∈ U) : ∃ (m : M → A) (N : Set M), IsOpen N ∧ x ∈ N ∧
      m x = 0 ∧ ∀ z ∈ N, IsLogSection a₀ W l m z := by
  let D : M → ℂ := fun z => ((W z / W x : Circle) : ℂ)
  have hD : ContinuousOn D U := by fun_prop
  let L : M → ℝ := fun z => l x + (D z).arg
  have hLW : ∀ z, Circle.exp (L z) = W z := fun z => by
    rw [Circle.exp_add, Circle.exp_arg, hl, mul_div_cancel]
  refine ⟨fun z => turns a₀ (L z - l z), U ∩ D ⁻¹' Complex.slitPlane,
    hD.isOpen_inter_preimage hU Complex.isOpen_slitPlane, ⟨hx, by simp [D]⟩, by simp [L, D],
    fun z hz => ⟨L, ?_, .of_forall hLW, .of_forall fun y => ?_⟩⟩
  · exact continuousAt_const.add ((Complex.continuousAt_arg hz.2).comp
      (hD.continuousAt (hU.mem_nhds hz.1)))
  · rw [sub_self, sub_self]

/-- **The principal bundle of logarithms of a function with singularities.** Let `W : M → S¹` be
continuous on an open set `U` whose complement does not locally separate `M`, and let the bundle
of the logarithms of `W`, with `a₀ ∈ A` for the full turn, have sections near every point off `U`.
Then it extends to `M`. -/
theorem exists_isTorsorData_isLogSection (hl : ∀ y, Circle.exp (l y) = W y) {U : Set M}
    (hU : IsOpen U)
    (hloc : ∀ x, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ U))
    (hW : ContinuousOn W U)
    (hs : ∀ x ∉ U, ∃ (m : M → A) (N : Set M), IsOpen N ∧ x ∈ N ∧
      ∀ z ∈ N ∩ U, IsLogSection a₀ W l m z) :
    ∃ t : M → M → A, IsTorsorData univ t ∧ ∀ x ∈ U, IsLogSection a₀ W l (t x) x := by
  have h1 : ∀ x, ∃ (m : M → A) (N : Set M), IsOpen N ∧ x ∈ N ∧ (x ∈ U → m x = 0) ∧
      ∀ z ∈ N ∩ U, IsLogSection a₀ W l m z := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨m, N, h1, h2, h3, h4⟩ := exists_isLogSection (a₀ := a₀) hl hU hW hx
      exact ⟨m, N, h1, h2, fun _ => h3, fun z hz => h4 z hz.1⟩
    · obtain ⟨m, N, h1, h2, h3⟩ := hs x hx
      exact ⟨m, N, h1, h2, fun h => absurd h hx, h3⟩
  choose m N hN hxN h0 hmN using h1
  obtain ⟨t, ht, htm⟩ := exists_isTorsorData_of_localSections hloc m N hN hxN
    fun x y z hz => (hmN x z ⟨hz.1.1, hz.2⟩).eventually_sub_eq hl (hmN y z ⟨hz.1.2, hz.2⟩)
  refine ⟨t, ht, fun x hx => ?_⟩
  have h2 : ∀ y ∈ N x ∩ U, t x y = m x y := fun y hy => by rw [htm x y hy, h0 y hy.2, sub_zero]
  obtain ⟨L, hL, hLW, hm⟩ := hmN x x ⟨hxN x, hx⟩
  refine ⟨L, hL, hLW, ?_⟩
  filter_upwards [hm, ((hN x).inter hU).mem_nhds ⟨hxN x, hx⟩] with y hy hy'
  rw [h2 y hy', h2 x ⟨hxN x, hx⟩, hy]

/-- **Monodromy of the bundle of logarithms**: along a map `γ : Y → M` with a continuous logarithm
`L` of `W ∘ γ`, a section of the bundle changes by the turns of `L`. -/
theorem eventually_add_turns_eq (hl : ∀ y, Circle.exp (l y) = W y) {t : M → M → A} {Y : Type*}
    [TopologicalSpace Y] {γ : Y → M} (hγ : Continuous γ) {L : Y → ℝ} (hL : Continuous L)
    (hLW : ∀ s, Circle.exp (L s) = W (γ s)) {n : Y → A} {s : Y}
    (ht : IsLogSection a₀ W l (t (γ s)) (γ s))
    (hn : ∀ᶠ y in 𝓝 s, t (γ s) (γ y) + n y = t (γ s) (γ s) + n s) :
    ∀ᶠ y in 𝓝 s, n y + turns a₀ (L y - l (γ y)) = n s + turns a₀ (L s - l (γ s)) := by
  obtain ⟨L', hL', hLW', hm⟩ := ht
  filter_upwards [hn, hγ.continuousAt.eventually hm,
    eventually_turns_sub_eq (a₀ := a₀) (l := l ∘ γ) (W := W ∘ γ) (fun y => hl _)
      hL.continuousAt (hL'.comp hγ.continuousAt) (.of_forall hLW)
      (hγ.continuousAt.eventually hLW')] with y h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [sub_eq_iff_eq_add] at h2 h3
  rw [h2] at h1
  rw [h3]
  have h4 : n y = turns a₀ (L' (γ s) - l (γ s)) + n s - turns a₀ (L' (γ y) - l (γ y)) := by
    rw [eq_sub_iff_add_eq, ← add_right_inj (t (γ s) (γ s) - turns a₀ (L' (γ s) - l (γ s)))]
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  rw [h4]
  abel

end Log

/-! ### Branched charts -/

section Branched

open Complex (I)

/-- **Logarithms of functions invariant under a rotation.** Let `ψ : ℂ → S¹` be continuous off `0`
and invariant under the rotation by `2 π / k`. Then `ψ ∘ exp` has a continuous logarithm `F`, and
for some integer `δ` it changes by `2 π δ` under the translation by `2 π i / k`. -/
theorem exists_log_of_rotation {ψ : ℂ → Circle} (hψ : ContinuousOn ψ {0}ᶜ) {k : ℕ}
    (hinv : ∀ v, ψ (Complex.exp (2 * Real.pi * I / k) * v) = ψ v) :
    ∃ (F : ℂ → ℝ) (δ : ℤ), Continuous F ∧ (∀ s, Circle.exp (F s) = ψ (Complex.exp s)) ∧
      ∀ (j : ℤ) (s : ℂ), F (s + j * (2 * Real.pi * I / k)) = F s + δ * j * (2 * Real.pi) := by
  have hf : Continuous (ψ ∘ Complex.exp) :=
    hψ.comp_continuous Complex.continuous_exp fun s => Complex.exp_ne_zero s
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective ((ψ ∘ Complex.exp) 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨_, hf⟩ 0 t₀ ht₀
  have hF' : ∀ s, Circle.exp (F s) = ψ (Complex.exp s) := fun s => congrFun hF s
  set c : ℂ := 2 * Real.pi * I / k
  have h1 : ∀ s, Circle.exp (F (s + c) - F s) = 1 := fun s => by
    rw [Circle.exp_sub, hF', hF', add_comm, Complex.exp_add, hinv, div_self']
  have h2 : Continuous fun s => F (s + c) - F s := by fun_prop
  obtain ⟨δ, hδ⟩ := Circle.exp_eq_one.1 (h1 0)
  have h3 : ∀ s, F (s + c) = F s + δ * (2 * Real.pi) := fun s => by
    have h4 : IsLocallyConstant fun s => F (s + c) - F s :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
        eventually_eq_of_exp_eq_one h2.continuousAt (.of_forall h1)
    rw [← hδ, ← h4.apply_eq_of_preconnectedSpace s 0]
    ring
  refine ⟨F, δ, F.continuous, hF', fun j s => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at ih ⊢
    rw [add_mul, ← add_assoc, one_mul, h3, ih]
    ring
  | pred j ih =>
    push_cast at ih ⊢
    have h4 := h3 (s + (-j - 1) * c)
    rw [show s + (-j - 1) * c + c = s + -j * c by ring, ih] at h4
    linarith

/-- The logarithm of `ψ ∘ exp` at two logarithms of the same number. -/
theorem log_add_int {F : ℂ → ℝ} {δ : ℤ} {k : ℕ} (hk : k ≠ 0)
    (hF : ∀ (j : ℤ) (s : ℂ), F (s + j * (2 * Real.pi * I / k)) = F s + δ * j * (2 * Real.pi))
    {s s' : ℂ} (h : Complex.exp s = Complex.exp s') :
    ∃ n : ℤ, F s = F s' + δ * (k * n : ℤ) * (2 * Real.pi) := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [← hF]
  congr 1
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

variable {A : Type*} [AddCommGroup A] {a₀ : A} {M : Type*} [TopologicalSpace M]
  {W : M → Circle} {l : M → ℝ} {B : Type*} [TopologicalSpace B]

/-- **The bundle of logarithms near a branch point of order `k`** has a section off the branch
set, for a coefficient `a₀` with `k a₀ = 0`: the function `ψ` on the plane has `k`-divisible
degree. -/
theorem exists_isLogSection_of_branched (hl : ∀ y, Circle.exp (l y) = W y)
    {T : B × ℂ → M} (hT : IsOpenEmbedding T) {ψ : ℂ → Circle} (hTψ : ∀ u v, W (T (u, v)) = ψ v)
    {k : ℕ} (hk : k ≠ 0) (ha : k • a₀ = 0) {F : ℂ → ℝ} {δ : ℤ} (hFc : Continuous F)
    (hFψ : ∀ s, Circle.exp (F s) = ψ (Complex.exp s))
    (hF : ∀ (j : ℤ) (s : ℂ), F (s + j * (2 * Real.pi * I / k)) = F s + δ * j * (2 * Real.pi)) :
    ∃ m : M → A, ∀ u v, v ≠ 0 → IsLogSection a₀ W l m (T (u, v)) := by
  classical
  let m : M → A := fun y => if h : ∃ p, T p = y then
    turns a₀ (F (Complex.log h.choose.2) - l y) else 0
  have hm : ∀ p, m (T p) = turns a₀ (F (Complex.log p.2) - l (T p)) := fun p => by
    have h : ∃ q, T q = T p := ⟨p, rfl⟩
    simp only [m, dite_eq_left h]
    rw [hT.injective h.choose_spec]
  refine ⟨m, fun u₀ v₀ hv₀ => ?_⟩
  have : Nonempty (B × ℂ) := ⟨(u₀, v₀)⟩
  let e := hT.toOpenPartialHomeomorph T
  have he : ∀ p, e.symm (T p) = p := fun p => hT.toOpenPartialHomeomorph_left_inv T
  have hec : ContinuousAt e.symm (T (u₀, v₀)) := e.continuousAt_symm (e.map_source (by simp [e]))
  -- the continuous branch of the logarithm near `v₀`
  let L₀ : ℂ → ℝ := fun v => F (Complex.log v₀ + Complex.log (v / v₀))
  have hL₀ : ContinuousAt L₀ v₀ := by
    refine hFc.continuousAt.comp (continuousAt_const.add ((continuousAt_id.div_const v₀).clog ?_))
    simp [hv₀]
  have hexp : ∀ v ≠ 0, Complex.exp (Complex.log v₀ + Complex.log (v / v₀)) = v := fun v hv => by
    rw [Complex.exp_add, Complex.exp_log hv₀, Complex.exp_log (div_ne_zero hv hv₀),
      mul_div_cancel₀ _ hv₀]
  have hev : ∀ᶠ y in 𝓝 (T (u₀, v₀)), ∃ u v, v ≠ 0 ∧ T (u, v) = y := by
    have h1 : ∀ᶠ p : B × ℂ in 𝓝 (u₀, v₀), p.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hv₀)
    rw [← hT.map_nhds_eq]
    refine eventually_map.2 (h1.mono fun p hp => ⟨p.1, p.2, hp, rfl⟩)
  have hLm : ∀ v ≠ 0, ∀ u, m (T (u, v)) = turns a₀ (L₀ v - l (T (u, v))) := fun v hv u => by
    rw [hm]
    obtain ⟨n, hn⟩ := log_add_int hk hF
      ((Complex.exp_log hv).trans (hexp v hv).symm)
    have h1 : F (Complex.log v) - l (T (u, v)) =
        (L₀ v - l (T (u, v))) + ((δ * (k * n) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [L₀]
      rw [hn]
      push_cast
      ring
    rw [h1, turns_add, turns_int_mul, show δ * (k * n) = δ * n * (k : ℤ) by ring, mul_zsmul,
      natCast_zsmul, ha, zsmul_zero, add_zero]
    · rw [Circle.exp_sub, hl, hTψ, hFψ, hexp v hv, div_self']
    · exact Circle.exp_eq_one.2 ⟨_, rfl⟩
  refine ⟨fun y => L₀ (e.symm y).2, ?_, ?_, ?_⟩
  · refine ContinuousAt.comp (g := L₀) (f := fun y => (e.symm y).2) ?_
      (continuous_snd.continuousAt.comp hec)
    rw [he]
    exact hL₀
  · filter_upwards [hev]
    rintro _ ⟨u, v, hv, rfl⟩
    rw [he, hTψ, hFψ, hexp v hv]
  · filter_upwards [hev]
    rintro _ ⟨u, v, hv, rfl⟩
    rw [he, he, hLm v hv u, hLm v₀ hv₀ u₀, sub_self, sub_self]

/-- **The degree at a singularity of index one.** Let `w` have a singularity of index one at `a`,
and let `φ : ℂ → X`, `φ(0) = a`, be the open orbit map of the rotation by `2 π / k`. Then the
logarithm of `w ∘ φ ∘ exp` changes by `± 2 π` under the translation by `2 π i / k`. -/
theorem natAbs_eq_one_of_isWindingAt {X : Type*} [TopologicalSpace X] {w : X → Circle} {a : X}
    (hw : Surface.IsWindingAt w a) {φ : ℂ → X} (hφc : Continuous φ) (hφo : IsOpenMap φ)
    (hφ0 : φ 0 = a) {k : ℕ} (hk : k ≠ 0)
    (hφ : ∀ v v', φ v = φ v' → ∃ j : ℤ, v = Complex.exp (j * (2 * Real.pi * I / k)) * v')
    {F : ℂ → ℝ} {δ : ℤ} (hFc : Continuous F)
    (hFw : ∀ s, Circle.exp (F s) = w (φ (Complex.exp s)))
    (hF : ∀ (j : ℤ) (s : ℂ), F (s + j * (2 * Real.pi * I / k)) = F s + δ * j * (2 * Real.pi)) :
    δ.natAbs = 1 := by
  classical
  by_contra hδ
  obtain ⟨p, hp, q, hq⟩ : ∃ p : ℕ, 2 ≤ p ∧ (p : ℤ) ∣ δ := by
    rcases Nat.eq_zero_or_pos δ.natAbs with h | h
    · exact ⟨2, le_rfl, by simp [Int.natAbs_eq_zero.1 h]⟩
    · exact ⟨δ.natAbs, by omega, Int.natAbs_dvd.2 dvd_rfl⟩
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  let R : X → Circle := fun y => if h : ∃ s, φ (Complex.exp s) = y then
    Circle.exp (F h.choose / p) else 1
  have hR : ∀ s, R (φ (Complex.exp s)) = Circle.exp (F s / p) := fun s => by
    have h : ∃ s', φ (Complex.exp s') = φ (Complex.exp s) := ⟨s, rfl⟩
    simp only [R, dite_eq_left h]
    obtain ⟨j, hj⟩ := hφ _ _ h.choose_spec
    rw [← Complex.exp_add] at hj
    obtain ⟨n, hn⟩ := log_add_int hk hF hj
    rw [hn, add_comm _ s, hF, hq]
    have h1 : (F s + ((p * q : ℤ) : ℝ) * j * (2 * Real.pi) +
        ((p * q : ℤ) : ℝ) * (k * n : ℤ) * (2 * Real.pi)) / p =
        F s / p + ((q * j + q * (k * n) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    rw [h1, Circle.exp_add, Circle.exp_eq_one.2 ⟨_, rfl⟩, mul_one]
  have hr : ∀ y ∈ range φ \ {a}, ∃ s, φ (Complex.exp s) = y := by
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    have hv0 : v ≠ 0 := fun h => hv (by rw [h, hφ0]; rfl)
    exact ⟨Complex.log v, by rw [Complex.exp_log hv0]⟩
  refine hw.no_root (range φ) (hφ0 ▸ hφo.isOpen_range.mem_nhds (mem_range_self _)) p hp R
    (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨s, rfl⟩ := hr y hy
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : map (φ ∘ Complex.exp) (𝓝 s) = 𝓝 (φ (Complex.exp s)) :=
      (hφo.comp Complex.isOpenMap_exp).map_nhds_eq (hφc.comp Complex.continuous_exp).continuousAt
    rw [ContinuousAt, ← h1, tendsto_map'_iff]
    refine Tendsto.congr (f₁ := fun s => Circle.exp (F s / p)) (fun s => (hR s).symm) ?_
    rw [hR]
    exact (Circle.exp.continuous.comp (hFc.div_const _)).continuousAt
  · obtain ⟨s, rfl⟩ := hr y hy
    rw [hR, ← hFw, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp0]

end Branched

end TopComb.Cech
