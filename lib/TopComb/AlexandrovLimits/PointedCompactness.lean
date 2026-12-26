module

public import TopComb.AlexandrovLimits.DimensionLimits
public import TopComb.AlexandrovLimits.Packing
public import TopComb.PointedConvergence.Cones
public import TopComb.PointedConvergence.Precompactness

/-!
# Compactness for pointed Alexandrov spaces, tangent cones

Balls in Alexandrov spaces of curvature at least `κ` and dimension at most `n` have finite nets with
a number of points that depends only on `κ`, `n` and the radii. So every sequence of such spaces
with base points has a subsequence that converges to a pointed space of the same kind. The rescaled
spaces `c X`, `c ≥ 1`, of one space have curvature at least `min κ 0`, and their curvature bounds
`κ / c ^ 2` converge to `0` for `c → ∞`. This gives limits of rescaled spaces, and every tangent
cone is an Alexandrov space of curvature at least `0` whose dimension is not larger than that of the
space.
Compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 10.7, 10.8
and 10.9.1.

## Main results

* `uniformNets_of_dimH_le`: uniform nets in balls.
* `exists_subseq_tendstoPointed_isAlexandrov`: **the compactness theorem for pointed spaces**.
* `dimH_scaledSpace`: scaling does not change the dimension.
* `exists_subseq_tendstoPointed_scaledSpace`: limits of rescaled spaces along subsequences.
* `isAlexandrov_and_dimH_le_of_isTangentCone`, `isAlexandrov_and_dimH_le_of_isAsymptoticCone`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.PointedConvergence TopComb.Strainers
open scoped Topology ENNReal

namespace TopComb.AlexandrovLimits

universe u

variable {κ : ℝ} {n : ℕ}

/-- **Uniform nets**: a family of pointed spaces, almost all of them Alexandrov spaces of curvature
at least `κ` and dimension at most `n`, has uniform finite nets in balls. -/
theorem uniformNets_of_dimH_le {ι : Type*} {l : Filter ι} {X : ι → Type u}
    [∀ i, MetricSpace (X i)]
    (h : ∀ᶠ i in l, IsAlexandrov κ (X i) ∧ dimH (univ : Set (X i)) ≤ n) (p : ∀ i, X i) :
    UniformNets p l := fun r _ hε =>
  let ⟨N, hN⟩ := exists_forall_ballHasNet.{u} κ n r hε
  ⟨N, h.mono fun i ⟨_, hn⟩ => hN (X i) hn (p i)⟩

/-- **The compactness theorem for pointed Alexandrov spaces**: let `X i` be Alexandrov spaces of
curvature at least `k i` and dimension at most `n`, with base points `p i`, and let `k i` converge
to `κ`. A subsequence converges, in the sense of pointed spaces, to a proper Alexandrov space of
curvature at least `κ` and dimension at most `n`. There is no condition on the diameters. -/
theorem exists_subseq_tendstoPointed_isAlexandrov {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 κ))
    (hX : ∀ᶠ i in atTop, IsAlexandrov (k i) (X i) ∧ dimH (univ : Set (X i)) ≤ n) (p : ∀ i, X i) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (q : Y), StrictMono φ ∧ ProperSpace Y ∧
      IsAlexandrov κ Y ∧ dimH (univ : Set Y) ≤ n ∧ TendstoPointed (fun i => p (φ i)) atTop q := by
  have h : UniformNets p atTop := uniformNets_of_dimH_le (κ := κ - 1) (n := n) (by
    filter_upwards [hX, hk.eventually_const_lt (sub_one_lt κ)] with i ⟨hi, hn⟩ hi'
    exact ⟨hi.anti_curvature hi'.le, hn⟩) p
  obtain ⟨φ, Y, _, _, q, hφ, hq⟩ := h.exists_subseq_tendstoPointed
  obtain ⟨h1, h2, h3⟩ := isAlexandrov_and_dimH_le_of_tendstoPointed hq
    (hk.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hX).frequently
  exact ⟨φ, Y, _, q, hφ, h1, h2, h3, hq⟩

/-! ### Rescaled spaces -/

section Scaled

variable {X : Type u} [MetricSpace X]

/-- Scaling with a factor `c ≠ 0` does not change the Hausdorff dimension. -/
theorem dimH_scaledSpace (X : Type u) [MetricSpace X] (c : ℝ) [NeZero c] :
    dimH (univ : Set (ScaledSpace c X)) = dimH (univ : Set X) := by
  have e : X ≃ᵈ ScaledSpace c X := scaledDilationEquiv (NeZero.ne c)
  rw [← e.surjective.range_eq, ← image_univ]
  exact le_antisymm ((Dilation.lipschitzWith e).dimH_image_le _)
    ((Dilation.antilipschitzWith e).le_dimH_image _)

/-- The curvature bounds of the rescaled spaces converge to `0`. -/
theorem tendsto_div_sq_atTop (κ : ℝ) : Tendsto (fun c : ℝ => κ / c ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

/-- **Limits of rescaled spaces**: let `X` be an Alexandrov space of curvature at least `κ` and
dimension at most `n`, and let the numbers `c i` tend to `∞`. For every point `p` a subsequence of
the pointed spaces `(c i X, p)` converges to a proper Alexandrov space of curvature at least `0` and
dimension at most `n`. -/
theorem exists_subseq_tendstoPointed_scaledSpace [H : IsAlexandrov κ X]
    (hn : dimH (univ : Set X) ≤ n) (p : X) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (q : Y), StrictMono φ ∧ ProperSpace Y ∧
      IsAlexandrov 0 Y ∧ dimH (univ : Set Y) ≤ n ∧
      TendstoPointed (fun i => toScaled (c (φ i)) p) atTop q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually_gt_atTop 0)
  have (i : ℕ) : NeZero (c (i + N)) := ⟨(hN (i + N) (Nat.le_add_left N i)).ne'⟩
  have hc' : Tendsto (fun i => c (i + N)) atTop atTop := hc.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ, Y, _, q, hφ, h1, h2, h3, h4⟩ := exists_subseq_tendstoPointed_isAlexandrov
    (X := fun i => ScaledSpace (c (i + N)) X) (k := fun i => κ / c (i + N) ^ 2) (n := n)
    ((tendsto_div_sq_atTop κ).comp hc')
    (.of_forall fun i => ⟨H.scaledSpace _, (dimH_scaledSpace X _).trans_le hn⟩)
    fun i => toScaled (c (i + N)) p
  exact ⟨fun i => φ i + N, Y, _, q, hφ.add_const N, h1, h2, h3, h4⟩

variable {C : Type*} [MetricSpace C] [CompleteSpace C] {o : C}

/-- **Tangent cones of Alexandrov spaces**: a complete Gromov–Hausdorff tangent cone of an
Alexandrov space of dimension at most `n` is a proper Alexandrov space of curvature at least `0` and
dimension at most `n`. -/
theorem isAlexandrov_and_dimH_le_of_isTangentCone [H : IsAlexandrov κ X]
    (hn : dimH (univ : Set X) ≤ n) {p : X} (h : IsTangentCone p o) :
    ProperSpace C ∧ IsAlexandrov 0 C ∧ dimH (univ : Set C) ≤ n := by
  have (i : ℕ) : NeZero ((i : ℝ) + 1) := ⟨by positivity⟩
  have hc : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact isAlexandrov_and_dimH_le_of_tendstoPointed
    (X := fun i : ℕ => ScaledSpace ((i : ℝ) + 1) X) (k := fun i : ℕ => κ / ((i : ℝ) + 1) ^ 2)
    (h.comp hc) ((tendsto_div_sq_atTop κ).comp hc)
    (Eventually.frequently (.of_forall fun i =>
      ⟨H.scaledSpace _, (dimH_scaledSpace X _).trans_le hn⟩))

/-- **Asymptotic cones of Alexandrov spaces of curvature at least `0`**: a complete asymptotic cone
of such a space of dimension at most `n` is a proper Alexandrov space of curvature at least `0` and
dimension at most `n`. -/
theorem isAlexandrov_and_dimH_le_of_isAsymptoticCone [H : IsAlexandrov 0 X]
    (hn : dimH (univ : Set X) ≤ n) {p : X} (h : IsAsymptoticCone p o) :
    ProperSpace C ∧ IsAlexandrov 0 C ∧ dimH (univ : Set C) ≤ n := by
  have (i : ℕ) : NeZero (1 / ((i : ℝ) + 1)) := ⟨by positivity⟩
  have hc : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun i => Nat.one_div_pos_of_nat⟩
  exact isAlexandrov_and_dimH_le_of_tendstoPointed
    (X := fun i : ℕ => ScaledSpace (1 / ((i : ℝ) + 1)) X) (k := fun _ => 0)
    (h.comp hc) tendsto_const_nhds (Eventually.frequently (.of_forall fun i =>
      ⟨by simpa using H.scaledSpace (1 / ((i : ℝ) + 1)),
        (dimH_scaledSpace X _).trans_le hn⟩))

end Scaled

end TopComb.AlexandrovLimits
