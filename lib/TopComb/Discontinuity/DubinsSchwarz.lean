module

public import TopComb.BorsukUlamBall
public import TopComb.Discontinuity.SphericalJung
public import TopComb.Rips.Critical.ModulusSharp
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.TietzeExtension

/-!
# The theorem of Dubins and Schwarz on functions from a ball to its boundary

L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*, Pacific J. Math. 95
(1981), 51–59. The modulus of discontinuity `TopComb.Rips.modDisc g` of a function `g` to a metric
space is the infimum of the `δ` such that every point has a neighbourhood whose image has diameter
at most `δ`. Spheres carry the Euclidean distance, and `TopComb.simplexChord n = √(2 + 2/(n + 1))`
is the edge length of the regular `(n + 1)`-simplex inscribed in `Sⁿ`.

* `TopComb.simplexChord_le_modDisc_ball`, `TopComb.exists_ball_fixing_boundary_modDisc_eq`
  (Theorem 1): a function `Bⁿ⁺¹ → Sⁿ` that is odd on the boundary sphere has modulus at least
  `simplexChord n`, and a function that is the identity on the boundary attains the bound.
* `TopComb.simplexChord_le_modDisc_sphere`, `TopComb.exists_odd_sphere_modDisc_eq` (Corollary 3 and
  Scholium 1): the same for odd functions `Sⁿ⁺¹ → Sⁿ`.
* `TopComb.simplexChord_le_modDisc_of_not_extendable`, `TopComb.exists_extension_modDisc_le`
  (Corollary 7): a continuous map from a closed subset `A` of `X` to `Sⁿ` that has no continuous
  extension to `X` has modulus at least `simplexChord n` for every extension, and some extension
  attains the bound. Here `X` is a compact metric space for the bound and a normal space for the
  second part; the paper has a polyhedron and a subpolyhedron.
* `TopComb.exists_pos_le_modDisc_of_fixing` (the topological part of Corollary 4): if some
  continuous map `A → Sⁿ` does not extend to `X`, then the functions `X → A` that fix `A` pointwise
  have moduli bounded below by a positive constant.

For the bounds, a function whose modulus is below `simplexChord n` is replaced by a continuous
nowhere zero map with values in convex hulls of the values on small balls
(`TopComb.exists_continuous_mem_convexHull_ball`); Jung's estimate
`TopComb.Discontinuity.zero_notMem_convexHull_of_inner_finrank` (Lemma 1 of the paper) keeps `0` out
of these hulls.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopComb.Examples TopComb.Rips
open scoped RealInnerProductSpace

namespace TopComb

/-- The edge length `√(2 + 2/(n + 1))` of the regular `(n + 1)`-simplex inscribed in the unit sphere
`Sⁿ ⊆ ℝⁿ⁺¹`. -/
def simplexChord (n : ℕ) : ℝ := √(2 + 2 / ((n : ℝ) + 1))

theorem simplexChord_sq (n : ℕ) : simplexChord n ^ 2 = 2 + 2 / ((n : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

theorem simplexChord_pos (n : ℕ) : 0 < simplexChord n := Real.sqrt_pos.mpr (by positivity)

theorem one_le_simplexChord (n : ℕ) : 1 ≤ simplexChord n := by
  refine Real.one_le_sqrt.mpr ?_
  have : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

theorem dist_sq_sphere {n : ℕ} (x y : Sphere n) :
    dist x y ^ 2 = 2 - 2 * ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2,
    mem_sphere_zero_iff_norm.mp y.2]
  ring

theorem dist_vertex_le (n : ℕ) (i j : Fin (n + 2)) :
    dist (RegularSimplex.vertex n i) (RegularSimplex.vertex n j) ≤ simplexChord n := by
  by_cases h : i = j
  · rw [h, dist_self]
    exact (simplexChord_pos n).le
  · refine le_of_sq_le_sq ?_ (simplexChord_pos n).le
    rw [simplexChord_sq, dist_sq_sphere, RegularSimplex.inner_vertex_ne h]
    exact le_of_eq (by ring)

/-- **Lemma 1** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981): points of `Sⁿ` at mutual distances less than the edge length of the inscribed regular
simplex do not have the origin in their convex hull. -/
theorem zero_notMem_convexHull_image_sphere {X : Type*} {n : ℕ} (f : X → Sphere n) {U : Set X}
    (hU : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) < simplexChord n) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉
      convexHull ℝ ((fun x => (f x : EuclideanSpace ℝ _)) '' U) := by
  refine Discontinuity.zero_notMem_convexHull_of_inner_finrank (by simp) ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mp (f x).2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := pow_lt_pow_left₀ (hU x hx y hy) dist_nonneg two_ne_zero
    rw [simplexChord_sq, dist_sq_sphere] at h
    have h2 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    rw [neg_div]
    linarith

/-- An arbitrary function from a metric space to a vector space is approximated by a continuous map
whose value at `y` lies in the convex hull of the values on the ball of radius `ε` around `y`. -/
theorem exists_continuous_mem_convexHull_ball {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(X, E), ∀ y, h y ∈ convexHull ℝ (f '' ball y ε) :=
  exists_continuous_forall_mem_convex_of_local_const (fun _ => convex_convexHull ℝ _) fun x =>
    ⟨f x, by
      filter_upwards [ball_mem_nhds x hε] with y hy
      exact subset_convexHull ℝ _ ⟨x, mem_ball_comm.mp hy, rfl⟩⟩

/-- Let `h` be a nowhere zero map on a normal space and `k` a map on a closed subset `A` such that
the segments from `h a` to `k a` avoid the origin. Then `k` extends to a nowhere zero map. -/
theorem exists_extension_ne_zero {X : Type*} [TopologicalSpace X] [NormalSpace X] {m : ℕ}
    {A : Set X} (hA : IsClosed A) (h : C(X, EuclideanSpace ℝ (Fin m))) (h0 : ∀ x, h x ≠ 0)
    (k : C(A, EuclideanSpace ℝ (Fin m)))
    (hk : ∀ a : A, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • h a + t • k a ≠ 0) :
    ∃ K : C(X, EuclideanSpace ℝ (Fin m)), (∀ x, K x ≠ 0) ∧ ∀ a : A, K a = k a := by
  obtain ⟨F, hF⟩ := k.exists_restrict_eq hA
  have hF' : ∀ a : A, F a = k a := fun a => DFunLike.congr_fun hF a
  let Z : Set (Icc (0 : ℝ) 1 × X) := {p | (1 - (p.1 : ℝ)) • h p.2 + (p.1 : ℝ) • F p.2 = 0}
  have hZ : IsClosed Z := isClosed_eq (by fun_prop) continuous_const
  have hB : IsClosed (Prod.snd '' Z) := isClosedMap_snd_of_compactSpace _ hZ
  have hdisj : Disjoint (Prod.snd '' Z) A := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ha
    exact hk ⟨p.2, ha⟩ p.1 p.1.2 (by rw [← hF']; exact hp)
  obtain ⟨ρ, hρB, hρA, hρ⟩ := exists_continuous_zero_one_of_isClosed hB hA hdisj
  refine ⟨⟨fun x => (1 - ρ x) • h x + ρ x • F x, by fun_prop⟩, fun x hx => ?_, fun a => ?_⟩
  · have hxB : x ∈ Prod.snd '' Z := ⟨(⟨ρ x, hρ x⟩, x), hx, rfl⟩
    have h1 : ρ x = 0 := hρB hxB
    simp only [ContinuousMap.coe_mk, h1, sub_zero, one_smul, zero_smul, add_zero] at hx
    exact h0 x hx
  · have h1 : ρ a = 1 := hρA a.2
    simp [h1, hF']

/-- Radial projection of a nowhere zero map to the unit sphere. -/
def radialSphereMap {X : Type*} [TopologicalSpace X] {n : ℕ} (K : C(X, EuclideanSpace ℝ (Fin (n + 1))))
    (hK : ∀ x, K x ≠ 0) : C(X, Sphere n) :=
  ⟨fun x => ⟨‖K x‖⁻¹ • K x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hK x))]⟩,
   Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.mpr (hK x)).smul
    (by fun_prop)) _⟩

/-- A function with modulus of discontinuity below `simplexChord n` is close to a continuous one:
for some `ε₀ > 0` and every `ε ≤ ε₀`, the values on a ball of radius `ε` have the origin outside
their convex hull. -/
theorem exists_forall_zero_notMem_convexHull_ball {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} {f : X → Sphere n} (hf : modDisc f < ENNReal.ofReal (simplexChord n)) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ y, (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉
      convexHull ℝ ((fun x => (f x : EuclideanSpace ℝ _)) '' ball y ε) := by
  obtain ⟨α, hα, h⟩ := exists_scale_of_modDisc_lt f hf
  refine ⟨α / 2, by positivity, fun ε hε y => zero_notMem_convexHull_image_sphere f ?_⟩
  intro a ha b hb
  have hab : dist a b ≤ α := by
    have := dist_triangle_right a b y
    rw [mem_ball] at ha hb
    linarith
  have := h a b hab
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (simplexChord_pos n)] at this

/-- The substance of **Corollary 7** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of
Borsuk–Ulam functions* (1981): if a function from a compact metric space to `Sⁿ` has modulus of
discontinuity less than the edge length of the inscribed regular simplex and is continuous on a
closed subset `A`, then its restriction to `A` extends to a continuous map to `Sⁿ`. -/
theorem exists_continuous_extension_of_modDisc_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} {A : Set X} (hA : IsClosed A) {f : X → Sphere n} (hfA : ContinuousOn f A)
    (hf : modDisc f < ENNReal.ofReal (simplexChord n)) :
    ∃ g : C(X, Sphere n), ∀ a ∈ A, g a = f a := by
  obtain ⟨ε, hε, hz⟩ := exists_forall_zero_notMem_convexHull_ball hf
  obtain ⟨h, hh⟩ := exists_continuous_mem_convexHull_ball
    (fun x => (f x : EuclideanSpace ℝ (Fin (n + 1)))) hε
  have hzero := hz ε le_rfl
  have h0 : ∀ x, h x ≠ 0 := fun x hx => by
    have h1 := hh x
    rw [hx] at h1
    exact hzero x h1
  let k : C(A, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨fun a => f a, continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hfA)⟩
  obtain ⟨K, hK, hKA⟩ := exists_extension_ne_zero hA h h0 k
    fun a t ht hat => by
      have hmem := (convex_convexHull ℝ _) (hh a)
        (subset_convexHull ℝ _ ⟨(a : X), mem_ball_self hε, rfl⟩)
        (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
      have hat' : (1 - t) • h a + t • (f a : EuclideanSpace ℝ (Fin (n + 1))) = 0 := hat
      rw [hat'] at hmem
      exact hzero a hmem
  refine ⟨radialSphereMap K hK, fun a ha => Subtype.ext ?_⟩
  have h1 : K a = f a := hKA ⟨a, ha⟩
  simp [radialSphereMap, h1]

/-- **Corollary 7** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981), lower bound: if a continuous map `f` from a closed subset `A` of a compact metric space `X`
to `Sⁿ` has no continuous extension to `X`, then every function `X → Sⁿ` that extends `f` has
modulus of discontinuity at least the edge length of the inscribed regular simplex. The paper has a
polyhedron `X` and a subpolyhedron `A`. -/
theorem simplexChord_le_modDisc_of_not_extendable {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} {A : Set X} (hA : IsClosed A) (f : C(A, Sphere n))
    (hno : ¬ ∃ g : C(X, Sphere n), ∀ a : A, g a = f a) {F : X → Sphere n}
    (hF : ∀ a : A, F a = f a) : ENNReal.ofReal (simplexChord n) ≤ modDisc F := by
  by_contra! hlt
  obtain ⟨g, hg⟩ := exists_continuous_extension_of_modDisc_lt hA
    (continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun a => (hF a).symm)) hlt
  exact hno ⟨g, fun a => (hg a a.2).trans (hF a)⟩

/-- **Corollary 7** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981), attainment: every continuous map from a closed subset of a normal space to `Sⁿ` extends to a
function whose modulus of discontinuity is at most the edge length of the inscribed regular
simplex. -/
theorem exists_extension_modDisc_le {X : Type*} [TopologicalSpace X] [NormalSpace X] {n : ℕ}
    {A : Set X} (hA : IsClosed A) (f : C(A, Sphere n)) :
    ∃ F : X → Sphere n, (∀ a : A, F a = f a) ∧ modDisc F ≤ ENNReal.ofReal (simplexChord n) := by
  classical
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨fun a => f a, by fun_prop⟩ : C(A, EuclideanSpace ℝ (Fin (n + 1))))
  have hG' : ∀ a : A, G a = f a := fun a => DFunLike.congr_fun hG a
  choose idx hidx _ using RegularSimplex.exists_max_inner n
  let F : X → Sphere n := fun x =>
    if hx : x ∈ A then f ⟨x, hx⟩ else RegularSimplex.vertex n (idx (G x))
  have hFA : ∀ x (hx : x ∈ A), F x = f ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hFn : ∀ x, x ∉ A → F x = RegularSimplex.vertex n (idx (G x)) := fun x hx =>
    dite_eq_right hx
  refine ⟨F, fun a => hFA a a.2, modDisc_le_of_local F fun x => ?_⟩
  have key : ∀ U : Set X, (∀ y ∈ U, ∀ z ∈ U, dist (F y) (F z) ≤ simplexChord n) →
      ediam (F '' U) ≤ ENNReal.ofReal (simplexChord n) := by
    intro U h
    refine ediam_image_le_iff.mpr fun y hy z hz => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h y hy z hz)
  by_cases hx : x ∈ A
  · have hc : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    refine ⟨G ⁻¹' ball (G x) (1 / (2 * ((n : ℝ) + 1))),
      G.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hc), key _ ?_⟩
    have near : ∀ y ∈ G ⁻¹' ball (G x) (1 / (2 * ((n : ℝ) + 1))),
        ∀ z ∈ G ⁻¹' ball (G x) (1 / (2 * ((n : ℝ) + 1))), ‖G y - G z‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro y hy z hz
      have := dist_triangle_right (G y) (G z) (G x)
      rw [mem_preimage, mem_ball] at hy hz
      have e : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
      rw [← dist_eq_norm, e]
      linarith
    have mixed : ∀ y ∈ G ⁻¹' ball (G x) (1 / (2 * ((n : ℝ) + 1))),
        ∀ z ∈ G ⁻¹' ball (G x) (1 / (2 * ((n : ℝ) + 1))), y ∈ A → z ∉ A →
        dist (F y) (F z) ≤ simplexChord n := by
      intro y hy z hz hyA hzA
      refine le_of_sq_le_sq ?_ (simplexChord_pos n).le
      rw [hFA y hyA, hFn z hzA, dist_sq_sphere, simplexChord_sq]
      have e : (f ⟨y, hyA⟩ : EuclideanSpace ℝ (Fin (n + 1))) = G z + (G y - G z) := by
        rw [add_sub_cancel]
        exact (hG' ⟨y, hyA⟩).symm
      have h1 := hidx (G z)
      have h2 := abs_le.mp (abs_real_inner_le_norm (G y - G z)
        (RegularSimplex.vertex n (idx (G z)) : EuclideanSpace ℝ (Fin (n + 1))))
      rw [mem_sphere_zero_iff_norm.mp (RegularSimplex.vertex n (idx (G z))).2, mul_one] at h2
      have h3 := near y hy z hz
      have e2 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
      rw [e, inner_add_left, e2]
      linarith [h2.1]
    intro y hy z hz
    by_cases hyA : y ∈ A <;> by_cases hzA : z ∈ A
    · rw [hFA y hyA, hFA z hzA, Subtype.dist_eq, dist_eq_norm, ← hG' ⟨y, hyA⟩, ← hG' ⟨z, hzA⟩]
      refine (near y hy z hz).trans (le_trans ?_ (one_le_simplexChord n))
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ n by positivity]
    · exact mixed y hy z hz hyA hzA
    · rw [dist_comm]
      exact mixed z hz y hy hzA hyA
    · rw [hFn y hyA, hFn z hzA]
      exact dist_vertex_le n _ _
  · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hx, key _ fun y hy z hz => ?_⟩
    rw [hFn y hy, hFn z hz]
    exact dist_vertex_le n _ _

/-! ### Functions on the ball -/

/-- The map of the unit ball that stretches the ball of radius `1/2` by the factor `2` and projects
the remaining shell radially to the boundary. -/
def ballStretch (m : ℕ) : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  ⟨fun x => ⟨(max ‖(x : EuclideanSpace ℝ (Fin m))‖ (1 / 2))⁻¹ • (x : EuclideanSpace ℝ (Fin m)), by
    have h : (0 : ℝ) < max ‖(x : EuclideanSpace ℝ (Fin m))‖ (1 / 2) :=
      lt_max_of_lt_right (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_one₀ h]
    exact le_max_left _ _⟩,
   Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) fun x =>
    (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuous_subtype_val) _⟩

theorem ballStretch_neg {m : ℕ} (x : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ballStretch m (-x) = -ballStretch m x :=
  Subtype.ext (by simp [ballStretch])

theorem norm_ballStretch {m : ℕ} {x : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hx : 1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin m))‖) :
    ‖(ballStretch m x : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  have h : 0 < ‖(x : EuclideanSpace ℝ (Fin m))‖ := by linarith
  simp only [ballStretch, ContinuousMap.coe_mk]
  rw [max_eq_left hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

/-- **Theorem 1** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981), lower bound: a function from the closed unit ball of `ℝⁿ⁺¹` to its boundary sphere `Sⁿ` that
maps antipodal points of the boundary to antipodal points has modulus of discontinuity at least the
edge length of the regular `(n + 1)`-simplex inscribed in `Sⁿ`. -/
theorem simplexChord_le_modDisc_ball {n : ℕ}
    (g : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Sphere n)
    (hg : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → g (-x) = -g x) :
    ENNReal.ofReal (simplexChord n) ≤ modDisc g := by
  by_contra! hlt
  have hG := (modDisc_comp_le g (ballStretch (n + 1)) (ballStretch (n + 1)).continuous).trans_lt hlt
  have hodd : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ →
      (g ∘ ballStretch (n + 1)) (-x) = -(g ∘ ballStretch (n + 1)) x := fun x hx => by
    simp only [Function.comp_apply, ballStretch_neg]
    exact hg _ (norm_ballStretch hx)
  obtain ⟨ε₀, hε₀, hz⟩ := exists_forall_zero_notMem_convexHull_ball hG
  obtain ⟨ε, hε, hεle, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ 1 / 2 :=
    ⟨min ε₀ (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨h, hh⟩ := exists_continuous_mem_convexHull_ball
    (X := closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (fun x => ((g ∘ ballStretch (n + 1)) x : EuclideanSpace ℝ (Fin (n + 1)))) hε
  have hzero := hz ε hεle
  let A : Set (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    {x | ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hneg : ∀ a ∈ A, -h (-a) ∈ convexHull ℝ
      ((fun x => ((g ∘ ballStretch (n + 1)) x : EuclideanSpace ℝ (Fin (n + 1)))) '' ball a ε) := by
    intro a ha
    have h1 := Set.neg_mem_neg.mpr (hh (-a))
    rw [← convexHull_neg] at h1
    refine convexHull_mono ?_ h1
    rintro v hv
    obtain ⟨x, hx, hxv⟩ := Set.mem_neg.mp hv
    have hdist : dist (-x) a < ε := by
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hx
      rw [Subtype.dist_eq, dist_eq_norm, ← norm_neg]
      convert hx using 2
      simp only [coe_neg_closedBall]
      abel
    refine ⟨-x, hdist, ?_⟩
    have hxn : 1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ := by
      rw [Subtype.dist_eq, dist_eq_norm] at hdist
      have h2 := norm_sub_norm_le (a : EuclideanSpace ℝ (Fin (n + 1)))
        (-x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      rw [norm_sub_rev, show ‖(a : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 from ha] at h2
      have h3 : ‖((-x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
          EuclideanSpace ℝ (Fin (n + 1)))‖ =
        ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ := by simp
      linarith
    change ((g ∘ ballStretch (n + 1)) (-x) : EuclideanSpace ℝ (Fin (n + 1))) = v
    rw [hodd x hxn, coe_neg_sphere]
    exact neg_eq_iff_eq_neg.mpr hxv
  have h0 : ∀ x, h x ≠ 0 := fun x hx => by
    have h1 := hh x
    rw [hx] at h1
    exact hzero x h1
  let k : C(A, EuclideanSpace ℝ (Fin (n + 1))) := ⟨fun a => h a - h (-a), by fun_prop⟩
  obtain ⟨K, hK, hKA⟩ := exists_extension_ne_zero hA h h0 k
    fun a t ht hat => by
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hmem := (convex_convexHull ℝ _) (hh a) (hneg a a.2)
        (inv_nonneg.mpr hpos.le) (div_nonneg ht.1 hpos.le)
        (by field_simp)
      have e : (1 + t)⁻¹ • h a + (t / (1 + t)) • -h (-a) =
          (1 + t)⁻¹ • ((1 - t) • h a + t • k a) := by
        simp only [k, ContinuousMap.coe_mk]
        rw [div_eq_inv_mul]
        module
      rw [e, hat, smul_zero] at hmem
      exact hzero a hmem
  refine BorsukUlam.not_exists_odd_on_boundary (n + 1)
    ⟨radialSphereMap K hK, (radialSphereMap K hK).continuous, fun x hx => Subtype.ext ?_⟩
  have hx' : ‖((-x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using hx
  have h1 : K x = h x - h (-x) := hKA ⟨x, hx⟩
  have h2 : K (-x) = -K x := by
    rw [h1, show K (-x) = h (-x) - h (- -x) from hKA ⟨-x, hx'⟩, neg_neg, neg_sub]
  simp [radialSphereMap, h2]

/-- **Theorem 1** and **Scholium 1** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of
Borsuk–Ulam functions* (1981), attainment: some function from the closed unit ball of `ℝⁿ⁺¹` to `Sⁿ`
that is the identity on `Sⁿ` has modulus of discontinuity equal to the edge length of the inscribed
regular simplex. -/
theorem exists_ball_fixing_boundary_modDisc_eq (n : ℕ) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Sphere n,
      (∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → (g x : EuclideanSpace ℝ (Fin (n + 1))) = x) ∧
      modDisc g = ENNReal.ofReal (simplexChord n) := by
  let A : Set (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    {x | ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨g, hg, hle⟩ := exists_extension_modDisc_le hA
    (⟨fun a => ⟨a, mem_sphere_zero_iff_norm.mpr a.2⟩, by fun_prop⟩ : C(A, Sphere n))
  have hfix : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → (g x : EuclideanSpace ℝ (Fin (n + 1))) = x :=
    fun x hx => congrArg Subtype.val (hg ⟨x, hx⟩)
  refine ⟨g, hfix, le_antisymm hle (simplexChord_le_modDisc_ball g fun x hx => Subtype.ext ?_)⟩
  rw [hfix (-x) (by simpa using hx)]
  simp [hfix x hx]

/-! ### Odd functions between spheres -/

/-- The inverse of the vertical projection of the upper hemisphere of `Sᵐ` to the ball `Bᵐ`. -/
def hemisphereLift (m : ℕ) : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, Sphere m) :=
  ⟨fun x => ⟨WithLp.toLp 2 (Fin.snoc (fun i => (x : EuclideanSpace ℝ (Fin m)) i)
      √(1 - ‖(x : EuclideanSpace ℝ (Fin m))‖ ^ 2)), by
    have hx : ‖(x : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have h0 := norm_nonneg (x : EuclideanSpace ℝ (Fin m))
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by nlinarith), EuclideanSpace.norm_sq_eq]
    simp⟩,
   Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop)) _⟩

theorem hemisphereLift_neg {m : ℕ} {x : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hx : ‖(x : EuclideanSpace ℝ (Fin m))‖ = 1) :
    hemisphereLift m (-x) = -hemisphereLift m x := by
  refine Subtype.ext ?_
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hemisphereLift, hx]

/-- **Corollary 3** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981): a function `Sⁿ⁺¹ → Sⁿ` that maps antipodal points to antipodal points has modulus of
discontinuity at least the edge length of the regular `(n + 1)`-simplex inscribed in `Sⁿ`. For
`n = 1` this is `√3` (Corollary 2). -/
theorem simplexChord_le_modDisc_sphere {n : ℕ} (f : Sphere (n + 1) → Sphere n)
    (hf : ∀ x, f (-x) = -f x) : ENNReal.ofReal (simplexChord n) ≤ modDisc f :=
  (simplexChord_le_modDisc_ball (f ∘ hemisphereLift (n + 1)) fun x hx => by
    simp only [Function.comp_apply, hemisphereLift_neg hx, hf]).trans
    (modDisc_comp_le f _ (hemisphereLift (n + 1)).continuous)

theorem simplexChord_one : simplexChord 1 = √3 := by
  rw [simplexChord]
  norm_num

theorem two_mul_sin_simplexAngle (n : ℕ) :
    2 * Real.sin (simplexAngle n / 2) = simplexChord n := by
  have h0 : 0 ≤ simplexAngle n := Real.arccos_nonneg _
  have hp : simplexAngle n ≤ Real.pi := Real.arccos_le_pi _
  have hs : 0 ≤ Real.sin (simplexAngle n / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ht := Real.cos_two_mul_eq_one_sub (simplexAngle n / 2)
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hge : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  rw [mul_div_cancel₀ _ two_ne_zero, simplexAngle, neg_div,
    Real.cos_arccos (by linarith) (by linarith)] at ht
  refine (sq_eq_sq₀ (by positivity) (simplexChord_pos n).le).mp ?_
  rw [simplexChord_sq, mul_pow, simplexAngle, neg_div]
  have e : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
  rw [e]
  linarith

/-- **Scholium 1** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of Borsuk–Ulam functions*
(1981), for Corollary 3: some odd function `Sⁿ⁺¹ → Sⁿ` has modulus of discontinuity equal to the
edge length of the inscribed regular simplex. The function is the one of
`TopComb.Rips.dubinsSchwarz_attained_all`, which states the same for the geodesic distance. -/
theorem exists_odd_sphere_modDisc_eq (n : ℕ) :
    ∃ f : Sphere (n + 1) → Sphere n, (∀ x, f (-x) = -f x) ∧
      modDisc f = ENNReal.ofReal (simplexChord n) := by
  obtain ⟨f, hf, hmod⟩ := dubinsSchwarz_attained_all n
  let F : Sphere (n + 1) → Sphere n := fun x => (f (GeoSphere.ofSphere x)).toSphere
  have hF : ∀ x, F (-x) = -F x := fun x => by simp [F, hf]
  refine ⟨F, hF, le_antisymm (le_of_forall_gt fun b hb => ?_) (simplexChord_le_modDisc_sphere F hF)⟩
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have hcfin : c ≠ ⊤ := (hcb.trans_le le_top).ne
  have hc' : simplexChord n < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal
    (simplexChord_pos n).le hcfin).mp hc
  have hcont : ContinuousAt (fun θ : ℝ => 2 * Real.sin (θ / 2)) (simplexAngle n) := by fun_prop
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hcont _ (sub_pos.mpr hc')
  have h0 : 0 ≤ simplexAngle n := Real.arccos_nonneg _
  have hlt : modDisc f < ENNReal.ofReal (simplexAngle n + η / 2) := by
    rw [hmod]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨α, hα, hs⟩ := exists_scale_of_modDisc_lt f hlt
  refine lt_of_le_of_lt (modDisc_le_of_local F fun x => ?_) hcb
  have hopen : (fun y : Sphere (n + 1) => GeoSphere.ofSphere y) ⁻¹' ball (GeoSphere.ofSphere x)
      (α / 2) ∈ 𝓝 x :=
    (GeoSphere.homeomorph (n + 1)).symm.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hα))
  refine ⟨_, hopen, ediam_image_le_iff.mpr fun y hy z hz => ?_⟩
  have hyz : dist (GeoSphere.ofSphere y) (GeoSphere.ofSphere z) ≤ α := by
    have := dist_triangle_right (GeoSphere.ofSphere y) (GeoSphere.ofSphere z)
      (GeoSphere.ofSphere x)
    rw [mem_preimage, mem_ball] at hy hz
    linarith
  have h1 := hs _ _ hyz
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
  rw [edist_dist]
  refine (ENNReal.ofReal_le_iff_le_toReal hcfin).mpr ?_
  rw [GeoSphere.chord_eq_two_mul_sin]
  set θ₀ := Rips.θ (F y) (F z) with hθ
  have hθ1 : θ₀ < simplexAngle n + η / 2 := h1
  have hθp : θ₀ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hθ0 : 0 ≤ θ₀ := InnerProductGeometry.angle_nonneg _ _
  by_cases hcase : θ₀ ≤ simplexAngle n
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := θ₀ / 2) (y := simplexAngle n / 2)
      (by linarith) (by linarith [show simplexAngle n ≤ Real.pi from Real.arccos_le_pi _])
      (by linarith)
    linarith [two_mul_sin_simplexAngle n]
  · have := hηc (x := θ₀) (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith)
    rw [Real.dist_eq, two_mul_sin_simplexAngle] at this
    linarith [(abs_lt.mp this).2]

/-! ### Functions fixing a closed subset -/

/-- The topological part of **Corollary 4** of L. E. Dubins and G. Schwarz, *Equidiscontinuity of
Borsuk–Ulam functions* (1981): let `A` be a closed subset of a compact metric space `X` such that
some continuous map `A → Sⁿ` has no continuous extension to `X`. Then there is `t > 0` such that
every function `X → A` that fixes `A` pointwise has modulus of discontinuity at least `t`. In the
paper `X` is a triangulable manifold and `A` its boundary. -/
theorem exists_pos_le_modDisc_of_fixing {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
    {A : Set X} (hA : IsClosed A) (h : C(A, Sphere n))
    (hno : ¬ ∃ g : C(X, Sphere n), ∀ a : A, g a = h a) :
    ∃ t : ℝ, 0 < t ∧ ∀ f : X → A, (∀ a : A, f a = a) → ENNReal.ofReal t ≤ modDisc f := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  obtain ⟨t, ht, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.continuous) (simplexChord n / 2)
    (half_pos (simplexChord_pos n))
  refine ⟨t, ht, fun f hf => ?_⟩
  by_contra! hlt
  obtain ⟨α, hα, hs⟩ := exists_scale_of_modDisc_lt f hlt
  have hle : modDisc (h ∘ f) ≤ ENNReal.ofReal (simplexChord n / 2) := by
    refine modDisc_le_of_local _ fun x => ⟨ball x (α / 2), ball_mem_nhds _ (half_pos hα), ?_⟩
    refine ediam_image_le_iff.mpr fun y hy z hz => ?_
    have hyz : dist y z ≤ α := by
      have := dist_triangle_right y z x
      rw [mem_ball] at hy hz
      linarith
    have h1 := hs y z hyz
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht] at h1
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hu h1).le
  have h2 := (simplexChord_le_modDisc_of_not_extendable hA h hno (F := h ∘ f)
    fun a => by simp [hf a]).trans hle
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos (simplexChord_pos n)).le] at h2
  linarith [simplexChord_pos n]

end TopComb
