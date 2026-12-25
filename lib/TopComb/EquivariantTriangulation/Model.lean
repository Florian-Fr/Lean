module

public import TopComb.EquivariantTriangulation.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

/-!
# Polyhedral models of a smooth manifold with a finite group action

Let a finite group `G` act smoothly on a compact smooth manifold `X`. The spaces `G → W`, with `G`
acting by translation (`shift`), are the linear `G`-spaces in which polyhedral models of
parts of `X` are built.

* `IsModel f P T`: the set `P` is a `G`-invariant compact polyhedron in `G → W`, the map `T` from
  `P` to `X` is equivariant, all smooth functions on `X` pull back to limits of PL maps in the
  Lipschitz norm, `T` does not decrease distances by more than a constant factor, and the given
  function `f` pulls back to a PL function.
* `SliceDatum`: an equivariant chart around a point with stabiliser `H`, with an `H`-invariant
  polytope in its target, in which the given function `f` is affine.
* `SliceDatum.exists_cutoff`, `SliceDatum.contDiff_extend`, `SliceDatum.contMDiff_localCoord`:
  invariant cut-off functions and extension by zero of functions read in the chart.
-/

open Set Metric Geometry TauCeti Module Filter Topology
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

/-! ### Translation in `G → W` -/

section Shift

variable {G W V F : Type*} [Group G] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The left translation by `g` on `G → W`. -/
def shift (g : G) : (G → W) →L[ℝ] (G → W) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (g⁻¹ * a)

@[simp]
theorem shift_apply (g : G) (x : G → W) (a : G) : shift g x a = x (g⁻¹ * a) := rfl

@[simp]
theorem shift_one (x : G → W) : shift 1 x = x := by ext a; simp

@[simp]
theorem shift_shift (g h : G) (x : G → W) : shift g (shift h x) = shift (g * h) x := by
  ext a; simp [mul_assoc]

theorem norm_shift_sub_le [Fintype G] (g : G) (x y : G → W) : ‖shift g x - shift g y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (x - y) (g⁻¹ * a)

/-- Finite sums of PL maps are PL. -/
theorem isPLOn_sum {ι : Type*} (s : Finset ι) {f : ι → V → F} {P : Set V}
    (hf : ∀ i ∈ s, TauCeti.IsPLOn (f i) P) : TauCeti.IsPLOn (fun x => ∑ i ∈ s, f i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MW.LinearFrame.Cap.isPLOn_const (0 : F) P
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact MW.LinearFrame.Cap.isPLOn_add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- A map into a finite product is PL if its components are. -/
theorem isPLOn_pi_of_forall {ι : Type*} [Fintype ι] {f : V → ι → F} {P : Set V}
    (hf : ∀ i, TauCeti.IsPLOn (fun x => f x i) P) : TauCeti.IsPLOn f P := by
  classical
  refine (isPLOn_sum Finset.univ fun i _ => (MW.LinearFrame.Cap.isPLOn_clm
    (ContinuousLinearMap.single ℝ (fun _ : ι => F) i) univ).comp (hf i)
      fun _ _ => mem_univ _).congr fun x _ => ?_
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end Shift

/-! ### Sums over a subgroup -/

section SubgroupSum

variable {G : Type*} [Group G] [Fintype G]

open Classical in
/-- The elements of a subgroup, as a finite subset of the group. -/
noncomputable def elems (H : Subgroup G) : Finset G := Finset.univ.filter (· ∈ H)

@[simp]
theorem mem_elems {H : Subgroup G} {g : G} : g ∈ elems H ↔ g ∈ H := by simp [elems]

theorem card_elems_pos (H : Subgroup G) : 0 < (elems H).card :=
  Finset.card_pos.2 ⟨1, mem_elems.2 H.one_mem⟩

theorem sum_elems_mul_left {M : Type*} [AddCommMonoid M] {H : Subgroup G} {h : G} (hh : h ∈ H)
    (F : G → M) : ∑ g ∈ elems H, F (h * g) = ∑ g ∈ elems H, F g :=
  Finset.sum_equiv (Equiv.mulLeft h) (fun g => by simp [H.mul_mem_cancel_left hh])
    fun g _ => rfl

theorem sum_elems_mul_right {M : Type*} [AddCommMonoid M] {H : Subgroup G} {h : G} (hh : h ∈ H)
    (F : G → M) : ∑ g ∈ elems H, F (g * h) = ∑ g ∈ elems H, F g :=
  Finset.sum_equiv (Equiv.mulRight h) (fun g => by simp [H.mul_mem_cancel_right hh])
    fun g _ => rfl

/-- The sum over the group of a function that is constant on one left coset of `H` and vanishes on
its complement. -/
theorem sum_eq_card_elems_smul {M : Type*} [AddCommMonoid M] (H : Subgroup G) (g₀ : G) (F : G → M)
    (c : M) (h1 : ∀ h ∈ H, F (g₀ * h) = c) (h0 : ∀ h ∉ H, F (g₀ * h) = 0) :
    ∑ g, F g = (elems H).card • c := by
  classical
  rw [← Equiv.sum_comp (Equiv.mulLeft g₀) F]
  simp only [Equiv.coe_mulLeft]
  rw [← Finset.sum_subset (Finset.subset_univ (elems H))
    fun g _ hg => h0 g fun h => hg (mem_elems.2 h),
    Finset.sum_congr rfl fun g hg => h1 g (mem_elems.1 hg), Finset.sum_const]

end SubgroupSum

/-! ### Sums of increments of finitely many functions -/

section Gauge

variable {X : Type*}

/-- The sum of the increments of the functions of a list between two points. -/
def gauge (l : List (X → ℝ)) (z t : X) : ℝ := (l.map fun θ => |θ z - θ t|).sum

@[simp]
theorem gauge_nil (z t : X) : gauge [] z t = 0 := rfl

@[simp]
theorem gauge_cons (θ : X → ℝ) (l : List (X → ℝ)) (z t : X) :
    gauge (θ :: l) z t = |θ z - θ t| + gauge l z t := by simp [gauge]

@[simp]
theorem gauge_append (l l' : List (X → ℝ)) (z t : X) :
    gauge (l ++ l') z t = gauge l z t + gauge l' z t := by simp [gauge]

theorem gauge_nonneg (l : List (X → ℝ)) (z t : X) : 0 ≤ gauge l z t :=
  List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨θ, -, rfl⟩; exact abs_nonneg _)

theorem gauge_self (l : List (X → ℝ)) (z : X) : gauge l z z = 0 := by
  induction l with
  | nil => rfl
  | cons θ l ih => simp [ih]

theorem gauge_comm (l : List (X → ℝ)) (z t : X) : gauge l z t = gauge l t z := by
  induction l with
  | nil => rfl
  | cons θ l ih => simp [ih, abs_sub_comm]

theorem abs_sub_le_gauge {l : List (X → ℝ)} {θ : X → ℝ} (h : θ ∈ l) (z t : X) :
    |θ z - θ t| ≤ gauge l z t := by
  induction l with
  | nil => simp at h
  | cons η l ih =>
    rw [gauge_cons]
    rcases List.mem_cons.1 h with rfl | h
    · linarith [gauge_nonneg l z t]
    · linarith [ih h, abs_nonneg (η z - η t)]

end Gauge

/-! ### Models -/

variable {G E X W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]

section Models

variable [Fintype G]

variable (E) in
/-- A **polyhedral model** of a part of the `G`-manifold `X`: a `G`-invariant compact polyhedron
`P` in `G → W` with an equivariant map `T` to `X` along which all smooth functions pull back to
limits of PL maps in the Lipschitz norm, with a lower bound for the increments of `T`, and such that
the given function `f` pulls back to a PL function. -/
structure IsModel (f : X → ℝ) (P : Set (G → W)) (T : (G → W) → X) : Prop where
  /-- The set is a compact polyhedron. -/
  poly : IsCompactPolyhedron P
  /-- The set is invariant. -/
  shift_mem : ∀ g : G, ∀ x ∈ P, shift g x ∈ P
  /-- The map is equivariant. -/
  map_shift : ∀ g : G, ∀ x ∈ P, T (shift g x) = g • T x
  /-- Smooth functions pull back to limits of PL maps. -/
  limit : ∀ θ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ → IsPLLimitOn P (θ ∘ T)
  /-- Distances in `P` are bounded by the increments of finitely many smooth functions. -/
  anti : ∃ l : List (X → ℝ), (∀ θ ∈ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) ∧
    ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ ≤ gauge l (T x) (T y)
  /-- The function `f` pulls back to a PL function. -/
  height : TauCeti.IsPLOn (f ∘ T) P

theorem isModel_empty [FiniteDimensional ℝ W] (f : X → ℝ) (T : (G → W) → X) : IsModel E f ∅ T where
  poly := isCompactPolyhedron_empty
  shift_mem _ _ h := h.elim
  map_shift _ _ h := h.elim
  limit _ _ := fun _ _ => ⟨fun _ => 0, MW.LinearFrame.Cap.isPLOn_const 0 _, fun _ h => h.elim⟩
  anti := ⟨[], by simp, fun _ h => h.elim⟩
  height := (MW.LinearFrame.Cap.isPLOn_const (0 : ℝ) ∅).congr fun _ h => h.elim

namespace IsModel

variable {f : X → ℝ} {P : Set (G → W)} {T : (G → W) → X}

theorem injOn (h : IsModel E f P T) : InjOn T P := by
  obtain ⟨l, -, hl⟩ := h.anti
  intro x hx y hy hxy
  have := hl x hx y hy
  rw [hxy, gauge_self] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- A map into a finite-dimensional space that is smooth on `X` pulls back to a limit of PL maps. -/
theorem limit_vector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : IsModel E f P T) {θ : X → F} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ θ) :
    IsPLLimitOn P (θ ∘ T) :=
  IsPLLimitOn.of_forall_dual fun φ => h.limit (φ ∘ θ) (φ.contDiff.contMDiff.comp hθ)

theorem shift_mem_iff (h : IsModel E f P T) (g : G) (x : G → W) : shift g x ∈ P ↔ x ∈ P :=
  ⟨fun hx => by simpa using h.shift_mem g⁻¹ _ hx, h.shift_mem g x⟩

/-- Precomposition with a translation. -/
theorem limit_comp_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] (h : IsModel E f P T) {u : (G → W) → F} (hu : IsPLLimitOn P u) (g : G) :
    IsPLLimitOn P fun x => u (shift g x) :=
  hu.comp_isPLOn h.poly (MW.LinearFrame.Cap.isPLOn_clm (shift g) P) (h.shift_mem g)

section Topology

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- The map of a model is continuous. -/
theorem continuousOn [FiniteDimensional ℝ W] (h : IsModel E f P T) : ContinuousOn T P := by
  intro x hx
  rw [ContinuousWithinAt, _root_.tendsto_nhds]
  intro U hU hxU
  obtain ⟨θ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤)
    (isClosed_singleton (x := T x)) (t := U) (by rwa [hU.interior_eq, singleton_subset_iff])
  have hc : ContinuousWithinAt (θ ∘ T) P x :=
    (h.limit θ θ.contMDiff).continuousOn h.poly x hx
  have h1x : θ (T x) = 1 := h1.self_of_nhdsSet _ rfl
  have : ∀ᶠ y in 𝓝[P] x, (0 : ℝ) < θ (T y) :=
    hc.eventually (lt_mem_nhds (by simp only [Function.comp_apply, h1x]; exact one_pos))
  filter_upwards [this] with y hy
  exact not_not.1 fun hyU => hy.ne' (h0 _ hyU)

/-- The image of a model is compact. -/
theorem isCompact_image [FiniteDimensional ℝ W] (h : IsModel E f P T) : IsCompact (T '' P) :=
  h.poly.isCompact.image_of_continuousOn h.continuousOn

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [CompactSpace X] in
/-- The inverse of the map of a model is continuous. -/
theorem continuousOn_invFunOn (h : IsModel E f P T) :
    ContinuousOn (Function.invFunOn T P) (T '' P) := by
  obtain ⟨l, hl, hd⟩ := h.anti
  have hcont : ∀ z, Continuous fun t => gauge l t z := by
    intro z
    clear hd
    induction l with
    | nil => simpa using continuous_const
    | cons θ l ih =>
      simp only [gauge_cons]
      exact ((((hl θ (by simp)).continuous.sub continuous_const).abs).add
        (ih fun η hη => hl η (by simp [hη])))
  rintro _ ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun t => gauge l t (T x)) (𝓝[T '' P] (T x)) (𝓝 0) := by
    have := (hcont (T x)).tendsto (T x)
    rw [gauge_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨y, hy, rfl⟩ := ht
  rw [h.injOn.leftInvOn_invFunOn hx, h.injOn.leftInvOn_invFunOn hy]
  exact hd y hy x hx

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [CompactSpace X] in
theorem smul_mem_image (h : IsModel E f P T) (g : G) {z : X} (hz : z ∈ T '' P) :
    g • z ∈ T '' P := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨shift g x, h.shift_mem g x hx, h.map_shift g x hx⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [CompactSpace X] in
theorem smul_mem_interior_image (h : IsModel E f P T) (hG : ∀ g : G, Continuous fun z : X => g • z)
    (g : G) {z : X} (hz : z ∈ interior (T '' P)) : g • z ∈ interior (T '' P) := by
  refine mem_interior.2 ⟨(fun z => g⁻¹ • z) ⁻¹' interior (T '' P), fun t ht => ?_,
    isOpen_interior.preimage (hG g⁻¹), by simpa using hz⟩
  simpa using h.smul_mem_image g (interior_subset ht)

end Topology

end IsModel

end Models

/-! ### Slice data -/

variable (G E) in
/-- A **slice datum** for the `G`-manifold `X` and the function `f`: a chart `e` of `X` whose
source meets its translate by `g` only if `g` belongs to the subgroup `H`, which acts linearly in
the chart, an `H`-invariant polytope in the target, spanned by `verts`, and an affine expression of
`f` in the chart. The vector `v` is a direction in which `f` increases with rate one, or `f` is
constant. -/
structure SliceDatum (f : X → ℝ) where
  /-- The subgroup. -/
  H : Subgroup G
  /-- The linear action of the subgroup; the values at other elements are not used. -/
  σ : G → E →L[ℝ] E
  /-- The chart. -/
  e : OpenPartialHomeomorph X E
  /-- The chart is smooth. -/
  smooth_e : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source
  /-- The inverse of the chart is smooth. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target
  σ_one : ∀ y, σ 1 y = y
  σ_mul : ∀ h ∈ H, ∀ h' ∈ H, ∀ y, σ (h * h') y = σ h (σ h' y)
  smul_mem : ∀ h ∈ H, ∀ z ∈ e.source, h • z ∈ e.source
  e_smul : ∀ h ∈ H, ∀ z ∈ e.source, e (h • z) = σ h (e z)
  mem_H : ∀ g : G, ∀ z ∈ e.source, g • z ∈ e.source → g ∈ H
  /-- The points spanning the polytope. -/
  verts : Finset E
  hull_subset : convexHull ℝ (verts : Set E) ⊆ e.target
  σ_mem_hull : ∀ h ∈ H, ∀ y ∈ convexHull ℝ (verts : Set E), σ h y ∈ convexHull ℝ (verts : Set E)
  /-- The linear part of `f` in the chart. -/
  L : E →L[ℝ] ℝ
  /-- The constant part of `f` in the chart. -/
  b : ℝ
  /-- The direction used to correct the values of `f`. -/
  v : E
  L_σ : ∀ h ∈ H, ∀ y, L (σ h y) = L y
  σ_v : ∀ h ∈ H, σ h v = v
  L_mul : ∀ y, L y * L v = L y
  height : ∀ z ∈ e.source, f z = L (e z) + b

namespace SliceDatum

variable {f : X → ℝ} (S : SliceDatum G E f)

/-- The polytope of the slice datum. -/
def hull : Set E := convexHull ℝ (S.verts : Set E)

/-- The part of the manifold that corresponds to the polytope. -/
def cap : Set X := S.e.symm '' S.hull

theorem isCompact_hull : IsCompact S.hull := S.verts.finite_toSet.isCompact_convexHull ℝ

theorem isCompact_cap : IsCompact S.cap :=
  S.isCompact_hull.image_of_continuousOn (S.e.continuousOn_symm.mono S.hull_subset)

theorem cap_subset : S.cap ⊆ S.e.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact S.e.map_target (S.hull_subset hy)

theorem σ_mem_target {h : G} (hh : h ∈ S.H) {y : E} (hy : y ∈ S.e.target) :
    S.σ h y ∈ S.e.target := by
  have := S.e.map_source (S.smul_mem h hh _ (S.e.map_target hy))
  rwa [S.e_smul h hh _ (S.e.map_target hy), S.e.right_inv hy] at this

theorem symm_σ {h : G} (hh : h ∈ S.H) {y : E} (hy : y ∈ S.e.target) :
    S.e.symm (S.σ h y) = h • S.e.symm y := by
  have h1 := S.e_smul h hh _ (S.e.map_target hy)
  rw [S.e.right_inv hy] at h1
  rw [← h1, S.e.left_inv (S.smul_mem h hh _ (S.e.map_target hy))]

theorem smul_mem_cap {h : G} (hh : h ∈ S.H) {z : X} (hz : z ∈ S.cap) : h • z ∈ S.cap := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨S.σ h y, S.σ_mem_hull h hh y hy, S.symm_σ hh (S.hull_subset hy)⟩

theorem mem_cap_iff {z : X} (hz : z ∈ S.e.source) : z ∈ S.cap ↔ S.e z ∈ S.hull := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [S.e.right_inv (S.hull_subset hy)]
  · exact fun h => ⟨_, h, S.e.left_inv hz⟩

/-! ### Cut-off functions -/

/-- **Invariant cut-off functions.** For a compact set `C` in an open set `U`, both invariant under
`H`, there is an `H`-invariant smooth function with values in `[0, 1]` that equals `1` near `C`
and has support in `U`. -/
theorem exists_cutoff [Fintype G] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    [CompactSpace X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) (H : Subgroup G) {C U : Set X}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) (hCH : ∀ h ∈ H, ∀ z ∈ C, h • z ∈ C)
    (hUH : ∀ h ∈ H, ∀ z ∈ U, h • z ∈ U) :
    ∃ μ : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ μ ∧ (∀ z, 0 ≤ μ z ∧ μ z ≤ 1) ∧
      (∀ h ∈ H, ∀ z, μ (h • z) = μ z) ∧ (∀ᶠ z in 𝓝ˢ C, μ z = 1) ∧ tsupport μ ⊆ U := by
  classical
  obtain ⟨m, hm0, hm1, hm⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hU.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCU)
  have hsupp : tsupport m ⊆ U := by
    intro z hz
    by_contra hzU
    exact notMem_tsupport_iff_eventuallyEq.2 (hm0.filter_mono (nhds_le_nhdsSet hzU)) hz
  have hcard : (0 : ℝ) < (elems H).card := by exact_mod_cast card_elems_pos H
  refine ⟨fun z => ((elems H).card : ℝ)⁻¹ * ∑ h ∈ elems H, m (h • z), ?_, fun z => ⟨?_, ?_⟩,
    fun h hh z => ?_, ?_, ?_⟩
  · refine contMDiff_const.mul ?_
    exact contMDiff_finsetSum fun h _ => m.contMDiff.comp (hG h)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => (hm _).1)
  · rw [inv_mul_le_iff₀ hcard, mul_one]
    exact (Finset.sum_le_sum fun h _ => (hm (h • z)).2).trans (by simp)
  · simp only [smul_smul]
    rw [sum_elems_mul_right hh fun g => m (g • z)]
  · have : ∀ᶠ z in 𝓝ˢ C, ∀ h ∈ elems H, m (h • z) = 1 := by
      rw [Finset.eventually_all]
      intro h hh
      exact ((hG h).continuous.tendsto_nhdsSet (hCH h (mem_elems.1 hh))).eventually hm1
    filter_upwards [this] with z hz
    rw [Finset.sum_congr rfl hz]
    simp [hcard.ne']
  · have hK : IsClosed (⋃ h ∈ elems H, (fun z => h • z) ⁻¹' tsupport m) :=
      (elems H).finite_toSet.isClosed_biUnion fun h _ =>
        (isClosed_tsupport m).preimage (hG h).continuous
    refine (closure_minimal ?_ hK).trans ?_
    · intro z hz
      by_contra hz'
      simp only [mem_iUnion, mem_preimage, not_exists] at hz'
      refine hz ?_
      beta_reduce
      rw [Finset.sum_eq_zero fun h hh => image_eq_zero_of_notMem_tsupport (hz' h hh), mul_zero]
    · intro z hz
      obtain ⟨h, hh, hz⟩ := mem_iUnion₂.1 hz
      have := hUH h⁻¹ (H.inv_mem (mem_elems.1 hh)) _ (hsupp hz)
      simpa using this

/-! ### Extension by zero -/

open Classical in
/-- A function on the manifold, read in the chart and extended by zero. -/
noncomputable def extend (φ : X → ℝ) (y : E) : ℝ := if y ∈ S.e.target then φ (S.e.symm y) else 0

theorem extend_of_mem (φ : X → ℝ) {y : E} (hy : y ∈ S.e.target) :
    S.extend φ y = φ (S.e.symm y) := by simp [extend, hy]

theorem extend_e (φ : X → ℝ) {z : X} (hz : z ∈ S.e.source) : S.extend φ (S.e z) = φ z := by
  rw [S.extend_of_mem φ (S.e.map_source hz), S.e.left_inv hz]

/-- Smooth functions with support in the source of the chart extend smoothly. -/
theorem contDiff_extend [CompactSpace X] {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hs : tsupport φ ⊆ S.e.source) : ContDiff ℝ ∞ (S.extend φ) := by
  have hK : IsCompact (S.e '' tsupport φ) :=
    (isClosed_tsupport φ).isCompact.image_of_continuousOn (S.e.continuousOn.mono hs)
  have h1 : ContDiffOn ℝ ∞ (S.extend φ) S.e.target :=
    (hφ.comp_contMDiffOn S.smooth_symm).contDiffOn.congr fun y hy => S.extend_of_mem φ hy
  have h2 : ContDiffOn ℝ ∞ (S.extend φ) (S.e '' tsupport φ)ᶜ := by
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun y hy => ?_
    by_cases hyt : y ∈ S.e.target
    · rw [S.extend_of_mem φ hyt]
      refine image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, S.e.right_inv hyt⟩
    · simp [extend, hyt]
  have hun : S.e.target ∪ (S.e '' tsupport φ)ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ S.e '' tsupport φ
    · obtain ⟨z, hz, rfl⟩ := hy
      exact Or.inl (S.e.map_source (hs hz))
    · exact Or.inr hy
  rw [← contDiffOn_univ, ← hun]
  exact h1.union_of_isOpen h2 S.e.open_target hK.isClosed.isOpen_compl

open Classical in
/-- The chart multiplied by a cut-off function and extended by zero. -/
noncomputable def localCoord (χ : X → ℝ) (z : X) : E := if z ∈ S.e.source then χ z • S.e z else 0

theorem localCoord_of_eq_one {χ : X → ℝ} {z : X} (hz : z ∈ S.e.source) (h1 : χ z = 1) :
    S.localCoord χ z = S.e z := by simp [localCoord, hz, h1]

theorem contMDiff_localCoord {χ : X → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ S.e.source) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (S.localCoord χ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (S.localCoord χ) S.e.source :=
    (hχ.contMDiffOn.smul S.smooth_e).congr fun z hz => by simp [localCoord, hz]
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (S.localCoord χ) (tsupport χ)ᶜ := by
    refine (contMDiffOn_const (c := (0 : E))).congr fun z hz => ?_
    simp [localCoord, image_eq_zero_of_notMem_tsupport hz]
  refine contMDiff_of_contMDiffOn_union_of_isOpen h1 h2 ?_ S.e.open_source
    (isClosed_tsupport χ).isOpen_compl
  exact eq_univ_of_forall fun z => (em (z ∈ tsupport χ)).imp (fun h => hs h) id

end SliceDatum

end TopComb.EquivariantTriangulation
