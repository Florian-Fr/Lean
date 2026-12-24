module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

/-!
# A convex body with a facet is a ball with a hemisphere

Let `P` be a compact convex set with nonempty interior in a real vector space of dimension `n + 1`,
and let `F` be a facet of `P`: the intersection of `P` with a supporting hyperplane, such that `F`
has nonempty interior in this hyperplane. Then there is a homeomorphism from `P` to the closed unit
ball of `ℝⁿ⁺¹` that takes `F` to the closed hemisphere of the points with `0 ≤ x₀`, the interior of
`P` to the open ball and the interior of `F` in the hyperplane to the open hemisphere
(`TopComb.exists_homeomorph_closedBall_of_facet`). In particular all these pairs `(P, F)` are
homeomorphic.

Proof. Move an interior point of `P` to the origin, such that the hyperplane is `l = 1` for a linear
form `l`, and let `q` be a point in the interior of `F`. Let `g` be the gauge of the cylinder over
`F` in the direction `q`. The map `x ↦ x - g(x) q` is a homeomorphism that commutes with the
multiplication by nonnegative numbers and takes the cone over `F` to the half-space `0 ≤ l`. The
statement follows by scaling each ray.
-/

open Set Metric Topology Module

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `P` be a compact convex neighbourhood of `0` and `T` a homeomorphism of `E` to a normed
space that commutes with the multiplication by nonnegative numbers. Scaling of the rays turns `T`
into a homeomorphism from `P` to the closed unit ball. -/
theorem exists_homeomorph_closedBall_of_gauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set E} (hP : Convex ℝ P) (hPc : IsCompact P) (h₀ : P ∈ 𝓝 0) (T : E ≃ₜ V)
    (hT : ∀ (r : ℝ) x, 0 ≤ r → T (r • x) = r • T x) :
    ∃ h : P ≃ₜ closedBall (0 : V) 1,
      ∀ x : P, (h x : V) = (gauge P x / ‖T x‖) • T x ∧ ‖(h x : V)‖ = gauge P x := by
  have hT₀ : T 0 = 0 := by simpa using hT 0 0 le_rfl
  have hT₀' : ∀ x, T x = 0 ↔ x = 0 := fun x => by rw [← hT₀, T.injective.eq_iff]
  have hg : Continuous (gauge P) := continuous_gauge hP h₀
  have hpos : ∀ x : E, x ≠ 0 → 0 < gauge P x := fun x hx =>
    (gauge_pos (absorbent_nhds_zero h₀) (NormedSpace.isVonNBounded_of_isBounded ℝ
      hPc.isBounded)).mpr hx
  let f : E → V := fun x => (gauge P x / ‖T x‖) • T x
  have hfn : ∀ x, ‖f x‖ = gauge P x := by
    intro x
    by_cases hx : x = 0
    · simp [f, hx, hT₀]
    · have : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (hT₀' x).mp hx)
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ this, Real.norm_of_nonneg
        (gauge_nonneg x)]
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have h0 : f 0 = 0 := by simp [f, hT₀]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hfn]
      simpa using hg.tendsto 0
    · exact ((hg.continuousAt.div T.continuous.norm.continuousAt
        (norm_ne_zero_iff.mpr (mt (hT₀' x).mp hx))).smul T.continuous.continuousAt)
  have hmem : ∀ x, x ∈ P ↔ gauge P x ≤ 1 := fun x => by
    rw [gauge_le_one_iff_mem_closure hP h₀, hPc.isClosed.closure_eq]
  have hinj : Function.Injective f := by
    intro x y hxy
    have hn : gauge P x = gauge P y := by rw [← hfn, hxy, hfn]
    by_cases hx : x = 0
    · by_contra hne
      have := hpos y fun hy => hne (hx.trans hy.symm)
      rw [← hn, hx, gauge_zero] at this
      exact this.false
    have hy : y ≠ 0 := fun hy => (hpos x hx).ne' (by rw [hn, hy, gauge_zero])
    have hα : 0 < gauge P x / ‖T x‖ := div_pos (hpos x hx)
      (norm_pos_iff.mpr (mt (hT₀' x).mp hx))
    have hβ : 0 < gauge P y / ‖T y‖ := div_pos (hpos y hy)
      (norm_pos_iff.mpr (mt (hT₀' y).mp hy))
    have h : (gauge P x / ‖T x‖) • x = (gauge P y / ‖T y‖) • y := T.injective <| by
      rw [hT _ _ hα.le, hT _ _ hβ.le]
      exact hxy
    have hab : gauge P x / ‖T x‖ = gauge P y / ‖T y‖ := by
      have h' := congrArg (gauge P) h
      rw [gauge_smul_of_nonneg hα.le, gauge_smul_of_nonneg hβ.le, smul_eq_mul, smul_eq_mul] at h'
      exact mul_right_cancel₀ (hpos x hx).ne' (h'.trans (by rw [hn]))
    rw [hab] at h
    exact smul_right_injective E hβ.ne' h
  let F : P → closedBall (0 : V) 1 := fun x =>
    ⟨f x, mem_closedBall_zero_iff.mpr ((hfn x).trans_le ((hmem x).mp x.2))⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    rw [mem_closedBall_zero_iff] at hy
    by_cases hy₀ : y = 0
    · refine ⟨⟨0, mem_of_mem_nhds h₀⟩, Subtype.ext ?_⟩
      simp [F, f, hT₀, hy₀]
    have hu : T.symm y ≠ 0 := fun h => hy₀ (by rw [← T.apply_symm_apply y, h, hT₀])
    have hgu := hpos _ hu
    have hr : 0 < ‖y‖ / gauge P (T.symm y) := div_pos (norm_pos_iff.mpr hy₀) hgu
    have hgx : gauge P ((‖y‖ / gauge P (T.symm y)) • T.symm y) = ‖y‖ := by
      rw [gauge_smul_of_nonneg hr.le, smul_eq_mul, div_mul_cancel₀ _ hgu.ne']
    refine ⟨⟨(‖y‖ / gauge P (T.symm y)) • T.symm y, (hmem _).mpr (hgx.trans_le hy)⟩,
      Subtype.ext ?_⟩
    change (gauge P ((‖y‖ / gauge P (T.symm y)) • T.symm y) /
      ‖T ((‖y‖ / gauge P (T.symm y)) • T.symm y)‖) • T ((‖y‖ / gauge P (T.symm y)) • T.symm y) = y
    rw [hgx, hT _ _ hr.le, T.apply_symm_apply, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
    rw [show ‖y‖ / (‖y‖ / gauge P (T.symm y) * ‖y‖) * (‖y‖ / gauge P (T.symm y)) = 1 by
      field_simp, one_smul]
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc
  have hFc : Continuous F := (hf.comp continuous_subtype_val).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) hFc,
    fun x => ⟨rfl, hfn x⟩⟩

/-- In a real vector space of dimension `n + 1`, a linear form that is not zero is the first
coordinate in some system of linear coordinates. -/
theorem exists_continuousLinearEquiv_of_finrank_succ [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n + 1) (l : E →L[ℝ] ℝ) {q : E} (hq : l q = 1) :
    ∃ A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)), ∀ x, A x 0 = l x := by
  let N : Submodule ℝ E := LinearMap.ker (l : E →ₗ[ℝ] ℝ)
  have hN : finrank ℝ N = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (l : E →ₗ[ℝ] ℝ)
    have hs : LinearMap.range (l : E →ₗ[ℝ] ℝ) = ⊤ := LinearMap.range_eq_top.mpr fun r =>
      ⟨r • q, by simp [hq]⟩
    rw [hs, finrank_top, finrank_self, hn] at h
    change finrank ℝ (LinearMap.ker (l : E →ₗ[ℝ] ℝ)) = n
    omega
  let b : Basis (Fin (n + 1)) ℝ E := Basis.mkFinCons q (finBasisOfFinrankEq ℝ N hN)
    (fun c x hx h => by
      have hx : l x = 0 := hx
      have := congrArg l h
      simpa [hq, hx] using this)
    (fun z => ⟨-l z, by simp [N, hq]⟩)
  refine ⟨b.equivFunL.trans (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm, fun x => ?_⟩
  change b.equivFun x 0 = l x
  have hx := congrArg l (b.sum_equivFun x)
  rw [← hx, map_sum, Fin.sum_univ_succ]
  have h0 : b 0 = q := by simp [b]
  have hs : ∀ i : Fin n, l (b i.succ) = 0 := fun i => by
    have : b i.succ = (finBasisOfFinrankEq ℝ N hN i : E) := by simp [b]
    rw [this]
    exact (finBasisOfFinrankEq ℝ N hN i).2
  simp [h0, hs, hq]

/-- The case of `exists_homeomorph_closedBall_of_facet` in which the given interior point is the
origin and the hyperplane is `l = 1`. -/
private theorem exists_homeomorph_closedBall_of_facet_aux [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n + 1) {P : Set E} (hP : Convex ℝ P) (hPc : IsCompact P) (h₀ : P ∈ 𝓝 0)
    {l : E →L[ℝ] ℝ} (hl : ∀ x ∈ P, l x ≤ 1) {q : E} (hq : l q = 1)
    (hqP : ∃ U ∈ 𝓝 q, U ∩ {x | l x = 1} ⊆ P) :
    ∃ h : P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ x : P,
      ((x : E) ∈ interior P ↔ ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) ∧
      (l x = 1 ↔ ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
        0 ≤ (h x : EuclideanSpace ℝ (Fin (n + 1))) 0) ∧
      ((l x = 1 ∧ ∃ U ∈ 𝓝 (x : E), U ∩ {y | l y = 1} ⊆ P) ↔
        ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
          0 < (h x : EuclideanSpace ℝ (Fin (n + 1))) 0) := by
  -- The cylinder over the facet in the direction `q`, and its gauge.
  let c : E → E := fun x => q + (x - l x • q)
  have hc : Continuous c := by fun_prop
  have hcl : ∀ x, l (c x) = 1 := fun x => by simp [c, hq]
  have hc₁ : ∀ x, l x = 1 → c x = x := fun x hx => by simp [c, hx]
  let G : Set E := c ⁻¹' P
  have hG : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    have := hP hx hy ha hb hab
    have h' : c (a • x + b • y) = a • c x + b • c y := by
      obtain rfl : b = 1 - a := by linarith
      simp only [c, map_add, map_smul, smul_eq_mul]
      module
    change c _ ∈ P
    rwa [h']
  -- A point of the hyperplane is in the interior of the cylinder if and only if it is in the
  -- interior of the facet.
  have hGi : ∀ x, l x = 1 → (G ∈ 𝓝 x ↔ ∃ U ∈ 𝓝 x, U ∩ {y | l y = 1} ⊆ P) := by
    intro x hx
    constructor
    · intro h
      exact ⟨G, h, fun y ⟨hy, hly⟩ => by
        have hy : c y ∈ P := hy
        rwa [hc₁ y hly] at hy⟩
    · rintro ⟨U, hU, hUP⟩
      have : c ⁻¹' U ∈ 𝓝 x := hc.continuousAt.preimage_mem_nhds (by rwa [hc₁ x hx])
      exact Filter.mem_of_superset this fun y hy => hUP ⟨hy, hcl y⟩
  have hG₀ : G ∈ 𝓝 0 := by
    obtain ⟨U, hU, hUP⟩ := hqP
    have : c ⁻¹' U ∈ 𝓝 0 := hc.continuousAt.preimage_mem_nhds (by simpa [c] using hU)
    exact Filter.mem_of_superset this fun y hy => hUP ⟨hy, hcl y⟩
  let g : E → ℝ := gauge G
  have hg : Continuous g := continuous_gauge hG hG₀
  have hgs : ∀ (r : ℝ) x, 0 ≤ r → g (r • x) = r * g x := fun r x hr =>
    gauge_smul_of_nonneg hr x
  have hgq : ∀ (r : ℝ) x, g (x + r • q) = g x := by
    intro r x
    have hmem : ∀ (s : ℝ), s⁻¹ • (x + r • q) ∈ G ↔ s⁻¹ • x ∈ G := fun s => by
      have : c (s⁻¹ • (x + r • q)) = c (s⁻¹ • x) := by
        simp only [c, map_add, map_smul, smul_eq_mul, hq]
        module
      change c _ ∈ P ↔ c _ ∈ P
      rw [this]
    simp only [g, gauge_def', hmem]
  -- The homeomorphism that takes the cone over the facet to a half-space.
  let ψ : E ≃ₜ E :=
    { toFun := fun x => x - g x • q
      invFun := fun x => x + g x • q
      left_inv := fun x => by
        have : g (x - g x • q) = g x := by
          rw [sub_eq_add_neg, ← neg_smul, hgq]
        simp [this]
      right_inv := fun x => by simp [hgq]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hψ : ∀ x, ψ x = x - g x • q := fun _ => rfl
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_finrank_succ hn l hq
  let T : E ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) := ψ.trans A.toHomeomorph
  have hTA : ∀ x, T x = A (ψ x) := fun _ => rfl
  have hT₀ : ∀ x, T x 0 = l x - g x := fun x => by
    rw [hTA, hA, hψ]
    simp [hq]
  obtain ⟨h, hh⟩ := exists_homeomorph_closedBall_of_gauge hP hPc h₀ T fun r x hr => by
    rw [hTA, hTA, hψ, hψ, hgs r x hr, ← map_smul, smul_sub, smul_smul]
  have hi : ∀ x, x ∈ interior P ↔ gauge P x < 1 := fun x =>
    (gauge_lt_one_iff_mem_interior hP h₀).symm
  have hle : ∀ x ∈ P, gauge P x ≤ 1 := fun x hx => gauge_le_one_of_mem hx
  have habs : Absorbent ℝ P := absorbent_nhds_zero h₀
  -- The points of the facet.
  have key : ∀ x ∈ P, l x = 1 ↔ gauge P x = 1 ∧ g x ≤ l x := by
    intro x hx
    constructor
    · intro hlx
      refine ⟨(hle x hx).antisymm (not_lt.mp fun hlt => ?_), ?_⟩
      · obtain ⟨r, hr₀, hr₁, y, hy, rfl⟩ := exists_lt_of_gauge_lt habs hlt
        have h' := hl y hy
        rw [map_smul, smul_eq_mul] at hlx
        nlinarith
      · rw [hlx]
        refine gauge_le_one_of_mem (?_ : c x ∈ P)
        rwa [hc₁ x hlx]
    · rintro ⟨hx₁, hgx⟩
      refine (hl x hx).antisymm (not_lt.mp fun hlt => ?_)
      have hgx₀ : 0 ≤ g x := gauge_nonneg x
      -- For `l x < s`, the point `s⁻¹ (x + (s - l x) q)` belongs to the facet.
      have hs : ∀ s, l x < s → gauge P (x + (s - l x) • q) ≤ s := by
        intro s hs
        have hs₀ : 0 < s := (hgx₀.trans hgx).trans_lt hs
        obtain ⟨r, hr₀, hrs, y, hy, rfl⟩ :=
          exists_lt_of_gauge_lt (absorbent_nhds_zero hG₀) (hgx.trans_lt hs)
        have hy' : (r / s) • y ∈ G := by
          have h0 : (0 : E) ∈ G := mem_of_mem_nhds hG₀
          have := hG hy h0 (a := r / s) (b := 1 - r / s) (by positivity)
            (sub_nonneg.mpr ((div_le_one hs₀).mpr hrs.le)) (by ring)
          simpa using this
        refine gauge_le_of_mem hs₀.le ⟨_, hy', ?_⟩
        simp only [c, map_smul, smul_eq_mul]
        match_scalars <;> field_simp
        ring
      have hlim : Filter.Tendsto (fun s : ℝ => gauge P (x + (s - l x) • q)) (𝓝[>] (l x))
          (𝓝 (gauge P x)) := by
        have hcont : Continuous fun s : ℝ => gauge P (x + (s - l x) • q) :=
          (continuous_gauge hP h₀).comp (by fun_prop)
        have := hcont.tendsto (l x)
        rw [sub_self, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hle' : gauge P x ≤ l x := le_of_tendsto_of_tendsto hlim
        (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin hs)
      linarith
  refine ⟨h, fun x => ?_⟩
  obtain ⟨hx, hxn⟩ := hh x
  have hx0 : (h x : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      gauge P x / ‖T x‖ * (l x - g x) := by
    rw [hx, ← hT₀]
    rfl
  have hpos : gauge P x = 1 → 0 < gauge P x / ‖T x‖ := fun h₁ => by
    refine div_pos (h₁ ▸ one_pos) (norm_pos_iff.mpr fun hTx => ?_)
    rw [hx, hTx, smul_zero, norm_zero] at hxn
    exact zero_ne_one (hxn.trans h₁)
  have key' : l x = 1 ↔ ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
      0 ≤ (h x : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    rw [key x x.2, hxn]
    refine and_congr_right fun h₁ => ?_
    rw [hx0, mul_nonneg_iff_of_pos_left (hpos h₁), sub_nonneg]
  refine ⟨(hi x).trans (by rw [hxn]), key', ?_⟩
  constructor
  · rintro ⟨hlx, hU⟩
    obtain ⟨h₁, -⟩ := key'.mp hlx
    refine ⟨h₁, ?_⟩
    rw [hx0]
    refine mul_pos (hpos (hxn ▸ h₁)) (sub_pos.mpr ?_)
    rw [hlx]
    exact (gauge_lt_one_iff_mem_interior hG hG₀).mpr
      (mem_interior_iff_mem_nhds.mpr ((hGi x hlx).mpr hU))
  · rintro ⟨h₁, h₂⟩
    have hlx := key'.mpr ⟨h₁, h₂.le⟩
    refine ⟨hlx, (hGi x hlx).mp (mem_interior_iff_mem_nhds.mp
      ((gauge_lt_one_iff_mem_interior hG hG₀).mp ?_))⟩
    rw [hx0] at h₂
    have := sub_pos.mp ((mul_pos_iff_of_pos_left (hpos (hxn ▸ h₁))).mp h₂)
    rwa [hlx] at this

/-- **A convex body with a facet is a ball with a hemisphere.** Let `P` be a compact convex set in a
real vector space of dimension `n + 1`, let `l ≤ c` on `P` for a linear form `l`, let `p` be an
interior point of `P` with `l p < c`, and suppose that the face `F = P ∩ {l = c}` has an interior
point `q` in the hyperplane `l = c`. Then there is a homeomorphism from `P` to the closed unit ball
of `ℝⁿ⁺¹` that takes the interior of `P` to the open ball, the face `F` to the closed hemisphere
`0 ≤ x₀` of the boundary sphere, and the interior of `F` in the hyperplane to the open hemisphere
`0 < x₀`. -/
theorem exists_homeomorph_closedBall_of_facet [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n + 1) {P : Set E} (hP : Convex ℝ P) (hPc : IsCompact P)
    {l : E →L[ℝ] ℝ} {c : ℝ} (hl : ∀ x ∈ P, l x ≤ c) {p : E} (hp : p ∈ interior P) (hpc : l p < c)
    {q : E} (hq : l q = c) (hqP : ∃ U ∈ 𝓝 q, U ∩ {x | l x = c} ⊆ P) :
    ∃ h : P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ x : P,
      ((x : E) ∈ interior P ↔ ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) ∧
      (l x = c ↔ ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
        0 ≤ (h x : EuclideanSpace ℝ (Fin (n + 1))) 0) ∧
      ((l x = c ∧ ∃ U ∈ 𝓝 (x : E), U ∩ {y | l y = c} ⊆ P) ↔
        ‖(h x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
          0 < (h x : EuclideanSpace ℝ (Fin (n + 1))) 0) := by
  have hd : 0 < c - l p := sub_pos.mpr hpc
  let e : E ≃ₜ E := Homeomorph.addLeft p
  have he : ∀ x, e x = p + x := fun _ => rfl
  have hel : ∀ x, ((c - l p)⁻¹ • l) x = 1 ↔ l (e x) = c := fun x => by
    rw [he, map_add, smul_apply, smul_eq_mul, inv_mul_eq_one₀ hd.ne']
    constructor <;> intro h <;> linarith
  have hU : ∀ x, (∃ U ∈ 𝓝 x, U ∩ {y | ((c - l p)⁻¹ • l) y = 1} ⊆ e ⁻¹' P) ↔
      ∃ U ∈ 𝓝 (e x), U ∩ {y | l y = c} ⊆ P := by
    intro x
    constructor
    · rintro ⟨U, hU, hUP⟩
      refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU),
        fun y ⟨hy, hly⟩ => ?_⟩
      have := hUP ⟨hy, (hel _).mpr (by rw [e.apply_symm_apply]; exact hly)⟩
      simpa using this
    · rintro ⟨U, hU, hUP⟩
      exact ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, fun y ⟨hy, hly⟩ =>
        hUP ⟨hy, (hel y).mp hly⟩⟩
  have hqe : e (e.symm q) = q := e.apply_symm_apply q
  obtain ⟨h, hh⟩ := exists_homeomorph_closedBall_of_facet_aux hn (P := e ⁻¹' P)
    (hP.translate_preimage_right p) (e.isCompact_preimage.mpr hPc)
    (e.continuous.continuousAt.preimage_mem_nhds
      (by rw [he, add_zero]; exact mem_interior_iff_mem_nhds.mp hp))
    (l := (c - l p)⁻¹ • l) (fun x hx => by
      have := hl _ hx
      rw [he, map_add] at this
      rw [smul_apply, smul_eq_mul, inv_mul_le_one₀ hd]
      linarith) (q := e.symm q) ((hel _).mpr (by rw [hqe, hq])) ((hU _).mpr (by rwa [hqe]))
  let s : P ≃ₜ (e ⁻¹' P : Set E) :=
    { toFun := fun x => ⟨e.symm x, by simp⟩
      invFun := fun x => ⟨e x, x.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hs : ∀ x, e (s x) = x := fun x => e.apply_symm_apply x
  refine ⟨s.trans h, fun x => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hh (s x)
  rw [← e.preimage_interior, mem_preimage, hs] at h₁
  rw [hel, hs] at h₂ h₃
  rw [hU, hs] at h₃
  exact ⟨h₁, h₂, h₃⟩

end TopComb
