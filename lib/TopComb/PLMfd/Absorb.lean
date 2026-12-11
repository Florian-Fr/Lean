module

public import TopComb.PLMfd.ConeGauge
public import TopComb.PLMfd.LinkInvariance
public import TopComb.Unknot.Standard
public import TopComb.Unknot.Expansion

@[expose] public section

/-!
# Absorption of a prism into its collar (A5(c), corner form)

The model of `TopComb.AbsorbModelStmt`: a prism over a polytope base, attached along its bottom and
along the walls `J`, inside a region enlarging it by `1` across the attached walls and below.
When the attached walls meet in a common corner, the free part of the prism is absorbed into the
cup by a cone extension from an apex below the floor, in the collar corner, glued to the identity.

## Main results

* `TopComb.exists_plEquiv_cornerAbsorb`: absorption in the abstract corner model (a convex body cut
  out by affine functionals negative or positive at an apex), with a pair clause.
* `TopComb.exists_plEquiv_absCup_of_corner`: the prism model of `AbsorbModelStmt` under a corner
  hypothesis, with a pair clause for affine equations through the apex.
* `TopComb.absorbModelCornerStmt`: the absolute form, `AbsorbModelCornerStmt`.
* `TopComb.IsCompactPolyhedron.closure_sdiff`: the closure of the difference of two compact
  polyhedra is a compact polyhedron.
-/

noncomputable section

open Set Geometry TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Closures of differences of polyhedra -/

/-- A closed simplex is the closure of its open simplex. -/
theorem simplex_subset_closure_intrinsicInterior {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty) :
    convexHull ℝ (s : Set E) ⊆ closure (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
  obtain ⟨b, hb⟩ := (Finset.coe_nonempty.2 hne).convexHull.intrinsicInterior
    (convex_convexHull ℝ _)
  obtain ⟨hbA, hbpos⟩ := (mem_intrinsicInterior_iff_simplexCoord hs).1 hb
  intro y hy
  obtain ⟨hyA, hynn⟩ := (mem_convexHull_iff_simplexCoord hs).1 hy
  have hlim : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap y b t) (nhdsWithin 0 (Ioo 0 1))
      (nhds y) := by
    have hc : Continuous (fun t : ℝ => AffineMap.lineMap y b t) := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    have := hc.tendsto 0
    simp only [AffineMap.lineMap_apply_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (mem_intrinsicInterior_iff_simplexCoord hs).2
    ⟨AffineMap.lineMap_mem t hyA hbA, fun i => ?_⟩
  rw [simplexCoord_lineMap]
  have h1 := hynn i
  have h2 := hbpos i
  nlinarith [ht.1, ht.2]

omit [FiniteDimensional ℝ E] in
/-- In a triangulation with `Y` as a subcomplex, a simplex whose open simplex meets `Y` lies in
`Y`. -/
theorem subset_of_mem_intrinsicInterior_of_triangulates {K : SimplicialComplex ℝ E} {Y : Set E}
    (hKY : Triangulates (subcomplexIn K Y) Y) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (hxY : x ∈ Y) :
    convexHull ℝ (s : Set E) ⊆ Y := by
  have hx' : x ∈ (subcomplexIn K Y).space := by rw [hKY.2]; exact hxY
  obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx'
  obtain ⟨hρK, hρY⟩ := mem_subcomplexIn_faces.1 hρ
  obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
    SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
  have := SimplicialComplex.eq_of_mem_intrinsicInterior hs hρ' hx hxρ'
  rw [this]
  exact (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρY

/-- **The closure of a difference of compact polyhedra is a compact polyhedron.** -/
theorem IsCompactPolyhedron.closure_sdiff {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (closure (X \ Y)) := by
  classical
  obtain ⟨K, hK, hKY, -⟩ := hX.exists_triangulation (ι := Unit) (Y := fun _ => X ∩ Y)
    (fun _ => hX.inter hY) (fun _ => inter_subset_left) (M := Empty) (F := E)
    (f := fun m => m.elim) (fun m => m.elim)
  have : Finite K.faces := hK.1.to_subtype
  let G : {s : K.faces // ¬ convexHull ℝ ((s : Finset E) : Set E) ⊆ Y} → Set E :=
    fun s => convexHull ℝ (((s : K.faces) : Finset E) : Set E)
  have heq : closure (X \ Y) = ⋃ s, G s := by
    apply Subset.antisymm
    · refine closure_minimal (fun x ⟨hxX, hxY⟩ => ?_) (isClosed_iUnion_of_finite fun s =>
        (isCompactPolyhedron_convexHull_finset _).isClosed)
      rw [← hK.2] at hxX
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxX
      exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, fun h => hxY (h hxs)⟩, hxs⟩
    · refine iUnion_subset fun s => ?_
      obtain ⟨⟨s, hs⟩, hsY⟩ := s
      refine (simplex_subset_closure_intrinsicInterior (K.indep hs)
        (K.nonempty_of_mem_faces hs)).trans (closure_mono fun x hx => ⟨?_, fun hxY => ?_⟩)
      · exact hK.2 ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hx)
      · have hxX : x ∈ X := hK.2 ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hx)
        exact hsY ((subset_of_mem_intrinsicInterior_of_triangulates (hKY ()) hs hx
          ⟨hxX, hxY⟩).trans inter_subset_right)
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun s => isCompactPolyhedron_convexHull_finset _

/-! ### The corner model

A bounded set `D` cut out by affine functionals `N k ≥ 0` (negative at the apex `w`) and
`P k ≥ 0` (positive at `w`). Seen from `w`, each ray through `D` enters it through the near face
(some `N k = 0`) and leaves it through the far face (some `P k = 0`). The free part is where all
`N k` are positive. -/

section Corner

variable {ιN ιP : Type*} [Fintype ιN] [Fintype ιP]

/-- The convex body. -/
def cornerD (N : ιN → E →ᴬ[ℝ] ℝ) (P : ιP → E →ᴬ[ℝ] ℝ) : Set E :=
  {x | (∀ k, 0 ≤ N k x) ∧ ∀ k, 0 ≤ P k x}

/-- The near face: some `N k` vanishes. -/
def cornerNear (N : ιN → E →ᴬ[ℝ] ℝ) (P : ιP → E →ᴬ[ℝ] ℝ) : Set E :=
  {x | x ∈ cornerD N P ∧ ∃ k, N k x = 0}

/-- The far face: some `P k` vanishes. -/
def cornerFar (N : ιN → E →ᴬ[ℝ] ℝ) (P : ιP → E →ᴬ[ℝ] ℝ) : Set E :=
  {x | x ∈ cornerD N P ∧ ∃ k, P k x = 0}

/-- The free part: all `N k` are positive. -/
def cornerFree (N : ιN → E →ᴬ[ℝ] ℝ) (P : ιP → E →ᴬ[ℝ] ℝ) : Set E :=
  {x | x ∈ cornerD N P ∧ ∀ k, 0 < N k x}

omit [FiniteDimensional ℝ E] in
theorem affine_combo (f : E →ᴬ[ℝ] ℝ) (y w : E) (t : ℝ) :
    f (t • y + (1 - t) • w) = t * f y + (1 - t) * f w := by
  have h := f.toAffineMap.apply_lineMap w y t
  simp only [AffineMap.lineMap_apply_module, ContinuousAffineMap.coe_toAffineMap,
    smul_eq_mul] at h
  rw [add_comm, h]
  ring

variable {N : ιN → E →ᴬ[ℝ] ℝ} {P : ιP → E →ᴬ[ℝ] ℝ} {w : E}

omit [FiniteDimensional ℝ E] [Fintype ιN] [Fintype ιP] in
theorem notMem_cornerD (hN : ∀ k, N k w < 0) [Nonempty ιN] : w ∉ cornerD N P := fun h =>
  (hN (Classical.arbitrary ιN)).not_ge (h.1 _)

omit [FiniteDimensional ℝ E] [Fintype ιP] in
/-- **The near point** of the ray from `w` through `x ∈ D`. -/
theorem exists_cornerNear (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w) [Nonempty ιN] {x : E}
    (hx : x ∈ cornerD N P) :
    ∃ l ∈ Ioc (0 : ℝ) 1, l • x + (1 - l) • w ∈ cornerNear N P ∧
      (∀ s ∈ Icc l 1, s • x + (1 - s) • w ∈ cornerD N P) ∧
      (∀ s ∈ Ioc l 1, ∀ k, 0 < N k (s • x + (1 - s) • w)) ∧
      ∀ s < l, ∃ k, N k (s • x + (1 - s) • w) < 0 := by
  have hden : ∀ k, 0 < N k x - N k w := fun k => by linarith [hx.1 k, hN k]
  let lam : ιN → ℝ := fun k => -N k w / (N k x - N k w)
  have hkey : ∀ k s, N k (s • x + (1 - s) • w) = (N k x - N k w) * (s - lam k) := by
    intro k s
    rw [affine_combo]
    simp only [lam]
    field_simp [(hden k).ne']
    ring
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  have hl0 : 0 < lam k₀ := div_pos (neg_pos.2 (hN k₀)) (hden k₀)
  have hl1 : lam k₀ ≤ 1 := (div_le_one (hden k₀)).2 (by linarith [hx.1 k₀])
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 0 ≤ P k (s • x + (1 - s) • w) := by
    intro s hs k
    rw [affine_combo]
    have := hx.2 k
    have := hPw k
    nlinarith [hs.1, hs.2]
  have hNge : ∀ s, lam k₀ ≤ s → ∀ k, 0 ≤ N k (s • x + (1 - s) • w) := fun s hs k => by
    rw [hkey]
    exact mul_nonneg (hden k).le (by linarith [hk₀ k (Finset.mem_univ _)])
  refine ⟨lam k₀, ⟨hl0, hl1⟩, ⟨⟨hNge _ le_rfl, hP _ ⟨hl0.le, hl1⟩⟩, k₀, by rw [hkey]; ring⟩,
    fun s hs => ⟨hNge s hs.1, hP s ⟨hl0.le.trans hs.1, hs.2⟩⟩, fun s hs k => ?_,
    fun s hs => ⟨k₀, ?_⟩⟩
  · rw [hkey]
    exact mul_pos (hden k) (by linarith [hk₀ k (Finset.mem_univ _), hs.1])
  · rw [hkey]
    exact mul_neg_of_pos_of_neg (hden k₀) (by linarith)
omit [FiniteDimensional ℝ E] [Fintype ιN] in
/-- **The far point** of the ray from `w` through `x ∈ D`, for bounded `D`. -/
theorem exists_cornerFar (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w) [Nonempty ιN]
    (hD : Bornology.IsBounded (cornerD N P)) {x : E} (hx : x ∈ cornerD N P) :
    ∃ μ : ℝ, 1 ≤ μ ∧ μ • x + (1 - μ) • w ∈ cornerFar N P := by
  classical
  have hNge : ∀ μ : ℝ, 1 ≤ μ → ∀ k, 0 ≤ N k (μ • x + (1 - μ) • w) := fun μ hμ k => by
    rw [affine_combo]
    have := hx.1 k
    have := hN k
    nlinarith
  by_cases hK : ∃ k, P k x < P k w
  · set S := Finset.univ.filter fun k => P k x < P k w
    have hS : S.Nonempty := let ⟨k, hk⟩ := hK; ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    let mu : ιP → ℝ := fun k => P k w / (P k w - P k x)
    obtain ⟨k₀, hk₀S, hk₀⟩ := Finset.exists_min_image S mu hS
    have hk₀' : P k₀ x < P k₀ w := (Finset.mem_filter.1 hk₀S).2
    have hd₀ : 0 < P k₀ w - P k₀ x := sub_pos.2 hk₀'
    have hmu1 : 1 ≤ mu k₀ := (one_le_div hd₀).2 (by linarith [hx.2 k₀])
    refine ⟨mu k₀, hmu1, ⟨hNge _ hmu1, fun k => ?_⟩, k₀, ?_⟩
    · rw [affine_combo]
      by_cases hk : P k x < P k w
      · have hd : 0 < P k w - P k x := sub_pos.2 hk
        have hle : mu k₀ ≤ P k w / (P k w - P k x) :=
          hk₀ k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
        rw [le_div_iff₀ hd] at hle
        nlinarith
      · push Not at hk
        have := hPw k
        nlinarith
    · rw [affine_combo]
      simp only [mu]
      field_simp
      ring
  · push Not at hK
    exfalso
    have hxw : x ≠ w := fun h => notMem_cornerD hN (h ▸ hx)
    obtain ⟨C, hC⟩ := hD.subset_closedBall w
    have hd : 0 < dist x w := dist_pos.2 hxw
    set μ := (|C| + 1) / dist x w + 1
    have hμ1 : 1 ≤ μ := by have : 0 ≤ (|C| + 1) / dist x w := by positivity
                           linarith
    have hmem : μ • x + (1 - μ) • w ∈ cornerD N P := ⟨hNge μ hμ1, fun k => by
      rw [affine_combo]
      have := hK k
      have := hPw k
      nlinarith⟩
    have h1 := Metric.mem_closedBall.1 (hC hmem)
    have h2 : dist (μ • x + (1 - μ) • w) w = μ * dist x w := by
      rw [dist_eq_norm, dist_eq_norm, show μ • x + (1 - μ) • w - w = μ • (x - w) by module,
        norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [h2] at h1
    have h3 : μ * dist x w = |C| + 1 + dist x w := by
      simp only [μ]
      field_simp
    linarith [le_abs_self C]

omit [FiniteDimensional ℝ E] in
/-- A base on which a ray from `w` meets at most one point, from below, is cone-injective. -/
theorem isConeInjective_of_le_one {L : Set E} (hw : w ∉ L)
    (h : ∀ y ∈ L, ∀ y' ∈ L, ∀ c : ℝ, 0 < c → y' = c • y + (1 - c) • w → c ≤ 1) :
    IsConeInjective w L := by
  intro y hy y' hy' t ht t' ht' heq
  have hyw : y ≠ w := fun h => hw (h ▸ hy)
  have hyw' : y' ≠ w := fun h => hw (h ▸ hy')
  rcases ht.1.eq_or_lt with rfl | ht0
  · left
    refine ⟨rfl, ?_⟩
    by_contra h0
    have : t' • (y' - w) = 0 := by
      rw [← sub_eq_zero] at heq
      rw [← neg_eq_zero, ← heq]
      module
    exact hyw' (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left h0))
  rcases ht'.1.eq_or_lt with rfl | ht0'
  · exfalso
    have : t • (y - w) = 0 := by
      rw [← sub_eq_zero] at heq
      rw [← heq]
      module
    exact hyw (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ht0.ne'))
  right
  have e1 : y' = (t / t') • y + (1 - t / t') • w := by
    have : t' • y' = t' • ((t / t') • y + (1 - t / t') • w) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht0'.ne', mul_sub, mul_one,
        mul_div_cancel₀ _ ht0'.ne']
      linear_combination (norm := module) heq.symm
    exact smul_right_injective E ht0'.ne' this
  have e2 : y = (t' / t) • y' + (1 - t' / t) • w := by
    have : t • y = t • ((t' / t) • y' + (1 - t' / t) • w) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht0.ne', mul_sub, mul_one,
        mul_div_cancel₀ _ ht0.ne']
      linear_combination (norm := module) heq
    exact smul_right_injective E ht0.ne' this
  have h1 := h y hy y' hy' _ (div_pos ht0 ht0') e1
  have h2 := h y' hy' y hy _ (div_pos ht0' ht0) e2
  rw [div_le_one ht0'] at h1
  rw [div_le_one ht0] at h2
  have htt : t = t' := le_antisymm h1 h2
  subst htt
  refine ⟨rfl, ?_⟩
  rw [e1, div_self ht0.ne', one_smul, sub_self, zero_smul, add_zero]

omit [FiniteDimensional ℝ E] [Fintype ιN] [Fintype ιP] in
theorem isConeInjective_cornerFar (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w) [Nonempty ιN] :
    IsConeInjective w (cornerFar N P) := by
  refine isConeInjective_of_le_one (fun h => notMem_cornerD hN h.1) fun y hy y' hy' c hc he => ?_
  obtain ⟨k, hk⟩ := hy.2
  have := hy'.1.2 k
  rw [he, affine_combo, hk] at this
  have := hPw k
  nlinarith

omit [FiniteDimensional ℝ E] [Fintype ιN] [Fintype ιP] in
theorem isConeInjective_cornerNear (hN : ∀ k, N k w < 0) [Nonempty ιN] :
    IsConeInjective w (cornerNear N P) := by
  refine isConeInjective_of_le_one (fun h => notMem_cornerD hN h.1) fun y hy y' hy' c hc he => ?_
  -- swap the roles: `y = c⁻¹ • y' + (1 - c⁻¹) • w`, and `y'` is a near point
  obtain ⟨k, hk⟩ := hy'.2
  have he' : y = c⁻¹ • y' + (1 - c⁻¹) • w := by
    rw [he]
    match_scalars <;> field_simp
    ring
  have := hy.1.1 k
  rw [he', affine_combo, hk] at this
  have := hN k
  have hci : c⁻¹ ≥ 1 := by nlinarith
  rw [ge_iff_le, one_le_inv₀ hc] at hci
  exact hci

omit [FiniteDimensional ℝ E] in
/-- The cone on a set is its convex join with the apex. -/
theorem coneSet_eq_convexJoin (a : E) (S : Set E) : coneSet a S = convexJoin ℝ {a} S := by
  ext x
  rw [convexJoin_singleton_left, mem_iUnion₂]
  constructor
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨y, hy, 1 - t, t, sub_nonneg.2 ht1, ht0, by ring, by rw [add_comm]⟩
  · rintro ⟨y, hy, θ, μ, hθ, hμ, hθμ, rfl⟩
    exact ⟨y, hy, μ, ⟨hμ, by linarith⟩, by rw [show θ = 1 - μ by linarith, add_comm]⟩

omit [FiniteDimensional ℝ E] in
theorem isConvexPolyhedron_cornerD : IsConvexPolyhedron (cornerD N P) := by
  have := isConvexPolyhedron_setOf_forall (E := E) (ι := ιN ⊕ ιP)
    (Sum.elim (fun k => -N k) fun k => -P k)
  convert this using 1
  ext x
  simp [cornerD]

theorem isCompactPolyhedron_cornerD (hD : Bornology.IsBounded (cornerD N P)) :
    IsCompactPolyhedron (cornerD N P) :=
  IsConvexCell.isCompactPolyhedron ⟨isConvexPolyhedron_cornerD,
    Metric.isCompact_of_isClosed_isBounded isConvexPolyhedron_cornerD.isClosed hD⟩

theorem isCompactPolyhedron_cornerNear (hD : Bornology.IsBounded (cornerD N P)) :
    IsCompactPolyhedron (cornerNear N P) := by
  have heq : cornerNear N P = ⋃ k, cornerD N P ∩ {x | N k x ≤ 0} := by
    ext x
    simp only [cornerNear, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hx, k, hk⟩ => ⟨k, hx, hk.le⟩, fun ⟨k, hx, hk⟩ => ⟨hx, k, le_antisymm hk (hx.1 k)⟩⟩
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun k => IsConvexCell.isCompactPolyhedron
    ((show IsConvexCell (cornerD N P) from ⟨isConvexPolyhedron_cornerD,
      (isCompactPolyhedron_cornerD hD).isCompact⟩).inter (isConvexPolyhedron_setOf_le _))

theorem isCompactPolyhedron_cornerFar (hD : Bornology.IsBounded (cornerD N P)) :
    IsCompactPolyhedron (cornerFar N P) := by
  have heq : cornerFar N P = ⋃ k, cornerD N P ∩ {x | P k x ≤ 0} := by
    ext x
    simp only [cornerFar, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hx, k, hk⟩ => ⟨k, hx, hk.le⟩, fun ⟨k, hx, hk⟩ => ⟨hx, k, le_antisymm hk (hx.2 k)⟩⟩
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun k => IsConvexCell.isCompactPolyhedron
    ((show IsConvexCell (cornerD N P) from ⟨isConvexPolyhedron_cornerD,
      (isCompactPolyhedron_cornerD hD).isCompact⟩).inter (isConvexPolyhedron_setOf_le _))

omit [FiniteDimensional ℝ E] [Fintype ιN] in
/-- The cone on the far face is the cone on the body. -/
theorem coneSet_cornerFar (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w) [Nonempty ιN]
    (hD : Bornology.IsBounded (cornerD N P)) :
    coneSet w (cornerFar N P) = coneSet w (cornerD N P) := by
  refine Subset.antisymm (fun z ⟨y, hy, t, ht, hz⟩ => ⟨y, hy.1, t, ht, hz⟩) ?_
  rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
  obtain ⟨μ, hμ, hb⟩ := exists_cornerFar hN hPw hD hy
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  refine ⟨_, hb, t / μ, ⟨div_nonneg ht0 hμ0.le, (div_le_one hμ0).2 (ht1.trans hμ)⟩, ?_⟩
  match_scalars <;> field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem convex_coneSet_cornerFar (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w) [Nonempty ιN]
    (hD : Bornology.IsBounded (cornerD N P)) : Convex ℝ (coneSet w (cornerFar N P)) := by
  rw [coneSet_cornerFar hN hPw hD, coneSet_eq_convexJoin]
  exact (convex_singleton w).convexJoin isConvexPolyhedron_cornerD.convex

omit [FiniteDimensional ℝ E] [Fintype ιP] in
theorem isOpen_setOf_forall_pos {ι : Type*} [Finite ι] (f : ι → E →ᴬ[ℝ] ℝ) :
    IsOpen {x | ∀ k, 0 < f k x} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (f k).cont

omit [FiniteDimensional ℝ E] in
/-- **The moving set.** A point of the cone on the far face, other than the apex and off the cone
on the rim, is interior to the cone or lies in the free part. -/
theorem mem_interior_or_cornerFree (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w)
    [Nonempty ιN] (hD : Bornology.IsBounded (cornerD N P)) {x : E}
    (hx : x ∈ coneSet w (cornerFar N P)) (hxw : x ≠ w)
    (hxc : x ∉ coneSet w (cornerNear N P ∩ cornerFar N P)) :
    x ∈ interior (coneSet w (cornerFar N P)) ∨ x ∈ cornerFree N P := by
  obtain ⟨b, hb, t, ⟨ht0, ht1⟩, rfl⟩ := hx
  obtain ⟨l, ⟨hl0, hl1⟩, hnear, hDseg, hpos, -⟩ := exists_cornerNear hN hPw hb.1
  have ht0' : 0 < t := by
    rcases ht0.eq_or_lt with rfl | h
    · exact absurd (by simp) hxw
    · exact h
  have hl1' : l < 1 := by
    rcases hl1.eq_or_lt with rfl | h
    · exact absurd ⟨b, ⟨by simpa using hnear, hb⟩, t, ⟨ht0, ht1⟩, rfl⟩ hxc
    · exact h
  rcases ht1.eq_or_lt with rfl | ht1'
  · right
    have : b ∈ cornerFree N P := ⟨hb.1, fun k => by simpa using hpos 1 ⟨hl1', le_rfl⟩ k⟩
    simpa using this
  left
  set s₁ := (max t l + 1) / 2
  have hs₁ : max t l < s₁ ∧ s₁ < 1 := by
    constructor <;> simp only [s₁] <;> linarith [max_lt ht1' hl1']
  have hs₁0 : 0 < s₁ := ht0'.trans_le (le_max_left t l) |>.trans hs₁.1
  set m := s₁ • b + (1 - s₁) • w
  have hm : m ∈ interior (coneSet w (cornerFar N P)) := by
    have hO : IsOpen ({z | ∀ k, 0 < N k z} ∩ {z | ∀ k, 0 < P k z}) :=
      (isOpen_setOf_forall_pos N).inter (isOpen_setOf_forall_pos P)
    refine interior_mono ?_ (hO.subset_interior_iff.2 subset_rfl ⟨fun k => ?_, fun k => ?_⟩)
    · rintro z ⟨hzN, hzP⟩
      rw [coneSet_cornerFar hN hPw hD]
      exact ⟨z, ⟨fun k => (hzN k).le, fun k => (hzP k).le⟩, 1, ⟨zero_le_one, le_rfl⟩,
        by simp⟩
    · exact hpos s₁ ⟨(le_max_right t l).trans_lt hs₁.1, hs₁.2.le⟩ k
    · simp only [m]
      rw [affine_combo]
      have := hb.1.2 k
      have := hPw k
      nlinarith [hs₁.2]
  have hw : w ∈ coneSet w (cornerFar N P) := by
    obtain ⟨μ, -, hμ⟩ := exists_cornerFar hN hPw hD hb.1
    exact ⟨_, hμ, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have := (convex_coneSet_cornerFar hN hPw hD).add_smul_sub_mem_interior hw hm
    (t := t / s₁) ⟨div_pos ht0' hs₁0, (div_le_one hs₁0).2 ((le_max_left t l).trans hs₁.1.le)⟩
  convert this using 1
  simp only [m]
  match_scalars <;> field_simp
  ring

/-- **Absorption in the corner model.** Let `R` be a convex compact polyhedron with the apex `w` in
its interior, containing the body `D`, and satisfying the far inequalities `P k ≥ 0`. Then `R` is
PL homeomorphic to `R` minus the free part. The map fixes every frontier point of `R` outside the
free part, and preserves every set `Y ∋ w` that is a union of rays from `w`. -/
theorem exists_plEquiv_cornerAbsorb (hN : ∀ k, N k w < 0) (hPw : ∀ k, 0 < P k w)
    [Nonempty ιN] (hD : Bornology.IsBounded (cornerD N P)) {R : Set E}
    (hR : IsCompactPolyhedron R) (hRc : Convex ℝ R) (hwR : w ∈ interior R)
    (hDR : cornerD N P ⊆ R) (hRP : ∀ x ∈ R, ∀ k, 0 ≤ P k x) {Y : Set E}
    (hY : ∀ x : E, ∀ c : ℝ, 0 < c → (c • x + (1 - c) • w ∈ Y ↔ x ∈ Y)) (hwY : w ∈ Y)
    (hYpoly : IsCompactPolyhedron (cornerNear N P ∩ Y)) :
    ∃ H : PLEquiv R (R \ cornerFree N P),
      (∀ x : R, (x : E) ∈ frontier R → (x : E) ∉ cornerFree N P →
        (H.toHomeomorph x : E) = x) ∧
      ∀ x : R, (H.toHomeomorph x : E) ∈ Y ↔ (x : E) ∈ Y := by
  classical
  set Far := cornerFar N P with hFar_def
  set Near := cornerNear N P with hNear_def
  set X₁ := coneSet w Far with hX₁_def
  set X₂ := closure (R \ X₁) with hX₂_def
  have hwD : w ∉ cornerD N P := notMem_cornerD hN
  have hFar : IsCompactPolyhedron Far := isCompactPolyhedron_cornerFar hD
  have hNear : IsCompactPolyhedron Near := isCompactPolyhedron_cornerNear hD
  have hiF : IsConeInjective w Far := isConeInjective_cornerFar hN hPw
  have hiN : IsConeInjective w Near := isConeInjective_cornerNear hN
  have hX₁eq : X₁ = coneSet w (cornerD N P) := coneSet_cornerFar hN hPw hD
  have hDX₁ : cornerD N P ⊆ X₁ := fun y hy =>
    hX₁eq ▸ ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hX₁c : Convex ℝ X₁ := convex_coneSet_cornerFar hN hPw hD
  have hX₁R : X₁ ⊆ R := by
    rw [hX₁eq]
    rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    exact hRc (hDR hy) (interior_subset hwR) ht0 (sub_nonneg.2 ht1) (by ring)
  have hconeNear : coneSet w Near ⊆ X₁ := by
    rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    have hw : w ∈ X₁ := hX₁eq ▸ ⟨y, hy.1, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    exact hX₁c (hDX₁ hy.1) hw ht0 (sub_nonneg.2 ht1) (by ring)
  have hsurj : ∀ y ∈ Far, ∃ x ∈ Near, IsRadial w Far x y := fun y hy => by
    obtain ⟨l, hl, hnear, -⟩ := exists_cornerNear hN hPw hy.1
    exact ⟨_, hnear, hy, l, hl, rfl⟩
  -- the pseudo-radial map between the faces, fixing the rim and preserving `Y`
  obtain ⟨e, hefix, heY⟩ : ∃ e : PLEquiv Near Far,
      (∀ x : Near, (x : E) ∈ Far → (e.toHomeomorph x : E) = x) ∧
        ∀ x : Near, (e.toHomeomorph x : E) ∈ Y ↔ (x : E) ∈ Y := by
    by_cases hFY : (Far ∩ Y).Nonempty
    · have hY₁ : coneSet w Far ∩ Y = coneSet w (Far ∩ Y) := by
        ext z
        constructor
        · rintro ⟨⟨y, hy, t, ht, rfl⟩, hzY⟩
          rcases ht.1.eq_or_lt with rfl | ht0
          · obtain ⟨y', hy'⟩ := hFY
            exact ⟨y', hy', 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
          · exact ⟨y, ⟨hy, (hY y t ht0).1 hzY⟩, t, ht, rfl⟩
        · rintro ⟨y, ⟨hy, hyY⟩, t, ht, rfl⟩
          refine ⟨⟨y, hy, t, ht, rfl⟩, ?_⟩
          rcases ht.1.eq_or_lt with rfl | ht0
          · simpa using hwY
          · exact (hY y t ht0).2 hyY
      exact exists_plEquiv_section_fix hFar hNear (fun h => hwD h.1) (fun h => hwD h.1) hiF hiN
        (fun y hy => hDX₁ hy.1) hsurj (hFar.inter hNear) hY₁ hYpoly
    · have hNY : ∀ y ∈ Near, y ∉ Y := fun y hy hyY => by
        obtain ⟨μ, hμ, hb⟩ := exists_cornerFar hN hPw hD hy.1
        exact hFY ⟨_, hb, (hY y μ (one_pos.trans_le hμ)).2 hyY⟩
      have h0 : coneSet w Far ∩ (∅ : Set E) = coneSet w (Far ∩ ∅) := by simp [coneSet]
      obtain ⟨e, hefix, -⟩ := exists_plEquiv_section_fix hFar hNear (fun h => hwD h.1)
        (fun h => hwD h.1) hiF hiN (fun y hy => hDX₁ hy.1) hsurj (hFar.inter hNear) h0
        (by rw [inter_empty]; exact isCompactPolyhedron_empty)
      refine ⟨e, hefix, fun x => ⟨fun h => ?_, fun h => absurd h (hNY x x.2)⟩⟩
      exact absurd ⟨_, (e.toHomeomorph x).2, h⟩ hFY
  -- the cone extension
  obtain ⟨Θ, hΘ⟩ := e.symm.exists_coneExtension_of_isCompactPolyhedron hFar (fun h => hwD h.1)
    hiF hiN
  have hΘ' : ∀ z (hz : z ∈ X₁) y (hy : y ∈ Far) t (ht : t ∈ Icc (0 : ℝ) 1),
      z = t • y + (1 - t) • w →
        (Θ.toHomeomorph ⟨z, hz⟩ : E) = t • (e.toHomeomorph.symm ⟨y, hy⟩ : E) + (1 - t) • w := by
    rintro z hz y hy t ht rfl
    exact hΘ y hy t ht hz
  have hsymm : ∀ y (h₁ : y ∈ Far) (h₂ : y ∈ Near), (e.toHomeomorph.symm ⟨y, h₁⟩ : E) = y := by
    intro y h₁ h₂
    have : e.toHomeomorph ⟨y, h₂⟩ = ⟨y, h₁⟩ := Subtype.ext (hefix ⟨y, h₂⟩ h₁)
    rw [← this, Homeomorph.symm_apply_apply]
  have hΘfix : ∀ x (hx : x ∈ X₁), (x = w ∨ x ∈ coneSet w (Near ∩ Far)) →
      (Θ.toHomeomorph ⟨x, hx⟩ : E) = x := by
    rintro x hx (rfl | ⟨y, ⟨hyN, hyF⟩, t, ht, rfl⟩)
    · obtain ⟨y, hy, -⟩ := id hx
      rw [hΘ' _ hx y hy 0 ⟨le_rfl, zero_le_one⟩ (by simp)]
      simp
    · rw [hΘ' _ hx y hyF t ht rfl, hsymm y hyF hyN]
  -- the free part is open in `R`
  set O := {z : E | ∀ k, 0 < N k z}
  have hO : IsOpen O := isOpen_setOf_forall_pos N
  have hRO : R ∩ O ⊆ cornerFree N P := fun z ⟨hzR, hzO⟩ =>
    ⟨⟨fun k => (hzO k).le, hRP z hzR⟩, hzO⟩
  have hFreeO : cornerFree N P ⊆ O := fun z hz => hz.2
  have hX₂R : X₂ ⊆ R := closure_minimal sdiff_subset hR.isClosed
  have hX₂F : ∀ z ∈ X₂, z ∉ cornerFree N P := by
    intro z hz hzF
    obtain ⟨z', hz'O, hz'R, hz'X⟩ := mem_closure_iff_nhds.1 hz O (hO.mem_nhds (hFreeO hzF))
    exact hz'X (hDX₁ (hRO ⟨hz'R, hz'O⟩).1)
  -- the moving set avoids `X₂` and the frontier
  have hmove : ∀ x ∈ X₁, x ∉ cornerFree N P → x ∉ interior X₁ →
      x = w ∨ x ∈ coneSet w (Near ∩ Far) := by
    intro x hx hxF hxI
    by_contra h
    push Not at h
    rcases mem_interior_or_cornerFree hN hPw hD hx h.1 h.2 with h' | h'
    · exact hxI h'
    · exact hxF h'
  have hagree : ∀ x (h₁ : x ∈ X₁) (h₂ : x ∈ X₂),
      (Θ.toHomeomorph ⟨x, h₁⟩ : E) = (PLEquiv.refl X₂).toHomeomorph ⟨x, h₂⟩ := by
    intro x h₁ h₂
    refine hΘfix x h₁ (hmove x h₁ (hX₂F x h₂) fun hI => ?_)
    obtain ⟨z, hzI, hzR, hzX⟩ := mem_closure_iff_nhds.1 h₂ _ (isOpen_interior.mem_nhds hI)
    exact hzX (interior_subset hzI)
  obtain ⟨eU, heU₁, heU₂⟩ := PLEquiv.exists_union (isCompactPolyhedron_coneSet hFar)
    (hR.closure_sdiff (isCompactPolyhedron_coneSet hFar)) Θ (PLEquiv.refl X₂) hagree
    (fun y ⟨hy₁, hy₂⟩ => ⟨y, hconeNear hy₁, hy₂, by
      rw [hagree y (hconeNear hy₁) hy₂]; rfl⟩)
  have hRX : X₁ ∪ X₂ = R := by
    refine Subset.antisymm (union_subset hX₁R hX₂R) fun z hz => ?_
    by_cases hz₁ : z ∈ X₁
    · exact Or.inl hz₁
    · exact Or.inr (subset_closure ⟨hz, hz₁⟩)
  have hcup : coneSet w Near ∪ X₂ = R \ cornerFree N P := by
    apply Subset.antisymm
    · refine union_subset ?_ fun z hz => ⟨hX₂R hz, hX₂F z hz⟩
      rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨hX₁R (hconeNear ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩), fun hF => ?_⟩
      obtain ⟨k, hk⟩ := hy.2
      have h1 := hF.2 k
      rw [affine_combo, hk] at h1
      have := hN k
      nlinarith
    · rintro z ⟨hzR, hzF⟩
      by_cases hz₁ : z ∈ X₁
      · left
        obtain ⟨b, hb, t, ⟨ht0, ht1⟩, rfl⟩ := hz₁
        obtain ⟨l, ⟨hl0, hl1⟩, hnear, hDseg, hpos, -⟩ := exists_cornerNear hN hPw hb.1
        by_cases htl : t ≤ l
        · refine ⟨_, hnear, t / l, ⟨div_nonneg ht0 hl0.le, (div_le_one hl0).2 htl⟩, ?_⟩
          match_scalars <;> field_simp
          ring
        · exact absurd ⟨hDseg t ⟨(not_le.1 htl).le, ht1⟩, hpos t ⟨not_le.1 htl, ht1⟩⟩ hzF
      · exact Or.inr (subset_closure ⟨hzR, hz₁⟩)
  refine ⟨eU.cast hRX hcup, fun x hxfr hxF => ?_, fun x => ?_⟩
  · rw [PLEquiv.cast_apply]
    by_cases hx₁ : (x : E) ∈ X₁
    · rw [heU₁ _ hx₁]
      exact hΘfix _ hx₁ (hmove _ hx₁ hxF fun hI => hxfr.2 (interior_mono hX₁R hI))
    · have hx₂ : (x : E) ∈ X₂ := subset_closure ⟨x.2, hx₁⟩
      rw [heU₂ _ hx₂]
      rfl
  · rw [PLEquiv.cast_apply]
    by_cases hx₁ : (x : E) ∈ X₁
    · rw [heU₁ _ hx₁]
      obtain ⟨y, hy, t, ht, hxe⟩ := id hx₁
      rw [hΘ' _ hx₁ y hy t ht hxe, hxe]
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp
      · rw [hY _ t ht0, hY _ t ht0]
        have := heY (e.toHomeomorph.symm ⟨y, hy⟩)
        rw [Homeomorph.apply_symm_apply] at this
        exact this.symm
    · have hx₂ : (x : E) ∈ X₂ := subset_closure ⟨x.2, hx₁⟩
      rw [heU₂ _ hx₂]
      rfl

end Corner

/-! ### The prism model -/

section Model

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- An affine function of the base, on the model space. -/
def baseFn (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
  ⟨f.comp (AffineMap.fst), f.continuous_of_finiteDimensional.comp continuous_fst⟩

/-- The height coordinate. -/
def htFn : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
  ⟨AffineMap.snd, continuous_snd⟩

@[simp] theorem baseFn_apply (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (p : (Fin n → ℝ) × ℝ) :
    baseFn f p = f p.1 := rfl

@[simp] theorem htFn_apply (p : (Fin n → ℝ) × ℝ) : (htFn : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ) p = p.2 :=
  rfl

theorem affineMap_combo (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (y w : Fin n → ℝ) (t : ℝ) :
    f (t • y + (1 - t) • w) = t * f y + (1 - t) * f w := by
  have := affine_combo (baseFn f) (y, 0) (w, 0) t
  simpa using this

open Classical in
/-- **Absorption in the prism model, corner form** (A5(c)), with a pair clause. Suppose the attached
walls `J` meet in a common corner: some `u₀` lies strictly inside the collars of all attached walls
and strictly inside all free walls. Then the region is PL homeomorphic to the cup. The map fixes
`frontier R ∩ cup` pointwise and preserves the solution set of any finitely many affine equations
`g k = 0` through the apex `(u₀, α u₀ - 1/2)`. -/
theorem exists_plEquiv_absCup_of_corner (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (J : Set ι)
    (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (u₀ : Fin n → ℝ) (hJ : ∀ j ∈ J, -1 < ℓ j u₀ ∧ ℓ j u₀ < 0)
    (hfree : ∀ i ∉ J, 0 < ℓ i u₀) (hR : IsCompact (absRegion ℓ J α β))
    (hαβ : ∀ p ∈ absRegion ℓ J α β, α p.1 ≤ β p.1) {κ : Type} [Fintype κ]
    (g : κ → ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ) (hg : ∀ k, g k (u₀, α u₀ - 1 / 2) = 0) :
    ∃ H : PLEquiv (absRegion ℓ J α β) (absCup ℓ J α β),
      (∀ p : ↥(absRegion ℓ J α β), (p : (Fin n → ℝ) × ℝ) ∈ absCup ℓ J α β →
        (p : (Fin n → ℝ) × ℝ) ∈ frontier (absRegion ℓ J α β) →
        (H.toHomeomorph p : (Fin n → ℝ) × ℝ) = p) ∧
      ∀ p : ↥(absRegion ℓ J α β),
        ((∀ k, g k (H.toHomeomorph p : (Fin n → ℝ) × ℝ) = 0) ↔
          ∀ k, g k (p : (Fin n → ℝ) × ℝ) = 0) := by
  set R := absRegion ℓ J α β with hR_def
  let c : ι → ℝ := fun i => if i ∈ J then -1 else 0
  have hmemR : ∀ x : (Fin n → ℝ) × ℝ, x ∈ R ↔
      (∀ i, c i ≤ ℓ i x.1) ∧ α x.1 - 1 ≤ x.2 ∧ x.2 ≤ β x.1 := fun x => Iff.rfl
  have hcu₀ : ∀ i, c i < ℓ i u₀ := fun i => by
    by_cases hi : i ∈ J
    · simpa [c, hi] using (hJ i hi).1
    · simpa [c, hi] using hfree i hi
  -- the trivial case
  by_cases hRne : R.Nonempty
  swap
  · have hR0 : R = ∅ := not_nonempty_iff_eq_empty.1 hRne
    have hC0 : absCup ℓ J α β = R := by
      rw [hR0]; exact subset_empty_iff.1 (hR0 ▸ (sdiff_subset : absCup ℓ J α β ⊆ R))
    refine ⟨(PLEquiv.refl R).cast rfl hC0.symm, fun p => ?_, fun p => ?_⟩
    · have hp : (p : (Fin n → ℝ) × ℝ) ∈ (∅ : Set ((Fin n → ℝ) × ℝ)) := hR0 ▸ p.2
      exact hp.elim
    · have hp : (p : (Fin n → ℝ) × ℝ) ∈ (∅ : Set ((Fin n → ℝ) × ℝ)) := hR0 ▸ p.2
      exact hp.elim
  obtain ⟨p, hp⟩ := hRne
  -- the apex lies below the top
  have hab : α u₀ ≤ β u₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hpc, -, -⟩ := (hmemR p).1 hp
    have hg0 : 0 ≤ β p.1 - α p.1 := sub_nonneg.2 (hαβ p hp)
    set δ := min (1 / 2 : ℝ) (α u₀ - β u₀)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ ≤ α u₀ - β u₀ := min_le_right _ _
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hden : 0 < (β p.1 - α p.1) - (β u₀ - α u₀) := by linarith
    set s := ((β p.1 - α p.1) + δ) / ((β p.1 - α p.1) - (β u₀ - α u₀))
    have hs0 : 0 < s := div_pos (by linarith) hden
    have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
    have key : s * ((β p.1 - α p.1) - (β u₀ - α u₀)) = (β p.1 - α p.1) + δ :=
      div_mul_cancel₀ _ hden.ne'
    set u := s • u₀ + (1 - s) • p.1
    have hgu : β u - α u = -δ := by
      simp only [u, affineMap_combo]
      linear_combination -key
    have hq : (u, β u) ∈ R := by
      refine (hmemR _).2 ⟨fun i => ?_, ?_, le_rfl⟩
      · simp only [u]
        rw [affineMap_combo]
        have := hcu₀ i
        have := hpc i
        nlinarith
      · show α u - 1 ≤ β u
        linarith
    have := hαβ _ hq
    linarith
  set w : (Fin n → ℝ) × ℝ := (u₀, α u₀ - 1 / 2) with hw_def
  let N : Option {j // j ∈ J} → ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ := fun o => match o with
    | none => htFn - baseFn α
    | some j => baseFn (ℓ j)
  let P : Option {i // i ∉ J} → ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ := fun o => match o with
    | none => baseFn β - htFn
    | some i => baseFn (ℓ i)
  have hN0 : ∀ x, N none x = x.2 - α x.1 := fun x => by simp [N]
  have hNj : ∀ (j : {j // j ∈ J}) x, N (some j) x = ℓ j x.1 := fun j x => rfl
  have hP0 : ∀ x, P none x = β x.1 - x.2 := fun x => by simp [P]
  have hPi : ∀ (i : {i // i ∉ J}) x, P (some i) x = ℓ i x.1 := fun i x => rfl
  have hN : ∀ k, N k w < 0 := by
    rintro (_ | ⟨j, hj⟩)
    · rw [hN0]; simp only [w]; norm_num
    · rw [hNj]; exact (hJ j hj).2
  have hPw : ∀ k, 0 < P k w := by
    rintro (_ | ⟨i, hi⟩)
    · rw [hP0]; simp only [w]; linarith
    · rw [hPi]; exact hfree i hi
  have hDeq : cornerD N P = absPrism ℓ α β := by
    ext x
    constructor
    · rintro ⟨hNx, hPx⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · by_cases hi : i ∈ J
        · simpa [hNj] using hNx (some ⟨i, hi⟩)
        · simpa [hPi] using hPx (some ⟨i, hi⟩)
      · have := hNx none; rw [hN0] at this; linarith
      · have := hPx none; rw [hP0] at this; linarith
    · rintro ⟨hℓ, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · rintro (_ | ⟨j, hj⟩)
        · rw [hN0]; linarith
        · rw [hNj]; exact hℓ j
      · rintro (_ | ⟨i, hi⟩)
        · rw [hP0]; linarith
        · rw [hPi]; exact hℓ i
  -- the region as a polyhedron
  let fam : Option (Option ι) → ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ := fun o => match o with
    | none => htFn - baseFn α + ContinuousAffineMap.const ℝ _ 1
    | some none => baseFn β - htFn
    | some (some i) => baseFn (ℓ i) - ContinuousAffineMap.const ℝ _ (c i)
  have hfam : ∀ x, x ∈ R ↔ ∀ o, 0 ≤ fam o x := by
    intro x
    rw [hmemR]
    simp only [Option.forall, fam, ContinuousAffineMap.coe_add, ContinuousAffineMap.coe_sub,
      Pi.add_apply, Pi.sub_apply, htFn_apply, baseFn_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, sub_nonneg]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, h3, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, by linarith, h2⟩
  have hRcp : IsConvexPolyhedron R := by
    have := isConvexPolyhedron_setOf_forall (E := (Fin n → ℝ) × ℝ) fun o => -fam o
    convert this using 1
    ext x
    rw [hfam]
    simp
  have hRpoly : IsCompactPolyhedron R := IsConvexCell.isCompactPolyhedron ⟨hRcp, hR⟩
  have hwR : w ∈ interior R := by
    refine interior_maximal (fun x hx => (hfam x).2 fun o => (hx o).le)
      (isOpen_setOf_forall_pos fam) fun o => ?_
    rcases o with _ | _ | i
    · simp [fam, w]
      norm_num
    · simp only [fam, ContinuousAffineMap.coe_sub, Pi.sub_apply, htFn_apply, baseFn_apply, w]
      linarith
    · simp only [fam, ContinuousAffineMap.coe_sub, Pi.sub_apply, baseFn_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, w, sub_pos]
      exact hcu₀ i
  have hDR : cornerD N P ⊆ R := by
    rw [hDeq]
    rintro x ⟨hℓ, hα, hβ⟩
    refine (hmemR x).2 ⟨fun i => ?_, by linarith, hβ⟩
    have : c i ≤ 0 := by simp only [c]; split_ifs <;> norm_num
    linarith [hℓ i]
  have hRP : ∀ x ∈ R, ∀ k, 0 ≤ P k x := by
    intro x hx
    obtain ⟨hxc, -, hxβ⟩ := (hmemR x).1 hx
    rintro (_ | ⟨i, hi⟩)
    · rw [hP0]; linarith
    · rw [hPi]; simpa [c, hi] using hxc i
  -- the pair set
  set Y := {x : (Fin n → ℝ) × ℝ | ∀ k, g k x = 0}
  have hY : ∀ x : (Fin n → ℝ) × ℝ, ∀ t : ℝ, 0 < t → (t • x + (1 - t) • w ∈ Y ↔ x ∈ Y) := by
    intro x t ht
    simp only [Y, mem_ofPred_eq, affine_combo, hg, mul_zero, add_zero, mul_eq_zero, ht.ne',
      false_or]
  have hYpoly : IsCompactPolyhedron (cornerNear N P ∩ Y) := by
    let G : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] (κ → ℝ) :=
      ⟨AffineMap.pi fun k => (g k).toAffineMap, continuous_pi fun k => (g k).cont⟩
    have hY' : Y = G ⁻¹' {0} := by
      ext x
      simp only [Y, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply]
      rfl
    rw [hY']
    refine (isCompactPolyhedron_cornerNear ?_).inter_preimage
      (isPLOn_continuousAffineMap G _) ?_
    · exact hR.isBounded.subset hDR
    · simpa using isCompactPolyhedron_convexHull_finset ({0} : Finset (κ → ℝ))
  obtain ⟨H₀, hfix, hYpres⟩ := exists_plEquiv_cornerAbsorb hN hPw
    (hR.isBounded.subset hDR) hRpoly hRcp.convex hwR hDR hRP hY (fun k => hg k) hYpoly
  have hcupEq : R \ cornerFree N P = absCup ℓ J α β := by
    ext x
    constructor
    · rintro ⟨hxR, hxF⟩
      refine ⟨hxR, fun ⟨hℓ, hJpos, hαt⟩ => hxF ⟨?_, ?_⟩⟩
      · rw [hDeq]; exact ⟨hℓ, hαt.le, ((hmemR x).1 hxR).2.2⟩
      · rintro (_ | ⟨j, hj⟩)
        · rw [hN0]; linarith
        · rw [hNj]; exact hJpos j hj
    · rintro ⟨hxR, hxnot⟩
      refine ⟨hxR, fun ⟨hxD, hpos⟩ => hxnot ⟨(hDeq ▸ hxD).1, fun i hi => ?_, ?_⟩⟩
      · simpa [hNj] using hpos (some ⟨i, hi⟩)
      · have := hpos none; rw [hN0] at this; linarith
  refine ⟨H₀.cast rfl hcupEq, fun x hxC hxfr => ?_, fun x => ?_⟩
  · rw [PLEquiv.cast_apply]
    rw [← hcupEq] at hxC
    exact hfix x hxfr hxC.2
  · rw [PLEquiv.cast_apply]
    exact hYpres x

/-- **The absorption input, corner form** (A5(c)): `AbsorbModelStmt` with the full-dimensional base
replaced by a corner of the attached walls (`u₀` strictly inside the collars of all attached walls
and strictly inside all free walls). -/
def AbsorbModelCornerStmt : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (ℓ : ι → (Fin n → ℝ) →ᵃ[ℝ] ℝ) (J : Set ι)
    (α β : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (u₀ : Fin n → ℝ),
    (∀ j ∈ J, -1 < ℓ j u₀ ∧ ℓ j u₀ < 0) → (∀ i ∉ J, 0 < ℓ i u₀) →
    IsCompact (absRegion ℓ J α β) → (∀ p ∈ absRegion ℓ J α β, α p.1 ≤ β p.1) →
    ∃ H : PLEquiv (absRegion ℓ J α β) (absCup ℓ J α β),
      ∀ p : ↥(absRegion ℓ J α β), (p : (Fin n → ℝ) × ℝ) ∈ absCup ℓ J α β →
        (p : (Fin n → ℝ) × ℝ) ∈ frontier (absRegion ℓ J α β) →
        (H.toHomeomorph p : (Fin n → ℝ) × ℝ) = p

theorem absorbModelCornerStmt : AbsorbModelCornerStmt := by
  intro n ι _ ℓ J α β u₀ hJ hfree hR hαβ
  obtain ⟨H, hH, -⟩ := exists_plEquiv_absCup_of_corner ℓ J α β u₀ hJ hfree hR hαβ
    (κ := Empty) (fun k => k.elim) (fun k => k.elim)
  exact ⟨H, hH⟩

end Model

end TopComb
