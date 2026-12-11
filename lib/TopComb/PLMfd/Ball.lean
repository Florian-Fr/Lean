module

public import TopComb.PLMfd.Realization
public import TopComb.RegNbhd.StarBody
public import TopComb.RegNbhd.Ball
public import TauCeti.Topology.PL.FiniteInf
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.PL

@[expose] public section

/-!
# Cells are PL balls

## Main results

* `TopComb.isPLBall_of_mem_interior`: a cell (compact convex polyhedron) in `ℝ^m` with an interior
  point is a PL `m`-ball in the sense of 2612.02152 (`TopComb.IsPLBall`, which also
  matches interiors).

## Route

Translate an interior point to the origin. The cell is then `{γ ≤ 1}` for its gauge `γ`, the
maximum of finitely many linear functionals (one per inequality not active at the origin), which
is PL, positively homogeneous and positive off the origin because the cell is bounded. 2612.02152's
`RegNbhd.isPLBall_gauge` (a fan argument) shows that such a star body is a PL ball.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 1 (cells are balls; pseudo-radial projection).
-/

noncomputable section

open Set Geometry TauCeti PreAbstractSimplicialComplex

namespace TopComb

variable {m : ℕ}

/-- The maximum of finitely many continuous affine functionals is piecewise affine on the whole
space. -/
theorem isPiecewiseAffineOn_supAffine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → (E →ᴬ[ℝ] ℝ)) :
    IsPiecewiseAffineOn (fun x => s.sup' hs fun i => f i x) univ := by
  let C : s → Set E := s.infCell (fun i => -f i)
  have hC : ∀ i, IsConvexPolyhedron (C i) := fun i => s.isConvexPolyhedron_infCell _ i
  refine isPiecewiseAffineOn_of_finite (C := C) (A := fun i => f i) hC
    (s.subset_iUnion_infCell hs _) fun i x hx => ?_
  have h := s.infAffine_eq_of_mem_infCell hs (fun i => -f i) i hx.2
  simp only [ContinuousAffineMap.neg_apply] at h
  have : s.sup' hs (fun j => f j x) = -s.inf' hs (fun j => -f j x) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) ?_
    · exact le_neg_of_le_neg (Finset.inf'_le _ hj)
    · refine neg_le_of_neg_le (Finset.le_inf' _ _ fun j hj => ?_)
      exact neg_le_neg (Finset.le_sup' (fun j => f j x) hj)
  rw [this, h, neg_neg]

/-- A positively homogeneous function: the finite maximum of linear functionals. -/
theorem sup'_smul_of_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    (s.sup' hs fun i => f i (t • y)) = t * s.sup' hs fun i => f i y := by
  refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) ?_
  · rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => f i y) hj) ht
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs fun i => f i y
    rw [hmax, ← smul_eq_mul, ← map_smul]
    exact Finset.le_sup' (fun i => f i (t • y)) hj

open TopComb in
/-- **A cell with `0` in its interior is a PL ball** (via its gauge). -/
theorem isPLBall_of_zero_mem_interior {P : Set (Fin m → ℝ)} (hP : IsConvexCell P)
    (h0 : (0 : Fin m → ℝ) ∈ interior P) : TopComb.IsPLBall m P := by
  classical
  obtain ⟨n, g, hPg⟩ := isConvexPolyhedron_iff.1 hP.1
  set a : Fin n → ℝ := fun i => -g i 0 with ha
  have h0P : (0 : Fin m → ℝ) ∈ P := interior_subset h0
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    have := hPg ▸ h0P
    exact neg_nonneg.2 (this i)
  have hg : ∀ i y, g i y = (g i).contLinear y - a i := fun i y => by
    rw [ha, sub_neg_eq_add]
    exact congrFun (g i).decomp y
  -- inequalities active at the origin are trivial
  have hlin0 : ∀ i, a i = 0 → (g i).contLinear = 0 := by
    intro i hai
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    ext y
    change (g i).contLinear y = 0
    have hle : ∀ t : ℝ, |t| * ‖y‖ < ε → t * (g i).contLinear y ≤ 0 := by
      intro t ht
      have hmem : t • y ∈ P := hball (by simpa [norm_smul] using ht)
      rw [hPg] at hmem
      have := hmem i
      rw [hg, hai, sub_zero, map_smul, smul_eq_mul] at this
      exact this
    set δ : ℝ := ε / (‖y‖ + 1) with hδ
    have hδpos : 0 < δ := div_pos hε (by positivity)
    have hδε : δ * ‖y‖ < ε := by
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg y]
    have h1 := hle δ (by rwa [abs_of_pos hδpos])
    have h2 := hle (-δ) (by rwa [abs_neg, abs_of_pos hδpos])
    have h1' : (g i).contLinear y ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hδpos
    have h2' : 0 ≤ (g i).contLinear y := by nlinarith
    exact le_antisymm h1' h2'
  -- the gauge
  let F : Option (Fin n) → (Fin m → ℝ) →ₗ[ℝ] ℝ := fun j => match j with
    | none => 0
    | some i => if 0 < a i then (a i)⁻¹ • ((g i).contLinear : (Fin m → ℝ) →ₗ[ℝ] ℝ) else 0
  have hne : (Finset.univ : Finset (Option (Fin n))).Nonempty := Finset.univ_nonempty
  let γ : (Fin m → ℝ) → ℝ := fun y => Finset.univ.sup' hne fun j => F j y
  have hγpa : IsPiecewiseAffineOn γ univ :=
    isPiecewiseAffineOn_supAffine _ hne fun j => (F j).toContinuousLinearMap.toContinuousAffineMap
  have hhom : ∀ (t : ℝ) y, 0 ≤ t → γ (t • y) = t * γ y := fun t y ht =>
    sup'_smul_of_nonneg _ hne F ht y
  have hmemP : ∀ y, γ y ≤ 1 ↔ y ∈ P := by
    intro y
    rw [Finset.sup'_le_iff, hPg]
    constructor
    · intro h i
      rw [hg]
      rcases (ha0 i).lt_or_eq with hpos | hzero
      · have := h (some i) (Finset.mem_univ _)
        simp only [F, hpos, ↓reduceIte, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          smul_eq_mul] at this
        rw [inv_mul_le_iff₀ hpos, mul_one] at this
        linarith
      · rw [hlin0 i hzero.symm, ← hzero]
        simp
    · intro h j _
      cases j with
      | none => simp [F]
      | some i =>
        simp only [F]
        split_ifs with hpos
        · have := h i
          rw [hg] at this
          simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
          rw [inv_mul_le_iff₀ hpos, mul_one]
          linarith
        · simp
  have hpos : ∀ y, y ≠ 0 → 0 < γ y := by
    intro y hy
    by_contra hle
    push Not at hle
    obtain ⟨R, hR⟩ := hP.2.isBounded.subset_closedBall 0
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
    set t : ℝ := (R + 1) / ‖y‖
    have hR0 : 0 ≤ R := by
      have := hR h0P
      simpa using this
    have ht : 0 ≤ t := by positivity
    have hmem : t • y ∈ P := (hmemP _).1 (by rw [hhom t y ht]; nlinarith)
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht,
      div_mul_cancel₀ _ hny.ne'] at this
    linarith
  have hset : {y | γ y ≤ 1} = P := Set.ext hmemP
  rw [← hset]
  exact (TopComb.RegNbhd.isPLBall_gauge hγpa hhom hpos).1

open TopComb in
/-- **A cell in `ℝ^m` with an interior point is a PL `m`-ball** (in the sense of 2612.02152, which
also matches interiors). -/
theorem isPLBall_of_mem_interior {P : Set (Fin m → ℝ)} (hP : IsConvexCell P) {c : Fin m → ℝ}
    (hc : c ∈ interior P) : TopComb.IsPLBall m P := by
  let T := TopComb.RegNbhd.scaleShift 1 one_ne_zero c
  have hT : ∀ x, T x = x + c := fun x => by
    rw [TopComb.RegNbhd.scaleShift_apply, one_smul]
  have hQ : IsConvexCell (T ⁻¹' P) :=
    ⟨hP.1.preimage T.toContinuousAffineMap, T.toHomeomorph.isCompact_preimage.2 hP.2⟩
  have h0 : (0 : Fin m → ℝ) ∈ interior (T ⁻¹' P) := by
    have hint : interior (T ⁻¹' P) = T ⁻¹' interior P :=
      (T.toHomeomorph.preimage_interior P).symm
    rw [hint]
    change T 0 ∈ interior P
    rwa [hT, zero_add]
  have := TopComb.RegNbhd.IsPLBall.image_affineEquiv
    (isPLBall_of_zero_mem_interior hQ h0) T
  rwa [image_preimage_eq _ T.surjective] at this

/-! ### Cells of any dimension -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An affine chart of the affine span of a nonempty set `P`: an affine map `ι` from
`ℝ^n` (`n = dim P`) onto `affineSpan P`, with an ambient affine left inverse `π`. -/
theorem exists_affineChart {P : Set E} {p₀ : E} (hp₀ : p₀ ∈ P) :
    ∃ (ι : (Fin (Module.finrank ℝ (vectorSpan ℝ P)) → ℝ) →ᴬ[ℝ] E)
      (π : E →ᴬ[ℝ] (Fin (Module.finrank ℝ (vectorSpan ℝ P)) → ℝ)),
      (∀ t, π (ι t) = t) ∧ P ⊆ range ι ∧ ∀ t, ι t ∈ affineSpan ℝ P := by
  set D := vectorSpan ℝ P
  set n := Module.finrank ℝ D
  let b : Module.Basis (Fin n) ℝ D := Module.finBasisOfFinrankEq ℝ D rfl
  obtain ⟨C, hDC⟩ := Submodule.exists_isCompl D
  let L : (Fin n → ℝ) →ₗ[ℝ] E := D.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let Lπ : E →ₗ[ℝ] (Fin n → ℝ) := b.equivFun.toLinearMap ∘ₗ D.projectionOnto C hDC
  have hL : ∀ t, Lπ (L t) = t := fun t => by
    change b.equivFun (D.projectionOnto C hDC ((b.equivFun.symm t : D) : E)) = t
    rw [Submodule.projectionOnto_apply_left, LinearEquiv.apply_symm_apply]
  let ι : (Fin n → ℝ) →ᴬ[ℝ] E :=
    ⟨⟨fun t => L t + p₀, L, fun t v => by simp only [vadd_eq_add, map_add]; abel⟩,
      (L.continuous_of_finiteDimensional.add continuous_const)⟩
  let π : E →ᴬ[ℝ] (Fin n → ℝ) :=
    ⟨⟨fun x => Lπ (x - p₀), Lπ, fun x v => by simp only [vadd_eq_add]; rw [add_sub_assoc, map_add]⟩,
      (Lπ.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))⟩
  refine ⟨ι, π, fun t => ?_, fun x hx => ?_, fun t => ?_⟩
  · change Lπ (L t + p₀ - p₀) = t
    rw [add_sub_cancel_right, hL]
  · have hxD : x - p₀ ∈ D := vsub_mem_vectorSpan ℝ hx hp₀
    refine ⟨b.equivFun ⟨x - p₀, hxD⟩, ?_⟩
    change L (b.equivFun ⟨x - p₀, hxD⟩) + p₀ = x
    simp [L]
  · change L t +ᵥ p₀ ∈ affineSpan ℝ P
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ P hp₀)
    rw [direction_affineSpan]
    exact (b.equivFun.symm t).2

open TopComb in
/-- **Cells are PL balls**: a nonempty cell of dimension `n` (that is, `dim vectorSpan = n`) in a
finite-dimensional real normed space is a PL `n`-ball. -/
theorem isPLBall_of_isCell {P : Set E} (hP : IsConvexCell P) (hne : P.Nonempty) :
    IsPLBallE (Module.finrank ℝ (vectorSpan ℝ P)) P := by
  set n := Module.finrank ℝ (vectorSpan ℝ P)
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ch, pr, hπι, hPι, hιspan⟩ := exists_affineChart hp₀
  -- the cell in the chart
  set Q : Set (Fin n → ℝ) := ch ⁻¹' P
  have hQP : pr '' P = Q := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := hPι hx
      simpa [Q, hπι] using hx
    · intro ht
      exact ⟨ch t, ht, hπι t⟩
  have hπinj : InjOn pr P := fun x hx y hy hxy => by
    obtain ⟨s, rfl⟩ := hPι hx
    obtain ⟨s', rfl⟩ := hPι hy
    rw [hπι, hπι] at hxy
    rw [hxy]
  have hQ : IsConvexCell Q := ⟨hP.1.preimage ch, hQP ▸ hP.2.image pr.continuous⟩
  -- `Q` has an interior point: it contains an affinely spanning family
  have hint : (interior Q).Nonempty := by
    rw [hQ.1.convex.interior_nonempty_iff_affineSpan_eq_top]
    have hspan : affineSpan ℝ (pr '' P) = (affineSpan ℝ P).map pr.toAffineMap :=
      (AffineSubspace.map_span pr.toAffineMap P).symm
    rw [← hQP, eq_top_iff]
    intro t _
    have hmem : ch t ∈ affineSpan ℝ P := hιspan t
    have := AffineSubspace.mem_map.2 ⟨ch t, hmem, hπι t⟩
    rwa [← hspan] at this
  obtain ⟨c, hc⟩ := hint
  have hball : TopComb.IsPLBall n Q := isPLBall_of_mem_interior hQ hc
  have hballIn : IsPLBallIn n Q := by
    obtain ⟨φ, hφ, hinj, him, -⟩ := hball
    exact ⟨φ, hφ, hinj, him⟩
  obtain ⟨e⟩ := isPLBall_iff_isPLBallIn.2 hballIn
  exact ⟨e.trans (PLEquiv.ofInjOn' hP.isCompactPolyhedron
    (isPLOn_continuousAffineMap pr P) hπinj hQP).symm⟩

end Chart

/-! ### Standard faces and combinatorial balls -/

section Std

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard face of `ι → ℝ` spanned by the coordinate vectors of `V`. -/
def stdFace (V : Finset ι) : Set (ι → ℝ) :=
  convexHull ℝ ((V.image fun v => Pi.single v (1 : ℝ) : Finset (ι → ℝ)) : Set (ι → ℝ))

theorem affineIndependent_stdFace (V : Finset ι) :
    AffineIndependent ℝ ((↑) : ↥((V.image fun v => Pi.single v (1 : ℝ) : Finset (ι → ℝ)) :
      Set (ι → ℝ)) → ι → ℝ) :=
  (Pi.linearIndependent_single_one ι ℝ).affineIndependent.range.mono fun _ hx => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨v, rfl⟩

theorem mem_stdFace_iff {V : Finset ι} {z : ι → ℝ} :
    z ∈ stdFace V ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧ ∀ i ∉ V, z i = 0 := by
  constructor
  · intro hz
    suffices h : z ∈ {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i ∉ V, y i = 0} from h
    refine convexHull_min ?_ ?_ hz
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [Pi.single_apply]
        split_ifs <;> norm_num
      · simp
      · rw [Pi.single_apply]
        split_ifs with h
        · subst h
          exact absurd hv hi
        · rfl
    · intro a ha b hb s t hs ht hst
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hs (ha.1 i)) (mul_nonneg ht (hb.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ha.2.1, hb.2.1, hst, mul_one]
      · simp [ha.2.2 i hi, hb.2.2 i hi]
  · rintro ⟨hnn, hsum, hzero⟩
    have hz : z = ∑ v ∈ V, z v • Pi.single v (1 : ℝ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hi
      · rfl
      · exact hzero i hi
    have hsumV : ∑ v ∈ V, z v = 1 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ V) fun i _ hi => hzero i hi
    rw [hz]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hnn v) hsumV fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))

/-- The coordinate image of the full simplex on `V` is the standard face on `V`. -/
theorem realizedCoords_simplex (V : Finset ι) :
    realizedCoords (PreAbstractSimplicialComplex.simplex V) = stdFace V := by
  ext z
  rw [mem_realizedCoords_iff, mem_stdFace_iff, PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro ⟨hnn, hsum, -, hV⟩
    refine ⟨hnn, hsum, fun i hi => ?_⟩
    by_contra h
    exact hi (hV (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  · rintro ⟨hnn, hsum, hV⟩
    refine ⟨hnn, hsum, ?_, fun i hi => ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      simp only [Finset.mem_univ, not_not, true_implies] at hemp
      simp [hemp] at hsum
    · by_contra h
      exact (Finset.mem_filter.1 hi).2 (hV i h)

theorem isCell_stdFace (V : Finset ι) : IsConvexCell (stdFace V) :=
  isCell_convexHull (affineIndependent_stdFace V)

theorem finrank_vectorSpan_stdFace {V : Finset ι} {n : ℕ} (hV : V.card = n + 1) :
    Module.finrank ℝ (vectorSpan ℝ (stdFace V)) = n := by
  rw [stdFace, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have hcard : Fintype.card ↥((V.image fun v => Pi.single v (1 : ℝ) : Finset (ι → ℝ)) :
      Set (ι → ℝ)) = n + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [Finset.card_image_of_injective _ (Pi.single_left_injective (one_ne_zero (α := ℝ))), hV]
  have h := (affineIndependent_stdFace V).finrank_vectorSpan hcard
  rwa [Subtype.range_coe] at h

/-- The coordinate image of a full simplex with `n + 1` vertices is a PL `n`-ball. -/
theorem isPLBall_realizedCoords_simplex {V : Finset ι} {n : ℕ} (hV : V.card = n + 1) :
    IsPLBallE n (realizedCoords (simplex V)) := by
  rw [realizedCoords_simplex]
  have hne : (stdFace V).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < V.card)
    exact ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))⟩
  have := isPLBall_of_isCell (isCell_stdFace V) hne
  rwa [finrank_vectorSpan_stdFace hV] at this

/-- **Combinatorial balls are PL balls** (on a finite vertex type; TauCeti's
`StellarEquivalentUpToRelabeling.plHomeomorphic`). -/
theorem isPLBall_realizedCoords_of_isCombinatorialBall {A : PreAbstractSimplicialComplex ι}
    {n : ℕ} (h : A.IsCombinatorialBall n) : IsPLBallE n (realizedCoords A) := by
  obtain ⟨V, hV, hst⟩ := isCombinatorialBall_iff.1 h
  obtain ⟨e⟩ := PLHomeomorphic.nonempty_plEquiv hst.plHomeomorphic
  obtain ⟨e₀⟩ := isPLBall_realizedCoords_simplex hV
  exact ⟨e₀.trans e.symm⟩

end Std

end TopComb
