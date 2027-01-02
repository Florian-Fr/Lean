import SphericalRips.RipsLawDesc
import SphericalRips.RipsJoinRecovery
import TopComb.MetricThickening.Vietoris.Integral
import TopComb.MetricThickening.CriticalSphere.SimplexModuli
import TopComb.Rips.Plateau.ThirdMoment
import TopComb.Rips.Plateau.LabelledSimplices

/-!
# Balanced laws near the simplex scale: geometry and the merged law

Manuscript, Section `sec:initial` (clusters and the recovery of a regular simplex), in the
non-merging law spaces `B'_N` (`BLaw`, modules `RipsLaw*`). This file collects
the ingredients of Proposition `prop:initial` that do not move laws.

* `sum_eq_of_lawKey_eq`, `lawKey_labelwise`: sums `∑ᵢ F(xᵢ, pᵢ)` with `F(x, 0) = 0`, and keys of
  label-wise images, only see the key of `(x, p)`.
* `exists_vertex_near` (the *cluster* estimate): a unit vector whose inner products with all
  vertices of an inscribed regular simplex are at least `-1/d - κ` lies within `√(2dκ)` of a
  vertex. This is the estimate `max qᵢ ≥ 1 - O(ε)` of the manuscript, with the explicit constant
  coming from the tight-frame identities of the simplex (`sum_inner_sq_of_regular`).
* `nearV x P`: the vertex of `P ∈ Q_d` near `x`, written as an integral of a cut-off so that it is
  jointly continuous (`continuous_nearV`) and equal to the vertex within distance `1/3`
  (`nearV_eq`).
* `lawOf z`: the merged law `∑ᵢ pᵢ δ_{xᵢ}` of a point of `E_N`, continuous for the Wasserstein
  metric, depending only on the key (`lawOf_eq_of_lawKey_eq`), balanced, of diameter at most the
  level (`dist_le_of_mem_support_lawOf`).
* At the simplex scale `ζ_n` (`-cos ζ_n = 1/d`): `critLaw z ∈ Q_d` is the merged law, a uniform law
  on an inscribed regular simplex (Lemma 2.3 of Lim–Mémoli–Wang, `zeroMeanLaws`); every label of
  `z`, including labels of weight zero, sits at one of its vertices (`exists_vertex_eq_crit`),
  and the labels at a vertex carry total weight `1/(d+1)` (`sum_weight_vertex_crit`).
-/

noncomputable section

open Finset Topology Real
open scoped RealInnerProductSpace
open TopComb TopComb.CriticalSphere TopComb.Discontinuity TopComb.Rips.Plateau

namespace SphericalRips.Law

/-! ## Sums and keys -/

section Keys

variable {m N : ℕ}

theorem sum_eq_lawKey_map {M : Type*} [AddCommMonoid M] (z : (Fin N → Eu m) × (Fin N → ℝ))
    (F : Eu m × ℝ → M) (hF : ∀ x, F (x, 0) = 0) :
    ∑ i, F (z.1 i, z.2 i) = ((lawKey z).map F).sum := by
  set M0 := Finset.univ.val.map fun i => (z.1 i, z.2 i)
  have h1 : ∑ i, F (z.1 i, z.2 i) = (M0.map F).sum := by
    rw [Multiset.map_map]; rfl
  have h2 : (M0.map F).sum = ((M0.filter fun a => a.2 ≠ 0).map F).sum +
      ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
  have h3 : ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum = 0 := by
    refine Multiset.sum_eq_zero fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have h := not_not.mp (Multiset.mem_filter.mp ha).2
    obtain ⟨x, p⟩ := a
    simp only at h
    subst h
    exact hF x
  rw [h1, h2, h3, add_zero]; rfl

/-- **Sums that see only the key.** -/
theorem sum_eq_of_lawKey_eq {M : Type*} [AddCommMonoid M] {z z' : (Fin N → Eu m) × (Fin N → ℝ)}
    (h : lawKey z = lawKey z') (F : Eu m × ℝ → M) (hF : ∀ x, F (x, 0) = 0) :
    ∑ i, F (z.1 i, z.2 i) = ∑ i, F (z'.1 i, z'.2 i) := by
  rw [sum_eq_lawKey_map z F hF, sum_eq_lawKey_map z' F hF, h]

/-- The label-wise image of a weighted tuple under a map of (point, weight) pairs. -/
def labelwise (φ : Eu m × ℝ → Eu m × ℝ) (z : (Fin N → Eu m) × (Fin N → ℝ)) :
    (Fin N → Eu m) × (Fin N → ℝ) :=
  (fun i => (φ (z.1 i, z.2 i)).1, fun i => (φ (z.1 i, z.2 i)).2)

/-- **Keys of label-wise images**: a map preserving the nonvanishing of the weight acts on keys. -/
theorem lawKey_labelwise (φ : Eu m × ℝ → Eu m × ℝ) (hφ : ∀ a, (φ a).2 ≠ 0 ↔ a.2 ≠ 0)
    (z : (Fin N → Eu m) × (Fin N → ℝ)) : lawKey (labelwise φ z) = (lawKey z).map φ := by
  unfold lawKey labelwise
  have h1 : (Finset.univ.val.map fun i => ((φ (z.1 i, z.2 i)).1, (φ (z.1 i, z.2 i)).2)) =
      (Finset.univ.val.map fun i => (z.1 i, z.2 i)).map φ := by
    rw [Multiset.map_map]; rfl
  rw [h1, Multiset.filter_map]
  congr 2
  funext a
  exact propext (hφ a)

theorem lawKey_labelwise_eq (φ : Eu m × ℝ → Eu m × ℝ) (hφ : ∀ a, (φ a).2 ≠ 0 ↔ a.2 ≠ 0)
    {z z' : (Fin N → Eu m) × (Fin N → ℝ)} (h : lawKey z = lawKey z') :
    lawKey (labelwise φ z) = lawKey (labelwise φ z') := by
  rw [lawKey_labelwise φ hφ, lawKey_labelwise φ hφ, h]

end Keys

/-! ## The cluster estimate for regular simplices -/

section Simplex

variable {n : ℕ}

theorem finrank_pos_sphereAmbient (n : ℕ) : 0 < Module.finrank ℝ (SphereAmbient n) := by
  rw [finrank_sphereAmbient]; omega

theorem finrank_cast_sphereAmbient (n : ℕ) :
    (Module.finrank ℝ (SphereAmbient n) : ℝ) = (n : ℝ) + 1 := by
  rw [finrank_sphereAmbient]; push_cast; ring

/-- A unit vector as a point of the angular sphere. -/
def toSph (v : Eu (n + 1)) (hv : ‖v‖ = 1) : AngSphere (SphereAmbient n) :=
  ⟨v, by simpa using hv⟩

@[simp] theorem coe_toSph (v : Eu (n + 1)) (hv : ‖v‖ = 1) : ((toSph v hv : AngSphere _) :
    Eu (n + 1)) = v := rfl

theorem continuous_toSph {Z : Type*} [TopologicalSpace Z] {f : Z → Eu (n + 1)}
    (hf : Continuous f) (hu : ∀ z, ‖f z‖ = 1) :
    Continuous fun z => (toSph (f z) (hu z) : AngSphere (SphereAmbient n)) :=
  (AngSphere.homeomorph (E := SphereAmbient n)).symm.continuous.comp
    (hf.subtype_mk fun z => by simpa using hu z)

/-- The inner product of two distinct vertices of an inscribed regular simplex. -/
theorem inner_vertex_of_regular {V : Finset (AngSphere (SphereAmbient n))}
    (hV : IsRegularSphereSimplex V) {v w : AngSphere (SphereAmbient n)} (hv : v ∈ V)
    (hw : w ∈ V) (hvw : v ≠ w) :
    ⟪(v : Eu (n + 1)), (w : Eu (n + 1))⟫ = -1 / ((n : ℝ) + 1) := by
  rw [hV.2 v hv w hw hvw, finrank_cast_sphereAmbient]

/-- Two distinct vertices of an inscribed regular simplex are at chordal distance at least one. -/
theorem one_le_norm_sub_of_regular {V : Finset (AngSphere (SphereAmbient n))}
    (hV : IsRegularSphereSimplex V) {v w : AngSphere (SphereAmbient n)} (hv : v ∈ V)
    (hw : w ∈ V) (hvw : v ≠ w) : 1 ≤ ‖(v : Eu (n + 1)) - (w : Eu (n + 1))‖ := by
  have hi := inner_vertex_of_regular hV hv hw hvw
  have hsq : ‖(v : Eu (n + 1)) - (w : Eu (n + 1))‖ ^ 2 = 2 + 2 / ((n : ℝ) + 1) := by
    rw [norm_sub_sq_real, AngSphere.coe_norm, AngSphere.coe_norm, hi]; ring
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (1 : ℝ) ≤ ‖(v : Eu (n + 1)) - (w : Eu (n + 1))‖ ^ 2 := by
    rw [hsq]; have : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
    linarith
  nlinarith [norm_nonneg ((v : Eu (n + 1)) - (w : Eu (n + 1)))]

/-- **The cluster estimate.** If a unit vector `y` of `ℝ^d` has inner product at least
`-1/d - κ` with every vertex of an inscribed regular simplex, then it lies within `√(2dκ)` of a
vertex. (Manuscript, Section `sec:initial`, *Clusters*; with `κ = 0` this is the statement that
a point at distance at most `ζ_n` from all vertices is a vertex.) -/
theorem exists_vertex_near {V : Finset (AngSphere (SphereAmbient n))}
    (hV : IsRegularSphereSimplex V) {y : Eu (n + 1)} (hy : ‖y‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ v ∈ V, -1 / ((n : ℝ) + 1) - κ ≤ ⟪y, (v : Eu (n + 1))⟫) :
    ∃ v ∈ V, ‖y - (v : Eu (n + 1))‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) * κ := by
  have hdim := finrank_pos_sphereAmbient n
  set y' : AngSphere (SphereAmbient n) := toSph y hy
  have h1 := sum_inner_eq_zero_of_regular hdim hV y
  have h2 := sum_inner_sq_of_regular hdim hV y'
  have hc : (V.card : ℝ) = (n : ℝ) + 2 := by
    rw [hV.1, finrank_sphereAmbient]; push_cast; ring
  rw [finrank_cast_sphereAmbient] at h2
  have hne : V.Nonempty := by
    rw [← Finset.card_pos, hV.1]; omega
  obtain ⟨v₀, hv₀, hmax⟩ := V.exists_max_image (fun v => ⟪y, (v : Eu (n + 1))⟫) hne
  set M := ⟪y, (v₀ : Eu (n + 1))⟫
  set d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by positivity
  set c := 1 / d + κ
  have hterm : ∀ v ∈ V, 0 ≤ (M - ⟪y, (v : Eu (n + 1))⟫) * (⟪y, (v : Eu (n + 1))⟫ + c) := by
    intro v hv
    refine mul_nonneg (by linarith [hmax v hv]) ?_
    have := h v hv
    have e : -1 / d = -(1 / d) := by ring
    rw [e] at this
    linarith
  have hsum := Finset.sum_nonneg hterm
  have hexp : ∑ v ∈ V, (M - ⟪y, (v : Eu (n + 1))⟫) * (⟪y, (v : Eu (n + 1))⟫ + c) =
      M * c * (V.card : ℝ) + (M - c) * ∑ v ∈ V, ⟪y, (v : Eu (n + 1))⟫ -
        ∑ v ∈ V, ⟪(y' : Eu (n + 1)), (v : Eu (n + 1))⟫ ^ 2 := by
    have : ∀ v ∈ V, (M - ⟪y, (v : Eu (n + 1))⟫) * (⟪y, (v : Eu (n + 1))⟫ + c) =
        M * c + (M - c) * ⟪y, (v : Eu (n + 1))⟫ - ⟪(y' : Eu (n + 1)), (v : Eu (n + 1))⟫ ^ 2 :=
      fun v _ => by simp only [y', coe_toSph]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hexp, h1, h2, hc] at hsum
  -- `M (1/d + κ) ≥ 1/d`
  have hMc : 1 / d ≤ M * c := by
    have e : ((n : ℝ) + 2) = d + 1 := by simp only [d]; ring
    rw [e] at hsum
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    have : (d + 1) * (1 / d) ≤ (d + 1) * (M * c) := by
      have e2 : 1 + 1 / d = (d + 1) * (1 / d) := by field_simp
      nlinarith
    exact le_of_mul_le_mul_left this hd1
  have hM1 : M ≤ 1 := by
    have := real_inner_le_norm y (v₀ : Eu (n + 1))
    rw [hy, AngSphere.coe_norm] at this
    linarith
  have hdist : ‖y - (v₀ : Eu (n + 1))‖ ^ 2 = 2 - 2 * M := by
    rw [norm_sub_sq_real, hy, AngSphere.coe_norm]; ring
  refine ⟨v₀, hv₀, ?_⟩
  rw [hdist]
  -- from `M/d + Mκ ≥ 1/d`: `1 - M ≤ d κ M ≤ d κ`
  have hκM : M * κ ≤ κ := by nlinarith
  have : 1 - M ≤ d * κ := by
    have e : M * c = M / d + M * κ := by simp only [c]; ring
    rw [e] at hMc
    have h3 : 1 / d - M / d ≤ κ := by linarith
    have h4 : (1 - M) / d ≤ κ := by rw [sub_div]; linarith
    rwa [div_le_iff₀ hd, mul_comm] at h4
  nlinarith

/-- The cut-off function: `1` on `[0, 1/3]`, `0` on `[2/3, ∞)`. -/
def nearCut (r : ℝ) : ℝ := max 0 (min 1 (2 - 3 * r))

theorem continuous_nearCut : Continuous nearCut := by unfold nearCut; fun_prop

theorem nearCut_of_le {r : ℝ} (h : r ≤ 1 / 3) : nearCut r = 1 := by
  unfold nearCut
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem nearCut_of_ge {r : ℝ} (h : 2 / 3 ≤ r) : nearCut r = 0 := by
  unfold nearCut
  rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

theorem abs_nearCut_le (r : ℝ) : |nearCut r| ≤ 1 := by
  unfold nearCut
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

/-- **The vertex of `P ∈ Q_d` near `x`**, `(d + 1) ∫ nearCut(‖x - v‖) v dP(v)`. -/
def nearV (n : ℕ) (x : Eu (n + 1)) (P : SimplexSpace n) : Eu (n + 1) :=
  ((n : ℝ) + 2) • FiniteProbability.linearExtVec
    (fun v : AngSphere (SphereAmbient n) => nearCut ‖x - (v : Eu (n + 1))‖ • (v : Eu (n + 1)))
    P.1.1

theorem linearExtVec_eq_single {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : FiniteProbability X) (f : X → E) {x₀ : X} (hx₀ : x₀ ∈ μ.weights.support)
    (h : ∀ x ∈ μ.weights.support, x ≠ x₀ → f x = 0) :
    FiniteProbability.linearExtVec f μ = μ.weights x₀ • f x₀ := by
  unfold FiniteProbability.linearExtVec Finsupp.sum
  exact Finset.sum_eq_single x₀ (fun x hx hne => by
    show μ.weights x • f x = 0
    rw [h x hx hne, smul_zero])
    (fun h' => absurd hx₀ h')

/-- Within distance `1/3` of a vertex, `nearV` is that vertex. -/
theorem nearV_eq {x : Eu (n + 1)} {P : SimplexSpace n} {v₀ : AngSphere (SphereAmbient n)}
    (hv₀ : v₀ ∈ P.1.1.weights.support) (hx : ‖x - (v₀ : Eu (n + 1))‖ ≤ 1 / 3) :
    nearV n x P = v₀ := by
  have hV := isRegularSphereSimplex_support P
  rw [nearV, linearExtVec_eq_single P.1.1 _ hv₀]
  · rw [weights_simplexSpace P hv₀]
    have h1 : nearCut ‖x - (v₀ : Eu (n + 1))‖ = 1 := nearCut_of_le hx
    have : ((n : ℝ) + 2) • ((1 / ((n : ℝ) + 2)) •
        (nearCut ‖x - (v₀ : Eu (n + 1))‖ • (v₀ : Eu (n + 1)))) = (v₀ : Eu (n + 1)) := by
      rw [h1, one_smul, smul_smul]
      have : ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) = 1 := by field_simp
      rw [this, one_smul]
    exact this
  · intro v hv hne
    have h1 := one_le_norm_sub_of_regular hV hv hv₀ hne
    have h2 : 2 / 3 ≤ ‖x - (v : Eu (n + 1))‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (v : Eu (n + 1)) x (v₀ : Eu (n + 1))
      rw [norm_sub_rev (v : Eu (n + 1)) x] at this
      linarith
    show nearCut ‖x - (v : Eu (n + 1))‖ • (v : Eu (n + 1)) = 0
    rw [nearCut_of_ge h2, zero_smul]

theorem continuous_nearV {Z : Type*} [TopologicalSpace Z] {f : Z → Eu (n + 1)}
    {P : Z → SimplexSpace n} (hf : Continuous f) (hP : Continuous P) :
    Continuous fun z => nearV n (f z) (P z) := by
  unfold nearV
  refine Continuous.const_smul (M := ℝ) (FiniteProbability.continuous_linearExtVec_of_norm_le
    (E := Eu (n + 1)) (x₀ := (Classical.arbitrary (AngSphere (SphereAmbient n))))
    (continuous_subtype_val.comp (continuous_subtype_val.comp hP)) ?_ ?_) _
  · have hc : Continuous fun q : Z × AngSphere (SphereAmbient n) => (q.2 : Eu (n + 1)) :=
      AngSphere.continuous_coe.comp continuous_snd
    exact (continuous_nearCut.comp ((hf.comp continuous_fst).sub hc).norm).smul hc
  · intro z v
    refine le_trans ?_ (FiniteProbability.one_le_radialWeight _ _)
    rw [norm_smul, AngSphere.coe_norm, mul_one, Real.norm_eq_abs]
    exact abs_nearCut_le _

end Simplex

/-! ## The merged law of a point of `E_N` -/

section Law

variable {n N : ℕ} {α : ℝ} {C : Finset (Eu (n + 1)) → Prop}

/-- The weights of a point of `E_N` as a point of the probability simplex. -/
theorem weights_mem_simplexWeights (z : BalLab (n + 1) N α C) :
    z.1.2 ∈ FiniteProbability.simplexWeights N :=
  ⟨z.2.2.2.1, by simpa using z.2.2.2.2.2.1⟩

/-- The points of a point of `E_N` on the angular sphere. -/
def sphPts (z : BalLab (n + 1) N α C) : Fin N → AngSphere (SphereAmbient n) :=
  fun j => toSph (z.1.1 j) (z.2.1.1 j)

/-- **The merged law** `∑ᵢ pᵢ δ_{xᵢ}` of a point of `E_N`. -/
def lawOf (z : BalLab (n + 1) N α C) : FiniteProbability (AngSphere (SphereAmbient n)) :=
  FiniteProbability.simplexLaw (sphPts z) z.1.2 (weights_mem_simplexWeights z)

theorem continuous_lawOf :
    Continuous (lawOf : BalLab (n + 1) N α C →
      FiniteProbability (AngSphere (SphereAmbient n))) := by
  let par : BalLab (n + 1) N α C →
      MetricThickening.simplexLawParams (AngSphere (SphereAmbient n)) π N :=
    fun z => ⟨(sphPts z, z.1.2), weights_mem_simplexWeights z, fun i j => AngSphere.dist_le_pi _ _⟩
  have hpar : Continuous par := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_pi fun j => continuous_toSph
        ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)) fun z => z.2.1.1 j
    · exact continuous_snd.comp continuous_subtype_val
  have h := (MetricThickening.isometry_toFiniteProbability.continuous.comp
    (MetricThickening.continuous_simplexLawThick π N)).comp hpar
  exact h

theorem lawOf_weights_apply (z : BalLab (n + 1) N α C) (a : AngSphere (SphereAmbient n)) :
    (lawOf z).weights a = ∑ i, z.1.2 i * (if z.1.1 i = (a : Eu (n + 1)) then 1 else 0) := by
  classical
  rw [lawOf, FiniteProbability.weights_simplexLaw, Finsupp.mapDomain,
    Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.single_apply]
  by_cases h : z.1.1 i = (a : Eu (n + 1))
  · have : sphPts z i = a := Subtype.ext h
    simp [this, h]
  · have : sphPts z i ≠ a := fun h' => h (congrArg Subtype.val h')
    simp [this, h]

/-- The merged law depends only on the key. -/
theorem lawOf_eq_of_lawKey_eq {z z' : BalLab (n + 1) N α C} (h : lawKey z.1 = lawKey z'.1) :
    lawOf z = lawOf z' := by
  classical
  refine FiniteProbability.ext (Finsupp.ext fun a => ?_)
  rw [lawOf_weights_apply, lawOf_weights_apply]
  exact sum_eq_of_lawKey_eq h (fun b => b.2 * (if b.1 = (a : Eu (n + 1)) then 1 else 0))
    fun x => zero_mul _

theorem mem_support_lawOf {z : BalLab (n + 1) N α C} {a : AngSphere (SphereAmbient n)} :
    a ∈ (lawOf z).weights.support ↔ ∃ i, z.1.2 i ≠ 0 ∧ z.1.1 i = (a : Eu (n + 1)) := by
  classical
  rw [Finsupp.mem_support_iff, lawOf_weights_apply]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hx : z.1.1 i = (a : Eu (n + 1))
    · exact ⟨i, fun h0 => hi (by simp [h0]), hx⟩
    · simp [hx] at hi
  · rintro ⟨i, hi, hx⟩
    refine ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (z.2.2.2.1 i) (Ne.symm hi)) ?_)
    have := Finset.single_le_sum (f := fun j => z.1.2 j *
      (if z.1.1 j = (a : Eu (n + 1)) then 1 else 0)) (fun j _ => by
        split_ifs <;> simp [z.2.2.2.1 j]) (Finset.mem_univ i)
    simpa [hx] using this

theorem sphereMean_lawOf (z : BalLab (n + 1) N α C) : sphereMean (lawOf z) = 0 := by
  rw [sphereMean, lawOf, FiniteProbability.weights_simplexLaw,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_fintype _ _ fun _ => by simp]
  have h := z.2.2.2.2.2.2
  simpa [sphPts] using h

/-- The support of the merged law has geodesic diameter at most the level `b`. -/
theorem dist_le_of_mem_support_lawOf {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π)
    {z : BalLab (n + 1) N (-cos b) C} {a a' : AngSphere (SphereAmbient n)}
    (ha : a ∈ (lawOf z).weights.support) (ha' : a' ∈ (lawOf z).weights.support) :
    dist a a' ≤ b := by
  obtain ⟨i, -, hi⟩ := mem_support_lawOf.mp ha
  obtain ⟨j, -, hj⟩ := mem_support_lawOf.mp ha'
  by_cases hij : i = j
  · subst hij
    have : a = a' := Subtype.ext (hi.symm.trans hj)
    rw [this, dist_self]; exact hb0
  · have hp := z.2.1.2 i j hij
    rw [neg_neg, hi, hj] at hp
    rw [AngSphere.dist_eq_arccos]
    calc arccos ⟪(a : SphereAmbient n), (a' : SphereAmbient n)⟫ ≤ arccos (cos b) :=
          arccos_le_arccos hp
      _ = b := arccos_cos hb0 hbπ

/-- Every vertex of the merged law is a label point (of positive weight). -/
theorem exists_label_of_mem_support {z : BalLab (n + 1) N α C}
    {a : AngSphere (SphereAmbient n)} (ha : a ∈ (lawOf z).weights.support) :
    ∃ i, z.1.1 i = (a : Eu (n + 1)) := by
  obtain ⟨i, -, hi⟩ := mem_support_lawOf.mp ha
  exact ⟨i, hi⟩

/-- Label points are compatible with the merged support: `⟪xⱼ, a⟫ ≥ -α` for every `a` in the
support (the label itself included). -/
theorem neg_le_inner_of_mem_support (hα : 0 ≤ α) {z : BalLab (n + 1) N α C}
    {a : AngSphere (SphereAmbient n)} (ha : a ∈ (lawOf z).weights.support) (j : Fin N) :
    -α ≤ ⟪z.1.1 j, (a : Eu (n + 1))⟫ := by
  obtain ⟨i, hi⟩ := exists_label_of_mem_support ha
  rw [← hi]
  by_cases hij : j = i
  · subst hij
    rw [real_inner_self_eq_norm_sq, z.2.1.1 j]; linarith
  · exact z.2.1.2 j i hij

end Law

/-! ## The simplex scale -/

section Crit

variable {n N : ℕ} {C : Finset (Eu (n + 1)) → Prop}

theorem cos_zeta (n : ℕ) : cos (zeta n) = -1 / ((n : ℝ) + 1) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  unfold zeta
  refine cos_arccos ?_ ?_
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

theorem neg_cos_zeta (n : ℕ) : -cos (zeta n) = 1 / ((n : ℝ) + 1) := by
  rw [cos_zeta]; ring

theorem zeta_nonneg (n : ℕ) : 0 ≤ zeta n := arccos_nonneg _

theorem zeta_le_pi (n : ℕ) : zeta n ≤ π := arccos_le_pi _

/-- The merged law of a point of `E_N` at the simplex scale is a point of `Q_d`. -/
def critLaw (z : BalLab (n + 1) N (-cos (zeta n)) C) : SimplexSpace n :=
  ⟨⟨lawOf z, by
    refine (mem_vietorisRipsLe).mpr ⟨(lawOf z).support_nonempty, fun a ha a' ha' => ?_⟩
    rw [regularSimplexAngle_eq]
    exact dist_le_of_mem_support_lawOf (zeta_nonneg n) (zeta_le_pi n) ha ha'⟩,
    sphereMean_lawOf z⟩

@[simp] theorem critLaw_val (z : BalLab (n + 1) N (-cos (zeta n)) C) :
    (critLaw z).1.1 = lawOf z := rfl

theorem continuous_critLaw :
    Continuous (critLaw : BalLab (n + 1) N (-cos (zeta n)) C → SimplexSpace n) :=
  (continuous_lawOf.subtype_mk _).subtype_mk _

theorem critLaw_eq_of_lawKey_eq {z z' : BalLab (n + 1) N (-cos (zeta n)) C}
    (h : lawKey z.1 = lawKey z'.1) : critLaw z = critLaw z' :=
  Subtype.ext (Subtype.ext (lawOf_eq_of_lawKey_eq h))

/-- **At the simplex scale every label sits at a vertex** of the regular simplex `critLaw z`
(labels of weight zero included). -/
theorem exists_vertex_eq_crit (z : BalLab (n + 1) N (-cos (zeta n)) C) (j : Fin N) :
    ∃ v ∈ (critLaw z).1.1.weights.support, (v : Eu (n + 1)) = z.1.1 j := by
  have hV := isRegularSphereSimplex_support (critLaw z)
  have hα : 0 ≤ -cos (zeta n) := by rw [neg_cos_zeta]; positivity
  obtain ⟨v, hv, hd⟩ := exists_vertex_near hV (z.2.1.1 j) le_rfl fun v hv => by
    have := neg_le_inner_of_mem_support hα hv j
    have h2 := neg_cos_zeta n
    have e : -1 / ((n : ℝ) + 1) - 0 = -(1 / ((n : ℝ) + 1)) := by ring
    rw [e]; linarith
  refine ⟨v, hv, ?_⟩
  have : ‖z.1.1 j - (v : Eu (n + 1))‖ ^ 2 ≤ 0 := by simpa using hd
  have h0 : ‖z.1.1 j - (v : Eu (n + 1))‖ = 0 := by
    nlinarith [norm_nonneg (z.1.1 j - (v : Eu (n + 1)))]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- At the simplex scale the labels at a vertex carry total weight `1/(d+1)`. -/
theorem sum_weight_vertex_crit (z : BalLab (n + 1) N (-cos (zeta n)) C)
    {v : AngSphere (SphereAmbient n)} (hv : v ∈ (critLaw z).1.1.weights.support) :
    ∑ i, z.1.2 i * (if z.1.1 i = (v : Eu (n + 1)) then 1 else 0) = 1 / ((n : ℝ) + 2) := by
  rw [← lawOf_weights_apply]
  exact weights_simplexSpace (critLaw z) hv

/-- At the simplex scale two label points are equal or at inner product `-1/d`. -/
theorem inner_label_crit (z : BalLab (n + 1) N (-cos (zeta n)) C) {i j : Fin N}
    (h : z.1.1 i ≠ z.1.1 j) : ⟪z.1.1 i, z.1.1 j⟫ = -1 / ((n : ℝ) + 1) := by
  obtain ⟨v, hv, hvi⟩ := exists_vertex_eq_crit z i
  obtain ⟨w, hw, hwj⟩ := exists_vertex_eq_crit z j
  rw [← hvi, ← hwj]
  refine inner_vertex_of_regular (isRegularSphereSimplex_support _) hv hw fun hvw => h ?_
  rw [← hvi, ← hwj, hvw]

/-- At the simplex scale equality of two label points is an open condition. -/
theorem label_eq_iff_crit (z : BalLab (n + 1) N (-cos (zeta n)) C) (i j : Fin N) :
    z.1.1 i = z.1.1 j ↔ 0 < ⟪z.1.1 i, z.1.1 j⟫ := by
  constructor
  · intro h; rw [h, real_inner_self_eq_norm_sq, z.2.1.1 j]; norm_num
  · intro h
    by_contra hne
    rw [inner_label_crit z hne] at h
    have : 0 < (n : ℝ) + 1 := by positivity
    have : -1 / ((n : ℝ) + 1) < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
    linarith

end Crit

end SphericalRips.Law
