module

public import QuantifyingDiscontinuity.Defs
public import TopComb.Discontinuity.SphereMap
public import TopComb.Tverberg.DeletedProduct
public import TopComb.Embedding.Complexes
public import TopComb.MetricThickening.Realization
public import TopComb.Rips.Critical.RegularSimplexCritical

@[expose] public section

/-!
# Quantified van Kampen–Flores bounds

The deleted square consists of ordered points on disjoint faces. Their normalized image
difference defines the modulus `alpha2` whenever these image points are distinct. Theorem 3.11
of arXiv:2511.07636 gives its spherical Jung lower bound, Theorem 3.10 is the continuous case,
and Theorem 1.3 follows by restriction from the ordinary configuration space.
-/

noncomputable section

open Set TopComb TopComb.Discontinuity TopComb.Examples
open scoped ENNReal

namespace QuantifyingDiscontinuity

variable {N k D : ℕ}

/-- Interchange the points in the deleted square of a simplex skeleton. -/
def deletedSwap (x : X 2 N k) : X 2 N k :=
  ⟨tupAct (Equiv.swap 0 1) x.1, tupAct_mem_X _ x.2⟩

@[simp] theorem deletedSwap_zero (x : X 2 N k) : (deletedSwap x).1 0 = x.1 1 := by
  simp [deletedSwap, tupAct]

@[simp] theorem deletedSwap_one (x : X 2 N k) : (deletedSwap x).1 1 = x.1 0 := by
  simp [deletedSwap, tupAct]

@[simp] theorem deletedSwap_deletedSwap (x : X 2 N k) : deletedSwap (deletedSwap x) = x := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp

theorem isometry_deletedSwap : Isometry (deletedSwap (N := N) (k := k)) := by
  apply Isometry.of_dist_eq
  intro x y
  exact (IsometryEquiv.piCongrLeft' (Y := fun _ : Fin 2 => Fin (N + 1) → ℝ)
    (Equiv.swap 0 1)).isometry.dist_eq x.1 y.1

theorem deletedPair_ne (x : X 2 N k) : x.1 0 ≠ x.1 1 := by
  intro h
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex (x.2.1 0).1
  exact Finset.disjoint_left.mp (x.2.2 0 1 (by decide)) hv (by simpa [← h] using hv)

/-- A coordinate of the deleted square belongs to the simplex skeleton. -/
def deletedPoint (x : X 2 N k) (i : Fin 2) : ((Cx.full N).skel k).space :=
  ⟨x.1 i, (x.2.1 i).1.1, (x.2.1 i).1.2,
    supp_nonempty_of_mem_Simplex (x.2.1 i).1, (x.2.1 i).2⟩

theorem continuous_deletedPoint (i : Fin 2) :
    Continuous (fun x : X 2 N k => deletedPoint x i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

/-- The deleted square includes into the configuration space of the skeleton. -/
def deletedPairToConf : X 2 N k → Conf₂ ((Cx.full N).skel k).space :=
  fun x => ⟨(deletedPoint x 0, deletedPoint x 1),
    fun h => deletedPair_ne x (congrArg Subtype.val h)⟩

theorem continuous_deletedPairToConf : Continuous (deletedPairToConf (N := N) (k := k)) :=
  ((continuous_deletedPoint 0).prodMk (continuous_deletedPoint 1)).subtype_mk _

@[simp] theorem deletedPairToConf_swap (x : X 2 N k) :
    deletedPairToConf (deletedSwap x) = Conf₂.swap (deletedPairToConf x) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> simp [deletedPairToConf, deletedPoint, Conf₂.swap]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized difference on the deleted square, Section 3.3 of arXiv:2511.07636.
The hypothesis states explicitly that points on disjoint faces have different images. -/
def deletedPairPhi (f : (Fin (N + 1) → ℝ) → E)
    (hf : ∀ x ∈ X 2 N k, f (x 0) ≠ f (x 1)) : X 2 N k → AngSphere E :=
  fun x => AngSphere.normalize (f (x.1 0) - f (x.1 1)) (sub_ne_zero.mpr (hf x.1 x.2))

@[simp] theorem deletedPairPhi_swap (f : (Fin (N + 1) → ℝ) → E)
    (hf : ∀ x ∈ X 2 N k, f (x 0) ≠ f (x 1)) (x : X 2 N k) :
    deletedPairPhi f hf (deletedSwap x) = -deletedPairPhi f hf x := by
  apply AngSphere.ext
  simp only [deletedPairPhi, AngSphere.coe_normalize, AngSphere.coe_neg,
    deletedSwap_zero, deletedSwap_one]
  rw [norm_sub_rev, ← smul_neg, neg_sub]

/-- The modulus `α⁽²⁾` on the deleted square, defined in Section 3.3 of arXiv:2511.07636. -/
def alpha2 (f : (Fin (N + 1) → ℝ) → E)
    (hf : ∀ x ∈ X 2 N k, f (x 0) ≠ f (x 1)) : ℝ≥0∞ :=
  Rips.modDisc (deletedPairPhi f hf)

theorem continuous_deletedPairPhi (f : (Fin (N + 1) → ℝ) → E)
    (hf : ∀ x ∈ X 2 N k, f (x 0) ≠ f (x 1))
    (hc : ContinuousOn f ((Cx.full N).skel k).space) : Continuous (deletedPairPhi f hf) := by
  have he (i : Fin 2) : Continuous (fun x : X 2 N k => f (x.1 i)) :=
    hc.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
      (fun x => (deletedPoint x i).2)
  exact AngSphere.continuous_normalize.comp
    (((he 0).sub (he 1)).subtype_mk (fun x => sub_ne_zero.mpr (hf x.1 x.2)))

private def pairVector (v : EuclideanSpace ℝ (Fin D)) : Fin 2 → Fin D → ℝ :=
  fun i j => if i = 0 then v j else -v j

private theorem perm_two_cases (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have h : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  exact h π

/-- The deleted square of the `d`-skeleton of the `(2d+2)`-simplex has no continuous odd map
to the unit sphere in `ℝ^(2d)`, the obstruction used in Theorem 3.11 of arXiv:2511.07636. -/
theorem not_exists_odd_deletedPair (d : ℕ) :
    ¬ ∃ g : C(X 2 (2 * d + 2) d, AngSphere (EuclideanSpace ℝ (Fin (2 * d)))),
      ∀ x, g (deletedSwap x) = -g x := by
  rintro ⟨g, hg⟩
  let F : C(X 2 (2 * d + 2) d, Fin 2 → Fin (2 * d) → ℝ) :=
    ⟨fun x => pairVector (g x : EuclideanSpace ℝ (Fin (2 * d))), by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      dsimp [pairVector]
      split_ifs <;> fun_prop⟩
  apply not_exists_continuousMap_X_Wne_vanKampenFlores d
  refine ⟨F, fun x => ⟨?_, ?_⟩, fun π x => ?_⟩
  · rw [mem_W_iff_forall]
    intro j
    simp [F, pairVector, Fin.sum_univ_two]
  · intro h
    apply (g x).coe_ne_zero
    ext j
    have hj := congrFun (congrFun h 0) j
    simpa [F, pairVector] using hj
  · rcases perm_two_cases π with rfl | rfl
    · simp
    · change pairVector (g (deletedSwap x) : EuclideanSpace ℝ (Fin (2 * d))) =
        tupAct (Equiv.swap 0 1) (pairVector (g x : EuclideanSpace ℝ (Fin (2 * d))))
      rw [hg]
      ext i j
      fin_cases i <;> simp [pairVector, tupAct]

/-- The modulus bound for odd functions on the van Kampen–Flores deleted square. -/
theorem deletedPair_modDisc_lower {d : ℕ} (hd : 1 ≤ d)
    (Φ : X 2 (2 * d + 2) d → AngSphere (EuclideanSpace ℝ (Fin (2 * d))))
    (hΦ : ∀ x, Φ (deletedSwap x) = -Φ x) :
    ENNReal.ofReal (Real.arccos (-1 / (2 * d : ℝ))) ≤ Rips.modDisc Φ := by
  by_contra h
  apply not_exists_odd_deletedPair d
  apply exists_continuous_odd_sphereMap deletedSwap deletedSwap_deletedSwap
    isometry_deletedSwap Φ hΦ
  · simp
    omega
  · simpa using lt_of_not_ge h

/-- Theorem 3.11 of arXiv:2511.07636 for functions that take different values at points on
disjoint faces. -/
theorem theorem_3_11 {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin (2 * d + 3) → ℝ) → EuclideanSpace ℝ (Fin (2 * d)))
    (hf : ∀ x ∈ X 2 (2 * d + 2) d, f (x 0) ≠ f (x 1)) :
    ENNReal.ofReal (Real.arccos (-1 / (2 * d : ℝ))) ≤ alpha2 f hf :=
  deletedPair_modDisc_lower hd _ (deletedPairPhi_swap f hf)

/-- Theorem 3.10 of arXiv:2511.07636: a continuous map of the simplex skeleton to `ℝ^(2d)`
identifies points on disjoint faces. -/
theorem theorem_3_10 {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin (2 * d + 3) → ℝ) → EuclideanSpace ℝ (Fin (2 * d)))
    (hc : ContinuousOn f ((Cx.full (2 * d + 2)).skel d).space) :
    ∃ x ∈ X 2 (2 * d + 2) d, f (x 0) = f (x 1) := by
  by_contra! h
  have hbound := theorem_3_11 hd f h
  have hzero : alpha2 f h = 0 :=
    (Rips.modDisc_eq_zero_iff_continuous _).mpr (continuous_deletedPairPhi f h hc)
  rw [hzero] at hbound
  have hpos : 0 < Real.arccos (-1 / (2 * d : ℝ)) := by
    apply Real.arccos_pos.mpr
    have hdim : (0 : ℝ) < 2 * d := by positivity
    exact (div_neg_of_neg_of_pos (by norm_num) hdim).trans zero_lt_one
  exact (ENNReal.ofReal_pos.mpr hpos).not_ge hbound

/-- Theorem 1.3 of arXiv:2511.07636: every injection of the simplex skeleton into `ℝ^(2d)`
has scale-invariant modulus at least the regular-simplex angle. -/
theorem theorem_1_3 {d : ℕ}
    (f : ((Cx.full (2 * d + 2)).skel d).space → EuclideanSpace ℝ (Fin (2 * d)))
    (hf : Function.Injective f) :
    ENNReal.ofReal (Real.arccos (-1 / (2 * d : ℝ))) ≤ alpha f hf := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- For `d = 0` no injection exists: two vertices of the simplex have the same image.
    obtain ⟨x, hx⟩ := X_nonempty (r := 2) (N := 2 * 0 + 2) (k := 0) (by omega)
    refine absurd (hf ?_) (deletedPairToConf ⟨x, hx⟩).2
    ext i
    exact absurd i.2 (by simp)
  have hlow := deletedPair_modDisc_lower hd
    (normalizedDiff f hf ∘ (deletedPairToConf (N := 2 * d + 2) (k := d))) (fun x => by
      simp only [Function.comp_apply, deletedPairToConf_swap, normalizedDiff_swap])
  exact hlow.trans (Rips.modDisc_comp_le _ _ continuous_deletedPairToConf)

/-- An odd map from the deleted square into `S^(2d)`, obtained from an embedding of the
simplex skeleton into `ℝ^(2d+1)`. -/
def deletedPairSphere (d : ℕ) : C(X 2 (2 * d + 2) d, Sphere (2 * d)) :=
  ⟨fun x => (normalizedDiff (Embedding.skeletonEmbedding d)
      (Embedding.skeletonEmbedding_injective d) (deletedPairToConf x)).toSphere,
    AngSphere.homeomorph.continuous.comp
      ((continuous_normalizedDiff _ (Embedding.skeletonEmbedding_injective d)
        (Embedding.skeletonEmbedding d).continuous).comp continuous_deletedPairToConf)⟩

@[simp] theorem deletedPairSphere_swap (d : ℕ) (x : X 2 (2 * d + 2) d) :
    deletedPairSphere d (deletedSwap x) = -deletedPairSphere d x := by
  change (normalizedDiff (Embedding.skeletonEmbedding d) (Embedding.skeletonEmbedding_injective d)
    (deletedPairToConf (deletedSwap x))).toSphere =
    -(normalizedDiff (Embedding.skeletonEmbedding d) (Embedding.skeletonEmbedding_injective d)
      (deletedPairToConf x)).toSphere
  rw [deletedPairToConf_swap, normalizedDiff_swap, AngSphere.toSphere_neg]

/-- The remark after Theorem 3.11 of arXiv:2511.07636: the deleted square admits an odd map
to the sphere's metric thickening at the regular-simplex angle. -/
theorem exists_map_thickening_simplexAngle {d : ℕ} (hd : 1 ≤ d) :
    ∃ g : C(X 2 (2 * d + 2) d,
        MetricThickening (Rips.GeoSphere (2 * d - 1)) (Rips.simplexAngle (2 * d - 1))),
      ∀ x, g (deletedSwap x) = MetricThickening.map
        (fun z : Rips.GeoSphere (2 * d - 1) => -z)
        (fun z w => (Rips.GeoSphere.dist_neg_neg z w).le) (g x) := by
  have hn : 1 ≤ 2 * d - 1 := by omega
  have hdim : 2 * d - 1 + 1 = 2 * d := by omega
  have hc := Rips.coindexGE_thickening (2 * d - 1) (Rips.simplexAngle_lt_pi hn)
    (Real.arccos_nonneg _) (Rips.coindex_simplexAngle hn)
  rw [hdim] at hc
  obtain ⟨u, hu⟩ := hc
  refine ⟨u.comp (deletedPairSphere d), fun x => ?_⟩
  change u (deletedPairSphere d (deletedSwap x)) = _
  rw [deletedPairSphere_swap]
  exact hu _

end QuantifyingDiscontinuity
