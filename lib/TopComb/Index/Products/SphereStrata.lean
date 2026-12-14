module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-!
# Coordinate strata in products of spheres

The intersection of a product of unit spheres with coordinate hyperplanes has a finite
differentiable atlas: choose a nonzero coordinate in each block, set that coordinate to `1`
or `-1`, and normalize. The dimension bound for differentiable images, including a time
interval, supplies the avoidance argument for Lemma 2.3 of arXiv:1902.00935.
-/

noncomputable section

open Set Metric Module

namespace TopComb.Products

variable {k : ℕ} (n : Fin k → ℕ)

/-- The Euclidean ambient space of a product of spheres of dimensions `n i`. -/
abbrev SphereAmbient := ∀ i, EuclideanSpace ℝ (Fin (n i + 1))

/-- The sphere product with the coordinates in `s i` set to zero in block `i`. -/
def sphereStratum (s : ∀ i, Finset (Fin (n i + 1))) : Set (SphereAmbient n) :=
  {z | (∀ i, ‖z i‖ = 1) ∧ ∀ i, ∀ j ∈ s i, z i j = 0}

namespace SphereStratum

variable {n} (s : ∀ i, Finset (Fin (n i + 1)))

/-- A coordinate outside the imposed coordinate hyperplanes in each factor. -/
abbrev Pivot := ∀ i, {j : Fin (n i + 1) // j ∉ s i}

/-- The free coordinates in an affine chart of a coordinate sphere stratum. -/
abbrev ChartSource (p : Pivot s) :=
  ∀ i, {j : Fin (n i + 1) // j ∉ insert (p i).1 (s i)} → ℝ

/-- Insertion of the free coordinates into one ambient block. -/
def insertL (i : Fin k) (p : Pivot s) :
    ({j : Fin (n i + 1) // j ∉ insert (p i).1 (s i)} → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (n i + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun j =>
        if h : j ∉ insert (p i).1 (s i) then v ⟨j, h⟩ else 0
      map_add' := by
        intro v w
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro a v
        ext j
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

theorem insertL_apply (i : Fin k) (p : Pivot s)
    (v : {j : Fin (n i + 1) // j ∉ insert (p i).1 (s i)} → ℝ)
    (j : Fin (n i + 1)) :
    insertL s i p v j =
      if h : j ∉ insert (p i).1 (s i) then v ⟨j, h⟩ else 0 := rfl

/-- The affine chart before normalization; its pivot coordinate is `1` or `-1`. -/
def affine (p : Pivot s) (b : Fin k → Bool) (v : ChartSource s p) (i : Fin k) :
    EuclideanSpace ℝ (Fin (n i + 1)) :=
  PiLp.single 2 (p i).1 (if b i then 1 else -1) + insertL s i p (v i)

theorem affine_pivot (p : Pivot s) (b : Fin k → Bool) (v : ChartSource s p) (i : Fin k) :
    affine s p b v i (p i).1 = if b i then 1 else -1 := by
  simp [affine, insertL_apply]

theorem affine_ne_zero (p : Pivot s) (b : Fin k → Bool) (v : ChartSource s p) (i : Fin k) :
    affine s p b v i ≠ 0 := by
  intro h
  have h' := congrArg (fun x : EuclideanSpace ℝ (Fin (n i + 1)) => x (p i).1) h
  rw [affine_pivot] at h'
  cases hbi : b i <;> simp [hbi] at h'

/-- Normalization of an affine chart in every factor. -/
def chart (p : Pivot s) (b : Fin k → Bool) (v : ChartSource s p) : SphereAmbient n :=
  fun i => ‖affine s p b v i‖⁻¹ • affine s p b v i

theorem differentiable_chart (p : Pivot s) (b : Fin k → Bool) :
    Differentiable ℝ (chart s p b) := by
  apply differentiable_pi.2
  intro i
  have ha : Differentiable ℝ (fun v : ChartSource s p => affine s p b v i) :=
    ((insertL s i p).differentiable.comp (differentiable_apply i)).const_add _
  intro v
  exact (((ha v).norm ℝ (affine_ne_zero s p b v i)).inv
    (norm_ne_zero_iff.2 (affine_ne_zero s p b v i))).smul (ha v)

theorem exists_chart {z : SphereAmbient n} (hz : z ∈ sphereStratum n s) :
    ∃ (p : Pivot s) (b : Fin k → Bool) (v : ChartSource s p), chart s p b v = z := by
  classical
  have hp : ∀ i, ∃ j : Fin (n i + 1), j ∉ s i ∧ z i j ≠ 0 := by
    intro i
    by_contra! h
    have h0 : z i = 0 := by
      ext j
      by_cases hj : j ∈ s i
      · exact hz.2 i j hj
      · exact h j hj
    have := hz.1 i
    simp [h0] at this
  choose p hpS hp0 using hp
  let q : Pivot s := fun i => ⟨p i, hpS i⟩
  let b : Fin k → Bool := fun i => decide (0 < z i (p i))
  let v : ChartSource s q := fun i j => |z i (p i)|⁻¹ * z i j
  have ha (i : Fin k) : affine s q b v i = |z i (p i)|⁻¹ • z i := by
    ext j
    by_cases hj : j = p i
    · subst j
      rw [affine_pivot]
      simp only [b, decide_eq_true_eq, PiLp.smul_apply, smul_eq_mul]
      split_ifs with hi
      · rw [abs_of_pos hi, inv_mul_cancel₀ (hp0 i)]
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hi) (hp0 i)), inv_neg]
        rw [neg_mul, inv_mul_cancel₀ (hp0 i)]
    · by_cases hjS : j ∈ s i
      · simp [affine, insertL_apply, hj, hjS, hz.2 i j hjS, q]
      · simp [affine, insertL_apply, hj, hjS, q, v]
  refine ⟨q, b, v, ?_⟩
  funext i
  simp only [chart, ha, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, hz.1 i, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ (abs_ne_zero.2 (hp0 i)), one_smul]

theorem finrank_chartSource (p : Pivot s) :
    finrank ℝ (ChartSource s p) = ∑ i, (n i - (s i).card) := by
  classical
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe, Finset.card_insert_of_notMem (p i).2]
  omega

/-- A time interval times a coordinate sphere stratum has the expected dimension bound under
differentiable maps. This supplies the small-stratum estimate for Lemma 2.3 of
arXiv:1902.00935. -/
theorem dimH_image_Icc_prod_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ × SphereAmbient n → Y} (hg : Differentiable ℝ g) :
    dimH (g '' (Icc (0 : ℝ) 1 ×ˢ sphereStratum n s)) ≤
      (1 + ∑ i, (n i - (s i).card) : ℕ) := by
  classical
  let F (p : Pivot s) (b : Fin k → Bool) : ℝ × ChartSource s p → Y :=
    fun v => g (v.1, chart s p b v.2)
  have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ sphereStratum n s) ⊆
      ⋃ p : Pivot s, ⋃ b : Fin k → Bool, range (F p b) := by
    rintro _ ⟨⟨t, z⟩, ⟨_, hz⟩, rfl⟩
    obtain ⟨p, b, v, rfl⟩ := exists_chart s hz
    exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨b, ⟨(t, v), rfl⟩⟩⟩
  refine (dimH_mono hsub).trans ?_
  simp only [dimH_iUnion, iSup_le_iff]
  intro p b
  have hd : Differentiable ℝ (F p b) :=
    hg.comp (differentiable_fst.prodMk
      ((differentiable_chart s p b).comp differentiable_snd))
  refine hd.dimH_range_le.trans_eq ?_
  rw [Module.finrank_prod, Module.finrank_self, finrank_chartSource]

theorem card_le_of_mem {z : SphereAmbient n} (hz : z ∈ sphereStratum n s) (i : Fin k) :
    (s i).card ≤ n i := by
  classical
  obtain ⟨p, _, _, _⟩ := exists_chart s hz
  have h := Finset.card_le_card (Finset.subset_univ (insert (p i).1 (s i)))
  rw [Finset.card_insert_of_notMem (p i).2, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- At least two coordinate equations make the time-stratum image have dense complement in
a target whose dimension is at least the dimension of the sphere product. This is the
avoidance estimate in Lemma 2.3 of arXiv:1902.00935. -/
theorem dense_compl_image_Icc_prod {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hcodim : 2 ≤ ∑ i, (s i).card)
    (hdim : (∑ i, n i) ≤ finrank ℝ Y)
    {g : ℝ × SphereAmbient n → Y} (hg : Differentiable ℝ g) :
    Dense (g '' (Icc (0 : ℝ) 1 ×ˢ sphereStratum n s))ᶜ := by
  classical
  rcases (sphereStratum n s).eq_empty_or_nonempty with hs | hs
  · simp [hs]
  obtain ⟨z, hz⟩ := hs
  have hle : ∀ i, (s i).card ≤ n i := card_le_of_mem s hz
  have hsum : (∑ i, (n i - (s i).card)) = (∑ i, n i) - ∑ i, (s i).card :=
    Finset.sum_tsub_distrib _ (fun i _ => hle i)
  have hsumle : (∑ i, (s i).card) ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => hle i
  apply dense_compl_of_dimH_lt_finrank
  refine (dimH_image_Icc_prod_le s hg).trans_lt ?_
  apply Nat.cast_lt.2
  omega

theorem isCompact : IsCompact (sphereStratum n s) := by
  have hc : IsCompact {z : SphereAmbient n | ∀ i, ‖z i‖ = 1} := by
    simpa only [mem_sphere_zero_iff_norm] using
      (isCompact_pi_infinite fun i => isCompact_sphere
        (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1)
  change IsCompact ({z : SphereAmbient n | ∀ i, ‖z i‖ = 1} ∩
    {z | ∀ i, ∀ j ∈ s i, z i j = 0})
  apply hc.inter_right
  simp only [ofPred_forall]
  apply isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((EuclideanSpace.proj j).continuous.comp (continuous_apply i))
    continuous_const

end SphereStratum

/-- Coordinate patterns imposing at least two equations. -/
abbrev BadSpherePattern :=
  {s : ∀ i, Finset (Fin (n i + 1)) // 2 ≤ ∑ i, (s i).card}

/-- The union of the coordinate strata with at least two zero coordinates. -/
def badSphereSet : Set (SphereAmbient n) :=
  ⋃ s : BadSpherePattern n, sphereStratum n s.1

theorem isCompact_badSphereSet : IsCompact (badSphereSet n) :=
  isCompact_iUnion fun s => SphereStratum.isCompact s.1

theorem norm_eq_one_of_mem_badSphereSet {z : SphereAmbient n} (hz : z ∈ badSphereSet n)
    (i : Fin k) : ‖z i‖ = 1 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  exact hs.1 i

/-- The finite union of the bad strata has small differentiable images, as used in the
avoidance argument for Lemma 2.3 of arXiv:1902.00935. -/
theorem dense_compl_image_badSphereSet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hdim : (∑ i, n i) ≤ finrank ℝ Y)
    {g : ℝ × SphereAmbient n → Y} (hg : Differentiable ℝ g) :
    Dense (g '' (Icc (0 : ℝ) 1 ×ˢ badSphereSet n))ᶜ := by
  classical
  rw [badSphereSet, prod_iUnion, image_iUnion, compl_iUnion]
  apply dense_iInter_of_isOpen
  · intro s
    exact ((isCompact_Icc.prod (SphereStratum.isCompact s.1)).image
      hg.continuous).isClosed.isOpen_compl
  · intro s
    exact SphereStratum.dense_compl_image_Icc_prod s.1 s.2 hdim hg

theorem mem_badSphereSet_of_two_blocks {z : SphereAmbient n} (hz : ∀ i, ‖z i‖ = 1)
    {i j : Fin k} (hij : i ≠ j) (a : Fin (n i + 1)) (b : Fin (n j + 1))
    (ha : z i a = 0) (hb : z j b = 0) : z ∈ badSphereSet n := by
  classical
  let s : ∀ l, Finset (Fin (n l + 1)) := fun l =>
    if h : l = i then {h ▸ a} else if h' : l = j then {h' ▸ b} else ∅
  have hcard : (∑ l, (s l).card) = 2 := by
    have hc (l : Fin k) : (s l).card =
        (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
      by_cases hi : l = i
      · subst l
        simp [s, hij]
      · by_cases hj : l = j
        · subst l
          simp [s, Ne.symm hij]
        · simp [s, hi, hj]
    simp [hc, Finset.sum_add_distrib]
  apply mem_iUnion.2
  refine ⟨⟨s, by omega⟩, hz, ?_⟩
  intro l c hc
  by_cases hi : l = i
  · subst l
    simp [s] at hc
    simpa [hc] using ha
  · by_cases hj : l = j
    · subst l
      simp [s, hi] at hc
      simpa [hc] using hb
    · simp [s, hi, hj] at hc

theorem mem_badSphereSet_of_two_in_block {z : SphereAmbient n} (hz : ∀ i, ‖z i‖ = 1)
    (i : Fin k) {a b : Fin (n i + 1)} (hab : a ≠ b)
    (ha : z i a = 0) (hb : z i b = 0) : z ∈ badSphereSet n := by
  classical
  let s : ∀ l, Finset (Fin (n l + 1)) := fun l =>
    if h : l = i then {h ▸ a, h ▸ b} else ∅
  have hcard : (∑ l, (s l).card) = 2 := by
    have hc (l : Fin k) : (s l).card = if l = i then 2 else 0 := by
      by_cases hi : l = i
      · subst l
        simp [s, hab]
      · simp [s, hi]
    simp [hc]
  apply mem_iUnion.2
  refine ⟨⟨s, by omega⟩, hz, ?_⟩
  intro l c hc
  by_cases hi : l = i
  · subst l
    simp [s] at hc
    rcases hc with rfl | rfl <;> assumption
  · simp [s, hi] at hc

end TopComb.Products
