module

public import TopComb.ClassifyingSpaces.OrbitDimension.SphereOrbits
public import TopComb.TransformationGroups.LashofSeparation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The skeleta of the classifying space of the circle

Milnor's countable join `ES¹ = S¹ * S¹ * ⋯` contains the joins of the first `d` copies of `S¹`,
that is the unit spheres `S(ℂᵈ)`. The orbit spaces `P(ℂᵈ)` form a filtration of `BS¹ = P(ℂ^∞)`.

* `TopComb.CircleStages.stage d`: the points of `ES¹` with coordinates zero from index `d` on;
* `TopComb.CircleStages.stageMap d`: the equivariant map `S(ℂᵈ) → ES¹`,
  `z ↦ (|z_n|², z_n / |z_n|)`. It is a homeomorphism onto `stage d`
  (`isClosedEmbedding_stageMap`, `range_stageMap`);
* `TopComb.CircleStages.skeleton j`, `j ∈ ℤ`: the subset `P(ℂᵈ)`, `d = ⌊j / 2⌋ + 1`, of `BS¹`, the
  `j`-skeleton for the cell structure of `P(ℂ^∞)` with one cell in every even dimension. It is empty
  for `j < 0`, and it is a point for `j = 0, 1`.
* `TopComb.CircleStages.isClosedEmbedding_onOrbits`: an equivariant closed embedding induces a
  closed embedding of the orbit spaces, if the group is compact and the action on the target is
  free.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.CircleStages

/-! ### Orbit spaces of closed embeddings -/

section Orbits

variable {G E P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace E] [TopologicalSpace P] [MulAction G E] [MulAction G P] [ContinuousSMul G P]

/-- **Equivariant closed embeddings and orbit spaces.** Let the compact group `G` act on `E` and
`P`, and let `f : E → P` be an equivariant closed embedding. Then the induced map `E/G → P/G` is a
closed embedding. -/
theorem isClosedEmbedding_onOrbits (f : C(E, P)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (h : IsClosedEmbedding f) : IsClosedEmbedding (MilnorJoin.onOrbits f hf) := by
  refine .of_continuous_injective_isClosedMap (MilnorJoin.onOrbits f hf).continuous ?_ ?_
  · intro x y hxy
    induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    exact Quotient.sound ⟨g, h.injective ((hf g y).trans hg)⟩
  · intro C hC
    have h₁ : MilnorJoin.onOrbits f hf '' C =
        Quotient.mk (orbitRel G P) '' (f '' (Quotient.mk (orbitRel G E) ⁻¹' C)) := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with | _ x
        exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [h₁]
    exact MulAction.isClosedMap_quotient (α := G) _
      (h.isClosedMap _ (hC.preimage continuous_quotient_mk'))

end Orbits

/-! ### The spheres in the join -/

instance : T2Space (MilnorJoin Circle) := Lashof.t2_join Circle

/-- The points of `ES¹` whose coordinates from index `d` on are zero. -/
def stage (d : ℕ) : Set (MilnorJoin Circle) := {x | ∀ n, d ≤ n → x.weight n = 0}

/-- The unit sphere of `ℂᵈ`. -/
abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

/-- The `n`-th coordinate of `ℂᵈ`; it is zero for `n ≥ d`. -/
def coord (d n : ℕ) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  if h : n < d then EuclideanSpace.proj ⟨n, h⟩ else 0

theorem coord_of_lt {d n : ℕ} (h : n < d) (z : EuclideanSpace ℂ (Fin d)) :
    coord d n z = z ⟨n, h⟩ := by
  rw [coord, dite_eq_left h]
  rfl

theorem coord_of_le {d n : ℕ} (h : d ≤ n) : coord d n = 0 := dite_eq_right h.not_gt

theorem hasSum_coord {d : ℕ} (z : Sphere d) : HasSum (fun n ↦ ‖coord d n z.1‖ ^ 2) 1 := by
  have h₁ : ∑ n ∈ Finset.range d, ‖coord d n z.1‖ ^ 2 = 1 := by
    rw [Finset.sum_range]
    have h := EuclideanSpace.norm_sq_eq z.1
    rw [mem_sphere_zero_iff_norm.1 z.2, one_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coord_of_lt i.2]
  have h₂ : HasSum (fun n ↦ ‖coord d n z.1‖ ^ 2) (∑ n ∈ Finset.range d, ‖coord d n z.1‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [coord_of_le (not_lt.1 fun h ↦ hn (Finset.mem_range.2 h))]
      simp
  rwa [h₁] at h₂

theorem coord_ne_zero_of_pos {d n : ℕ} {z : EuclideanSpace ℂ (Fin d)}
    (h : 0 < ‖coord d n z‖ ^ 2) : coord d n z ≠ 0 := fun h₀ ↦ by
  rw [h₀, norm_zero, zero_pow two_ne_zero] at h
  exact h.false

/-- **The map** `S(ℂᵈ) → ES¹`, `z ↦ (|z_n|², z_n / |z_n|)`. -/
def stageMap (d : ℕ) : C(Sphere d, MilnorJoin Circle) where
  toFun z :=
    { weight := fun n ↦ ‖coord d n z.1‖ ^ 2
      nonneg := fun _ ↦ sq_nonneg _
      finite := (Finset.range d).finite_toSet.subset fun n hn ↦ by
        by_contra h
        refine hn ?_
        change ‖coord d n z.1‖ ^ 2 = 0
        rw [coord_of_le (not_lt.1 fun h' ↦ h (Finset.mem_coe.2 (Finset.mem_range.2 h')))]
        simp
      sum := hasSum_coord z
      label := fun n h ↦ OrbitDimension.formMap (coord d n) ⟨z, coord_ne_zero_of_pos h⟩ }
  continuous_toFun := by
    refine MilnorJoin.continuous (fun n ↦ ?_) fun n ↦ ?_
    · exact ((coord d n).continuous.comp continuous_subtype_val).norm.pow 2
    · exact (OrbitDimension.formMap (coord d n)).continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)

@[simp]
theorem weight_stageMap (d n : ℕ) (z : Sphere d) :
    (stageMap d z).weight n = ‖coord d n z.1‖ ^ 2 := rfl

theorem label_stageMap (d n : ℕ) (z : Sphere d) (h : 0 < (stageMap d z).weight n) :
    ((stageMap d z).label n h : ℂ) = coord d n z.1 / ‖coord d n z.1‖ := rfl

/-- The map `S(ℂᵈ) → ES¹` is equivariant. -/
theorem stageMap_smul (d : ℕ) (g : Circle) (z : Sphere d) :
    stageMap d (g • z) = g • stageMap d z := by
  refine MilnorJoin.ext (fun n ↦ ?_) fun n hx hy ↦ ?_
  · have h : coord d n (g • z).1 = (g : ℂ) * coord d n z.1 := (coord d n).map_smul (g : ℂ) z.1
    change ‖coord d n (g • z).1‖ ^ 2 = ‖coord d n z.1‖ ^ 2
    rw [h, norm_mul, Circle.norm_coe, one_mul]
  · have h := OrbitDimension.formMap_smul (coord d n) g ⟨z, coord_ne_zero_of_pos hy⟩
    rw [pow_one] at h
    exact h

theorem injective_stageMap (d : ℕ) : Function.Injective (stageMap d) := by
  intro z w h
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  have hw : ‖coord d i z.1‖ ^ 2 = ‖coord d i w.1‖ ^ 2 := congrArg (fun x ↦ x.weight i) h
  have hn : ‖coord d i z.1‖ = ‖coord d i w.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hw
  rw [← coord_of_lt i.2, ← coord_of_lt i.2]
  by_cases h₀ : coord d i z.1 = 0
  · rw [h₀, norm_zero] at hn
    rw [h₀, norm_eq_zero.1 hn.symm]
  · have hz : 0 < (stageMap d z).weight i := pow_pos (norm_pos_iff.2 h₀) 2
    have hl (x : MilnorJoin Circle) (hx : stageMap d z = x) (hx' : 0 < x.weight i) :
        (stageMap d z).label i hz = x.label i hx' := by
      subst hx
      rfl
    have hl' := congrArg (fun c : Circle ↦ (c : ℂ)) (hl _ h (h ▸ hz))
    simp only [label_stageMap] at hl'
    rw [← hn] at hl'
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₀))).1 hl'

/-- **The spheres in the join**: the map `S(ℂᵈ) → ES¹` is a closed embedding. -/
theorem isClosedEmbedding_stageMap (d : ℕ) : IsClosedEmbedding (stageMap d) :=
  (stageMap d).continuous.isClosedEmbedding (injective_stageMap d)

/-- The image of `S(ℂᵈ)` in `ES¹` consists of the points with coordinates zero from index `d` on. -/
theorem range_stageMap (d : ℕ) : range (stageMap d) = stage d := by
  classical
  ext x
  constructor
  · rintro ⟨z, rfl⟩ n hn
    rw [weight_stageMap, coord_of_le hn]
    simp
  · intro hx
    let v (i : Fin d) : ℂ := if h : 0 < x.weight i then √(x.weight i) * (x.label i h : ℂ) else 0
    have hv (i : Fin d) : ‖v i‖ ^ 2 = x.weight i := by
      by_cases h : 0 < x.weight i
      · rw [show v i = _ from dite_eq_left h, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le]
      · rw [show v i = _ from dite_eq_right h, norm_zero, zero_pow two_ne_zero]
        exact (le_antisymm (not_lt.1 h) (x.nonneg i)).symm
    have hsum : ∑ i : Fin d, x.weight i = 1 := by
      rw [← Finset.sum_range (fun i ↦ x.weight i)]
      refine (hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_).unique x.sum
      exact hx n (not_lt.1 fun h ↦ hn (Finset.mem_range.2 h))
    have hz : WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
      have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)
      rw [show ∑ i, ‖(WithLp.toLp 2 v) i‖ ^ 2 = 1 from
        (Finset.sum_congr rfl fun i _ ↦ hv i).trans hsum] at h
      exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
        two_ne_zero).1 h)
    have hc (n : ℕ) (h : n < d) : coord d n (WithLp.toLp 2 v) = v ⟨n, h⟩ := coord_of_lt h _
    refine ⟨⟨_, hz⟩, MilnorJoin.ext (fun n ↦ ?_) fun n h h' ↦ ?_⟩
    · rw [weight_stageMap]
      by_cases hn : n < d
      · rw [hc n hn, hv]
      · rw [coord_of_le (not_lt.1 hn), hx n (not_lt.1 hn)]
        simp
    · have hn : n < d := not_le.1 fun hn ↦ h'.ne' (hx n hn)
      refine Circle.ext ((label_stageMap d n _ h).trans ?_)
      dsimp only
      have hnorm : ‖v ⟨n, hn⟩‖ = √(x.weight n) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg _ (hv ⟨n, hn⟩))
      rw [hc n hn, hnorm, show v ⟨n, hn⟩ = _ from dite_eq_left h',
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 h'))]

/-- The circle acts simply transitively on the points of `ES¹` with only one coordinate. -/
theorem exists_smul_eq_of_mem_stage_one {x y : MilnorJoin Circle} (hx : x ∈ stage 1)
    (hy : y ∈ stage 1) : ∃ g : Circle, g • y = x := by
  have h (x : MilnorJoin Circle) (hx : x ∈ stage 1) : x.weight 0 = 1 :=
    (hasSum_single 0 fun n hn ↦ hx n (Nat.one_le_iff_ne_zero.2 hn)).unique x.sum
  have hx' : 0 < x.weight 0 := h x hx ▸ one_pos
  have hy' : 0 < y.weight 0 := h y hy ▸ one_pos
  refine ⟨x.label 0 hx' * (y.label 0 hy')⁻¹, MilnorJoin.ext (fun n ↦ ?_) fun n h₁ h₂ ↦ ?_⟩
  · rw [MilnorJoin.weight_smul]
    cases n with
    | zero => rw [h x hx, h y hy]
    | succ n => rw [hx _ (by omega), hy _ (by omega)]
  · cases n with
    | zero => exact inv_mul_cancel_right _ _
    | succ n => exact absurd (hx _ (by omega)) h₂.ne'

/-- The action of the circle on `ES¹` is free. -/
theorem eq_one_of_smul_eq {g : Circle} {x : MilnorJoin Circle} (h : g • x = x) : g = 1 := by
  obtain ⟨n, hn⟩ := x.exists_pos
  have hl (y : MilnorJoin Circle) (hy : y = x) (hy' : 0 < y.weight n) :
      y.label n hy' = x.label n hn := by
    subst hy
    rfl
  exact mul_eq_right.1 (hl _ h hn)

/-! ### The skeleta of the base -/

/-- **The skeleta of** `BS¹ = P(ℂ^∞)`: for `j ∈ ℤ` the subset `P(ℂᵈ)` of the orbits of the points
whose coordinates with index `n > j / 2` are zero, `d = ⌊j / 2⌋ + 1`. It is empty for `j < 0`. -/
def skeleton (j : ℤ) : Set (MilnorJoin.Base Circle) :=
  {b | ∃ x : MilnorJoin Circle, Quotient.mk _ x = b ∧ ∀ n : ℕ, j < 2 * n → x.weight n = 0}

theorem mk_mem_skeleton {j : ℤ} (x : MilnorJoin Circle) :
    (Quotient.mk _ x : MilnorJoin.Base Circle) ∈ skeleton j ↔
      ∀ n : ℕ, j < 2 * n → x.weight n = 0 := by
  refine ⟨fun ⟨y, hy, h⟩ n hn ↦ ?_, fun h ↦ ⟨x, rfl, h⟩⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hy
  exact h n hn

theorem monotone_skeleton : Monotone skeleton :=
  fun _ _ h _ ⟨x, hx, hw⟩ ↦ ⟨x, hx, fun n hn ↦ hw n (h.trans_lt hn)⟩

theorem skeleton_eq_empty {j : ℤ} (hj : j < 0) : skeleton j = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, -, h⟩
  obtain ⟨n, hn⟩ := x.exists_pos
  exact hn.ne' (h n (by omega))

/-- The skeleton of dimension `j` is the image of `S(ℂᵈ)`, if `d = ⌊j / 2⌋ + 1`. -/
theorem mk_mem_skeleton_iff_stage {j : ℤ} {d : ℕ} (h : (d : ℤ) = j / 2 + 1)
    (x : MilnorJoin Circle) :
    (Quotient.mk _ x : MilnorJoin.Base Circle) ∈ skeleton j ↔ x ∈ stage d := by
  rw [mk_mem_skeleton]
  exact forall_congr' fun n ↦ imp_congr (by omega) Iff.rfl

theorem skeleton_one : skeleton 1 = skeleton 0 := by
  ext b
  induction b using Quotient.inductionOn with | _ x
  rw [mk_mem_skeleton_iff_stage (d := 1) rfl, mk_mem_skeleton_iff_stage (d := 1) rfl]

/-- The inclusion of `P(ℂᵈ) = S(ℂᵈ)/S¹` in `BS¹`. -/
def projectiveMap (d : ℕ) : C(orbitRel.Quotient Circle (Sphere d), MilnorJoin.Base Circle) :=
  MilnorJoin.onOrbits (stageMap d) (stageMap_smul d)

/-- **The skeleta are projective spaces**: the map `P(ℂᵈ) → BS¹` is a closed embedding with image
the skeleton of dimension `j`, if `d = ⌊j / 2⌋ + 1`. -/
theorem isClosedEmbedding_projectiveMap {j : ℤ} {d : ℕ} (h : (d : ℤ) = j / 2 + 1) :
    IsClosedEmbedding (projectiveMap d) ∧ range (projectiveMap d) = skeleton j := by
  refine ⟨isClosedEmbedding_onOrbits _ _ (isClosedEmbedding_stageMap d), ?_⟩
  ext b
  induction b using Quotient.inductionOn with | _ x
  rw [mk_mem_skeleton_iff_stage h]
  constructor
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with | _ z
    exact (mk_mem_skeleton_iff_stage h x).1 (hz ▸ (mk_mem_skeleton_iff_stage h _).2
      (range_stageMap d ▸ mem_range_self z))
  · intro hx
    obtain ⟨z, rfl⟩ := (range_stageMap d).symm ▸ hx
    exact ⟨Quotient.mk _ z, rfl⟩

end TopComb.CircleStages
