module

public import TopComb.ClassifyingSpaces.Circle.UniversalCircle
public import TopComb.ConfigurationCohomology.Decomposition

/-!
# Cluster maps between configuration spaces

Let `ι` be a finite set, `V` a real normed space and `π` a partition of `ι`. The families `ι → V`
that are injective on the blocks of `π` form the space `F_π(V)`, which contains the configuration
space `F(V, ι)`. For points `v_c` of `V`, one for every block `c` of `π`, with pairwise distances at
least `2`, the *cluster map* `F_π(V) → F(V, ι)` (`TopComb.ConfigurationCohomology.clusterMap`)
shrinks a family to the unit ball and moves the points of the block `c` to the ball around `v_c`.

* `degPull_clusterMap_blockInclusion`: the composition `F_π(V) → F(V, ι) → F_π(V)` with the
  inclusion is homotopic to the identity, and induces the identity in cohomology;
* `degPull_clusterMap_blockInclusion_eq_zero`: for a partition `π'` with `j` blocks that is not
  finer than `π`, the composition `F_π(V) → F(V, ι) → F_π'(V)` induces zero in the degree
  `(d - 1) (n - j)`, where `d = dim V` and `n = |ι|`;
* `eq_zero_of_degPull_clusterMap_eq_zero`: hence, if `x = ∑ x_π'` is the decomposition of a class of
  degree `(d - 1) (n - j)` of `F(V, ι)` by the partitions `π'` with `j` blocks, the cluster map of
  `π` determines the component `x_π`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 3; F. R. Cohen, *The homology of `C_{n+1}`-spaces, `n ≥ 0`*,
in: The Homology of Iterated Loop Spaces, Lecture Notes in Math. 533 (1976), 207–351.
-/

@[expose] public section

noncomputable section

open Set Function CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

/-! ### The cluster map -/

section Cluster

variable [Fintype ι] {π : Setoid ι}

/-- The factor `(1 + ∑ ‖x i‖)⁻¹`. -/
def clusterScale (x : ι → V) : ℝ := (1 + ∑ i, ‖x i‖)⁻¹

omit [NormedSpace ℝ V] in
theorem clusterScale_pos (x : ι → V) : 0 < clusterScale x :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

omit [NormedSpace ℝ V] in
theorem continuous_clusterScale : Continuous (clusterScale : (ι → V) → ℝ) :=
  Continuous.inv₀ (by fun_prop) fun x ↦ (inv_pos.1 (clusterScale_pos x)).ne'

theorem norm_clusterScale_smul_lt (x : ι → V) (i : ι) : ‖clusterScale x • x i‖ < 1 := by
  have h₀ : 0 < 1 + ∑ i, ‖x i‖ := inv_pos.1 (clusterScale_pos x)
  have h : ‖x i‖ ≤ ∑ i, ‖x i‖ :=
    Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  rw [norm_smul, Real.norm_of_nonneg (clusterScale_pos x).le, clusterScale, inv_mul_lt_one₀ h₀]
  linarith

omit [NormedSpace ℝ V] in
/-- The factor does not change under a permutation of the points. -/
theorem clusterScale_comp (x : ι → V) (σ : Equiv.Perm ι) :
    clusterScale (fun i ↦ x (σ i)) = clusterScale x :=
  congrArg (fun r : ℝ ↦ (1 + r)⁻¹) (Equiv.sum_comp σ fun i ↦ ‖x i‖)

/-- The differences of the values of the cluster map for points of different blocks. -/
theorem cluster_sub_mem_ball (v : Quotient π → V) (x : ι → V) (i j : ι) :
    (clusterScale x • x i + v (Quotient.mk π i)) - (clusterScale x • x j + v (Quotient.mk π j)) ∈
      Metric.ball (v (Quotient.mk π i) - v (Quotient.mk π j)) 2 := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_add_comm, add_sub_cancel_right]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [norm_clusterScale_smul_lt x i, norm_clusterScale_smul_lt x j]

/-- **The cluster map** `F_π(V) → F(V, ι)`, `x ↦ ((1 + ∑ ‖x j‖)⁻¹ x i + v_[i])`, for points `v_c`
of `V` with pairwise distances at least `2`. -/
def clusterMap (v : Quotient π → V) (hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖) :
    C(blockConfiguration V π, InjTuple V ι) where
  toFun x := ⟨fun i ↦ clusterScale x.1 • x.1 i + v (Quotient.mk π i), fun i j h ↦ by
    by_cases hij : Quotient.mk π i = Quotient.mk π j
    · dsimp only at h
      rw [hij] at h
      exact x.2 i j (Quotient.exact hij)
        (smul_right_injective V (clusterScale_pos x.1).ne' (add_right_cancel h))
    · have h₁ := cluster_sub_mem_ball v x.1 i j
      rw [sub_eq_zero.2 h, mem_ball_zero_iff_neg] at h₁
      exact absurd (hv _ _ hij) (not_le.2 h₁)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact ((continuous_clusterScale.comp continuous_subtype_val).smul
      ((continuous_apply i).comp continuous_subtype_val)).add continuous_const
where
  mem_ball_zero_iff_neg {w : V} {r : ℝ} : (0 : V) ∈ Metric.ball w r ↔ ‖w‖ < r := by
    rw [Metric.mem_ball, dist_comm, dist_zero_right]

variable {v : Quotient π → V} {hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖}

theorem clusterMap_apply (x : blockConfiguration V π) (i : ι) :
    (clusterMap v hv x).1 i = clusterScale x.1 • x.1 i + v (Quotient.mk π i) := rfl

/-- There are points with pairwise distances at least `2` for the blocks of every partition. -/
theorem exists_cluster_points [Nontrivial V] (π : Setoid ι) :
    ∃ v : Quotient π → V, ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖ := by
  classical
  obtain ⟨u, hu⟩ := exists_norm_eq V (zero_le_two (α := ℝ))
  let n := Finite.equivFin (Quotient π)
  refine ⟨fun c ↦ ((n c : ℕ) : ℝ) • u, fun c c' h ↦ ?_⟩
  rw [← sub_smul, norm_smul, hu]
  have h₁ : ((n c : ℕ) : ℤ) - (n c' : ℕ) ≠ 0 := fun h' ↦
    h (n.injective (Fin.ext (by exact_mod_cast sub_eq_zero.1 h')))
  have h₂ : (1 : ℝ) ≤ |((n c : ℕ) : ℝ) - ((n c' : ℕ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h₁
  rw [Real.norm_eq_abs]
  linarith

/-- The composition of the cluster map with the inclusion is homotopic to the identity. -/
theorem homotopic_blockInclusion_clusterMap :
    ((blockInclusion π).comp (clusterMap v hv)).Homotopic
      (ContinuousMap.id (blockConfiguration V π)) := by
  refine ⟨{ toFun p := ⟨fun i ↦ (1 - (p.1 : ℝ)) • (clusterScale p.2.1 • p.2.1 i +
              v (Quotient.mk π i)) + (p.1 : ℝ) • p.2.1 i, fun i j hij h ↦ ?_⟩
            continuous_toFun := ?_
            map_zero_left x := ?_
            map_one_left x := ?_ }⟩
  · have hij' : Quotient.mk π i = Quotient.mk π j := Quotient.sound hij
    refine p.2.2 i j hij ?_
    dsimp only at h
    rw [hij', smul_add, smul_add, add_right_comm, add_right_comm _ _ ((p.1 : ℝ) • p.2.1 j)] at h
    have h₁ := add_right_cancel h
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul] at h₁
    refine smul_right_injective V (ne_of_gt ?_) h₁
    have h₂ := clusterScale_pos p.2.1
    have h₃ := p.1.2.1
    have h₄ := p.1.2.2
    rcases h₃.eq_or_lt with h₅ | h₅
    · rw [← h₅]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h₂.le) h₅
  · refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have h₁ : Continuous fun p : unitInterval × blockConfiguration V π ↦ p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h₂ : Continuous fun p : unitInterval × blockConfiguration V π ↦ clusterScale p.2.1 :=
      continuous_clusterScale.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  · refine Subtype.ext (funext fun i ↦ ?_)
    change (1 - (0 : ℝ)) • (clusterScale x.1 • x.1 i + v (Quotient.mk π i)) + (0 : ℝ) • x.1 i = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · refine Subtype.ext (funext fun i ↦ ?_)
    change (1 - (1 : ℝ)) • (clusterScale x.1 • x.1 i + v (Quotient.mk π i)) + (1 : ℝ) • x.1 i = _
    rw [sub_self, zero_smul, one_smul, zero_add]
    rfl

variable (R : Type) [CommRing R]

/-- The cluster map is a left inverse in cohomology of the inclusion `F(V, ι) → F_π(V)`. -/
theorem degPull_clusterMap_blockInclusion (i : ℕ)
    (x : CohomologyGroup R (TopCat.of (blockConfiguration V π)) i) :
    degPull R (clusterMap v hv) i (degPull R (blockInclusion π) i x) = x := by
  rw [← degPull_comp, degPull_homotopic R homotopic_blockInclusion_clusterMap, degPull_id]

end Cluster

/-! ### Differences that stay in a ball -/

section Forest

variable (R : Type) [CommRing R] {e : ℕ} (φ : EuclideanSpace ℝ (Fin (e + 1 + 1)) ≃L[ℝ] V)

/-- The class of a map to a ball that does not contain zero is zero. -/
theorem directionClass_eq_zero_of_mem_ball {X : Type} [TopologicalSpace X] (f : C(X, V)) {w : V}
    {r : ℝ} (hr : r ≤ ‖w‖) (hf : ∀ x, f x ∈ Metric.ball w r) : directionClass R φ f = 0 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · obtain ⟨c, hc⟩ := exists_directionClass_eq R φ f
    let c' : C(X, PUnit) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    let g : C(PUnit, V) := ⟨fun _ ↦ φ (EuclideanSpace.single 0 1), continuous_const⟩
    have hg : ∀ x, g x ≠ 0 := fun _ h ↦ by
      have h₁ := congrArg (fun z : EuclideanSpace ℝ (Fin (e + 1 + 1)) ↦ z 0)
        (φ.map_eq_zero_iff.1 h)
      simp at h₁
    have h₁ : f = g.comp c' := ContinuousMap.ext fun x ↦ (hX.false x).elim
    obtain ⟨b, hb⟩ := exists_directionClass_eq R φ g
    have := subsingleton_cohomologyGroup_of_contractible R (TopCat.of PUnit) e.succ_ne_zero
    rw [h₁, ← ringPull_directionClass R φ c' g hg, hb, Subsingleton.elim b 0, map_zero, map_zero]
  · let f' : C(X, Metric.ball w r) := ⟨fun x ↦ ⟨f x, hf x⟩, by fun_prop⟩
    let j : C(Metric.ball w r, V) := ⟨Subtype.val, continuous_subtype_val⟩
    have hj : ∀ x, j x ≠ 0 := fun x h ↦ by
      have h₁ : (0 : V) ∈ Metric.ball w r := by
        rw [← show j x = 0 from h]
        exact x.2
      rw [Metric.mem_ball, dist_comm, dist_zero_right] at h₁
      exact absurd hr (not_le.2 h₁)
    have : ContractibleSpace (Metric.ball w r) :=
      (convex_ball w r).contractibleSpace ⟨_, hf x₀⟩
    obtain ⟨b, hb⟩ := exists_directionClass_eq R φ j
    have := subsingleton_cohomologyGroup_of_contractible R (TopCat.of (Metric.ball w r))
      e.succ_ne_zero
    rw [show f = j.comp f' from rfl, ← ringPull_directionClass R φ f' j hj, hb,
      Subsingleton.elim b 0, map_zero, map_zero]

/-- The class of a forest is mapped to zero if the difference of the ends of an edge stays in a ball
that does not contain zero. -/
theorem ringPull_forestClass_eq_zero {X : Type} [TopologicalSpace X] {n : ℕ} {π : Setoid (Fin n)}
    (h : C(X, blockConfiguration V π)) {g : Fin n → Fin n} {i : Fin n} (hi : g i ≠ i)
    (hπ : π i (g i)) {w : V} {r : ℝ} (hr : r ≤ ‖w‖)
    (hf : ∀ x, (h x).1 i - (h x).1 (g i) ∈ Metric.ball w r) :
    ringPull R h (forestClass R φ π g) = 0 := by
  rw [forestClass, map_list_prod, List.map_ofFn]
  refine List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ?_⟩)
  rw [Function.comp_apply, ite_eq_right hi, pairClass,
    ringPull_directionClass R φ _ _ (pointDiff_ne_zero hπ (Ne.symm hi))]
  exact directionClass_eq_zero_of_mem_ball R φ _ hr hf

/-- The class of a forest with an edge between two blocks of `π` is mapped to zero by the cluster
map of `π`. -/
theorem ringPull_clusterMap_blockForestClass_eq_zero [Fintype ι] {π π' : Setoid ι}
    {v : Quotient π → V} {hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖} {n : ℕ} (f : Fin n ≃ ι)
    {g : Fin n → Fin n} (hg : ∀ i, (π'.comap f) i (g i)) {i : Fin n} (hi : ¬ π (f i) (f (g i))) :
    ringPull R (clusterMap v hv) (ringPull R (blockInclusion π') (blockForestClass R φ f π' g)) =
      0 := by
  rw [blockForestClass, ← ringPull_comp, ← ringPull_comp]
  exact ringPull_forestClass_eq_zero R φ _ (fun h' ↦ hi (by rw [h'])) (hg i)
    (hv (Quotient.mk π (f i)) (Quotient.mk π (f (g i))) fun h' ↦ hi (Quotient.exact h'))
    fun x ↦ cluster_sub_mem_ball v x.1 _ _

end Forest

/-! ### The effect on the summands of the partitions -/

section Summands

variable (R : Type) [CommRing R] [Fintype ι] {π : Setoid ι} {d : ℕ} (hd : 2 ≤ d)
  (hV : Module.finrank ℝ V = d) {v : Quotient π → V} {hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖}
include hd hV

/-- **The cluster map and the other partitions.** Let `π'` be a partition with `j` blocks that is
not finer than `π`. The composition `F_π(V) → F(V, ι) → F_π'(V)` of the cluster map and the
inclusion induces zero in the cohomology of degree `(d - 1) (n - j)`. -/
theorem degPull_clusterMap_blockInclusion_eq_zero {j : ℕ} (hj : j ≤ Nat.card ι) {π' : Setoid ι}
    (hπ' : Nat.card (Quotient π') = j) (h : ¬ π' ≤ π)
    (x : CohomologyGroup R (TopCat.of (blockConfiguration V π')) ((d - 1) * (Nat.card ι - j))) :
    degPull R (clusterMap v hv) _ (degPull R (blockInclusion π') _ x) = 0 := by
  obtain ⟨e, rfl, ⟨φ⟩⟩ := exists_continuousLinearEquiv hd hV
  let f := (Finite.equivFin ι).symm
  obtain ⟨b, hb⟩ := exists_basis_blockConfiguration R φ f π' ((e + 1) * (Nat.card ι - j))
  suffices key : degPull R (clusterMap v hv) ((e + 1) * (Nat.card ι - j)) ∘ₗ
      degPull R (blockInclusion π') ((e + 1) * (Nat.card ι - j)) = 0 from LinearMap.congr_fun key x
  refine b.ext fun g ↦ ?_
  refine DirectSum.of_injective (β := CohomologyGroup R _) _ ?_
  -- the blocks of `π'` are the components of the forest
  have h₁ : forestPartition g.1.1 = π'.comap f := by
    refine setoid_eq_of_le_of_card_eq ((forestPartition_le_iff g.1.2.1).2 g.1.2.2) ?_
    have h₁ := card_quotient_forestPartition_add_edgeCount g.1.2.1
    have h₂ := Nat.eq_of_mul_eq_mul_left e.succ_pos g.2
    rw [card_quotient_comap, hπ']
    omega
  -- some edge joins different blocks of `π`
  obtain ⟨i, hi⟩ : ∃ i, ¬ π (f i) (f (g.1.1 i)) := by
    by_contra! hcon
    refine h fun a b hab ↦ ?_
    have h₂ : π'.comap f ≤ π.comap f := h₁ ▸ (forestPartition_le_iff g.1.2.1).2 hcon
    have h₃ : (π'.comap f) (f.symm a) (f.symm b) := by
      change π' (f (f.symm a)) (f (f.symm b))
      rwa [f.apply_symm_apply, f.apply_symm_apply]
    have h₄ : π (f (f.symm a)) (f (f.symm b)) := h₂ h₃
    rwa [f.apply_symm_apply, f.apply_symm_apply] at h₄
  have h₂ := ringPull_clusterMap_blockForestClass_eq_zero (v := v) (hv := hv) R φ f g.1.2.2 hi
  rw [← hb g, ringPull_cohomologyOf, ringPull_cohomologyOf] at h₂
  exact h₂.trans (map_zero _).symm

/-- **Detection of a component.** Let `x` be a class of the configuration space in the degree
`(d - 1) (n - j)`, written as the sum of classes `x_π'` of the summands of the partitions `π'` with
`j` blocks, and let `π` be one of these partitions. If the cluster map of `π` maps `x` to zero, then
`x_π = 0`. -/
theorem eq_zero_of_degPull_clusterMap_eq_zero {j : ℕ} (hj : j ≤ Nat.card ι) (B : Blocks ι j)
    (hB : B.1 = π) [Fintype (Blocks ι j)]
    (x : ∀ C : Blocks ι j, partitionSummand R V C.1 ((d - 1) * (Nat.card ι - j)))
    (hx : degPull R (clusterMap v hv) _ (∑ C, (x C).1) = 0) : x B = 0 := by
  classical
  have h (C : Blocks ι j) (hC : C ≠ B) : degPull R (clusterMap v hv) _ (x C).1 = 0 := by
    obtain ⟨y, hy⟩ := (x C).2
    rw [← hy]
    refine degPull_clusterMap_blockInclusion_eq_zero R hd hV hj C.2 (fun hle ↦ hC ?_) y
    exact Subtype.ext ((setoid_eq_of_le_of_card_eq hle
      (C.2.trans (hB ▸ B.2.symm))).trans hB.symm)
  rw [map_sum, Finset.sum_eq_single B (fun C _ hC ↦ h C hC) (by simp)] at hx
  subst hB
  obtain ⟨y, hy⟩ := (x B).2
  rw [← hy, degPull_clusterMap_blockInclusion] at hx
  exact Subtype.ext (hy.symm.trans (by rw [hx, map_zero]; rfl))

end Summands

end TopComb.ConfigurationCohomology
