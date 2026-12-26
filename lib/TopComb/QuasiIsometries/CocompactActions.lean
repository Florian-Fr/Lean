module

public import TopComb.QuasiIsometries.SvarcMilnor
public import TopComb.QuasiIsometries.SeparatedNets
public import TopComb.LengthSpaces.HopfRinow
public import TauCeti.Topology.MetricSpace.OrbitQuotient
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Cocompact actions on length spaces

Let a group `G` act by isometries on a metric space `X`. The orbit of a point is a net if and only
if the orbit space is bounded. If `X` is a length space with compact orbit space, stabilizers are
finite, and every point `x` has a positive distance from the points of its orbit different from `x`,
then `X` is proper, only finitely many elements move a given point by at most `r`, and the lemma of
Švarc and Milnor applies: `G` is finitely generated and quasi-isometric to `X`.

The conditions on stabilizers and orbits hold for properly discontinuous actions
(`ProperlyDiscontinuousSMul`). For a free action the second condition is that the action is totally
discontinuous in the sense of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Definition 3.4.14, and the first one is void. The main results are Theorem 8.3.19, Corollary 8.3.20
and Remark 8.3.21 there.

## Main results

* `isNet_orbit_iff_boundedSpace`, `abs_dist_smul_sub_dist_smul_le`
* `properSpace_of_compactSpace_quotient`
* `finite_displacementSet_of_compactSpace_quotient`
* `exists_isQuasiIsometry_smul_of_compactSpace_quotient`,
  `exists_wordDist_le_and_dist_smul_le_of_compactSpace_quotient`
* `isQuasiIsometric_of_properlyDiscontinuousSMul`
-/

@[expose] public section

open Set Metric Group MulAction Filter TauCeti
open scoped Pointwise Topology

namespace TopComb.QuasiIsometries

section Orbits

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- The orbit of `x` is a net if and only if the orbit space is bounded. -/
theorem isNet_orbit_iff_boundedSpace (x : X) :
    IsNet (orbit G x) ↔ BoundedSpace (orbitRel.Quotient G X) := by
  rw [orbit, isNet_range_iff, boundedSpace_iff]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D + D, fun p q ↦ ?_⟩
    have key (p : orbitRel.Quotient G X) : dist p ⟦x⟧ ≤ D := by
      induction p using Quotient.inductionOn with | h y => ?_
      obtain ⟨g, hg⟩ := hD y
      rw [dist_comm, ← Quotient.sound (a := g • x) (mem_orbit x g)]
      exact (orbitRel.Quotient.dist_mk_mk_le _ _).trans hg
    exact (dist_triangle_right p q ⟦x⟧).trans (add_le_add (key p) (key q))
  · rintro ⟨C, hC⟩
    refine ⟨C + 1, fun y ↦ ?_⟩
    have h := hC ⟦y⟧ ⟦x⟧
    rw [orbitRel.Quotient.dist_mk_mk] at h
    obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (h.trans_lt (lt_add_one C))
    exact ⟨g, by rw [dist_comm]; exact hg.le⟩

/-- The distances on `G` given by the orbits of two points differ by a bounded function. -/
theorem abs_dist_smul_sub_dist_smul_le (x y : X) (g h : G) :
    |dist (g • x) (h • x) - dist (g • y) (h • y)| ≤ 2 * dist x y := by
  have h1 := dist_triangle4 (g • x) (g • y) (h • y) (h • x)
  have h2 := dist_triangle4 (g • y) (g • x) (h • x) (h • y)
  simp only [dist_smul, dist_comm y x] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- If the orbit space is bounded, then the orbit map is onto a net. -/
theorem exists_forall_exists_dist_smul_le [BoundedSpace (orbitRel.Quotient G X)] (x : X) :
    ∃ D : ℝ, ∀ y : X, ∃ g : G, dist (g • x) y ≤ D :=
  isNet_range_iff.1 ((isNet_orbit_iff_boundedSpace (G := G) x).2 ‹_›)

omit [IsIsometricSMul G X] in
/-- For a properly discontinuous action, `x` has a positive distance from the other points of its
orbit. -/
theorem exists_pos_forall_le_dist_smul [ProperlyDiscontinuousSMul G X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, 0 < dist x (g • x) → r ≤ dist x (g • x) := by
  by_contra! H
  choose! g h2 h3 using fun n : ℕ ↦ H (1 / (n + 1)) (by positivity)
  have hlim : Tendsto (fun n ↦ dist x (g n • x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (h3 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim' : Tendsto (fun n ↦ g n • x) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using hlim
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := x)) hlim'.isCompact_insert_range
  have hfin2 : (range fun n ↦ dist x (g n • x)).Finite := by
    refine (hfin.image fun g ↦ dist x (g • x)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨g n, ⟨g n • x, by simp, mem_insert_of_mem _ (mem_range_self n)⟩, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := exists_min_image _ id hfin2 (range_nonempty _)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (h2 n))).exists
  exact hm.not_ge (hmin _ (mem_range_self m))

omit [IsIsometricSMul G X] in
/-- For a properly discontinuous action, stabilizers are finite. -/
theorem finite_stabilizer [ProperlyDiscontinuousSMul G X] (x : X) :
    (stabilizer G x : Set G).Finite := by
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := x)) (isCompact_singleton (x := x))).subset fun g hg ↦ ?_
  exact ⟨x, ⟨x, rfl, hg⟩, rfl⟩

omit [IsIsometricSMul G X] in
/-- For a properly discontinuous action on a proper space only finitely many elements move `x` by at
most `r`. -/
theorem finite_displacementSet_of_properSpace [ProperSpace X] [ProperlyDiscontinuousSMul G X]
    (x : X)
    (r : ℝ) : (displacementSet G x r).Finite := by
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := x)) (isCompact_closedBall x r)).subset fun g hg ↦ ?_
  exact ⟨g • x, ⟨x, rfl, rfl⟩, by rwa [mem_closedBall']⟩

end Orbits

/-! ### Cocompact actions -/

section Cocompact

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- If the orbit space is compact, the stabilizer of `x` is finite, and the other points of the
orbit have distance at least `4 * s` from `x`, then the closed ball of radius `s` about `x` is
compact. -/
theorem isCompact_closedBall_of_compactSpace_quotient [CompactSpace (orbitRel.Quotient G X)] {x : X}
    {s : ℝ} (hs : 0 < s) (hsep : ∀ g : G, g • x ≠ x → 4 * s ≤ dist x (g • x))
    (hstab : (stabilizer G x : Set G).Finite) : IsCompact (closedBall x s) := by
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  obtain ⟨q, φ, hφ, hq⟩ :=
    CompactSpace.tendsto_subseq fun n ↦ (⟦y n⟧ : orbitRel.Quotient G X)
  induction q using Quotient.inductionOn with | h w => ?_
  have h1 (n : ℕ) : ∃ g : G, dist (y (φ n)) (g • w) <
      dist (⟦y (φ n)⟧ : orbitRel.Quotient G X) ⟦w⟧ + 1 / (n + 1) := by
    refine exists_lt_of_ciInf_lt ?_
    rw [← orbitRel.Quotient.dist_mk_mk]
    exact lt_add_of_pos_right _ (by positivity)
  choose g hg using h1
  have hlim : Tendsto (fun n ↦ dist (y (φ n)) (g n • w)) atTop (𝓝 0) := by
    have h2 := (tendsto_iff_dist_tendsto_zero.1 hq).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hg n).le) h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hs))
  have hclose (n : ℕ) (hn : M ≤ n) : dist x (g n • w) < 2 * s := by
    have h3 := mem_closedBall'.1 (hy (φ n))
    linarith [dist_triangle x (y (φ n)) (g n • w), hM n hn]
  have hmem (n : ℕ) (hn : M ≤ n) : g n • w ∈ (fun h : G ↦ h • g M • w) '' stabilizer G x := by
    refine ⟨g n * (g M)⁻¹, ?_, by simp [smul_smul]⟩
    by_contra hne
    have h4 := hsep (g n * (g M)⁻¹) hne
    have h5 := dist_triangle x (g n • w) ((g n * (g M)⁻¹) • x)
    have h6 : dist (g n • w) ((g n * (g M)⁻¹) • x) = dist x (g M • w) := by
      rw [mul_smul, dist_smul, ← dist_smul (g M) w, smul_inv_smul, dist_comm]
    linarith [hclose n hn, hclose M le_rfl]
  obtain ⟨t, -, ψ, hψ, ht⟩ := (hstab.image fun h : G ↦ h • g M • w).isCompact.tendsto_subseq
    (x := fun n ↦ g (n + M) • w) fun n ↦ hmem _ (Nat.le_add_left M n)
  have hψ' : Tendsto (fun n ↦ ψ n + M) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ M) hψ.tendsto_atTop
  have hmono : StrictMono fun n ↦ φ (ψ n + M) := hφ.comp (hψ.add_const M)
  have hy' : Tendsto (fun n ↦ y (φ (ψ n + M))) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
    have h7 := (hlim.comp hψ').add ht
    rw [add_zero] at h7
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _) h7
  exact ⟨t, isClosed_closedBall.mem_of_tendsto hy' (Eventually.of_forall fun n ↦ hy _),
    _, hmono, hy'⟩

variable [CompactSpace (orbitRel.Quotient G X)]
  (hsep : ∀ x : X, ∃ r : ℝ, 0 < r ∧ ∀ g : G, g • x ≠ x → r ≤ dist x (g • x))
  (hstab : ∀ x : X, (stabilizer G x : Set G).Finite)

include hsep hstab

/-- Under the hypotheses of `properSpace_of_compactSpace_quotient`, all closed balls of a certain
radius are compact. -/
theorem exists_pos_forall_isCompact_closedBall :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : X, IsCompact (closedBall x ρ) := by
  have h1 (x : X) : ∃ s : ℝ, 0 < s ∧ IsCompact (closedBall x (2 * s)) := by
    obtain ⟨r, hr, h⟩ := hsep x
    refine ⟨r / 8, by positivity, ?_⟩
    exact isCompact_closedBall_of_compactSpace_quotient (by positivity)
      (fun g hg ↦ by linarith [h g hg]) (hstab x)
  choose s hs hK using h1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun q : orbitRel.Quotient G X ↦ ball q (s q.out)) fun q _ ↦ ball_mem_nhds _ (hs _)
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ t, ρ ≤ s q.out := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, -, hmin⟩ := t.exists_min_image (fun q ↦ s q.out) hne
      exact ⟨_, hs _, hmin⟩
  refine ⟨ρ, hρ, fun x ↦ ?_⟩
  obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (ht (mem_univ (⟦x⟧ : orbitRel.Quotient G X)))
  have h2 : (⟦x⟧ : orbitRel.Quotient G X) ∈ Quotient.mk _ '' ball q.out (s q.out) := by
    rw [← orbitRel.Quotient.ball_mk, Quotient.out_eq]
    exact hq
  obtain ⟨z, hz, hzx⟩ := h2
  obtain ⟨g, rfl⟩ : ∃ g : G, g • z = x := orbitRel_apply.1 (Quotient.exact hzx.symm)
  rw [← Metric.smul_closedBall]
  refine IsCompact.smul g ((hK q.out).of_isClosed_subset isClosed_closedBall ?_)
  refine closedBall_subset_closedBall' ?_
  linarith [mem_ball.1 hz, hρt q hqt]

/-- **A length space with a cocompact action is proper.** Let `G` act by isometries on a length
space `X` with compact orbit space, such that stabilizers are finite and every `x` has a positive
distance from the other points of its orbit. Then closed balls of `X` are compact. -/
theorem properSpace_of_compactSpace_quotient [IsLengthSpace X] : ProperSpace X := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_isCompact_closedBall hsep hstab
  have : WeaklyLocallyCompactSpace X := ⟨fun x ↦ ⟨_, h x, closedBall_mem_nhds x hρ⟩⟩
  have : CompleteSpace X := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.1 hu ρ hρ
    obtain ⟨a, -, ha⟩ := cauchySeq_tendsto_of_isComplete (h (u M)).isComplete
      (u := fun n ↦ u (n + M)) (fun n ↦ (hM _ (Nat.le_add_left M n)).le)
      (hu.comp_tendsto (tendsto_add_atTop_nat M))
    exact ⟨a, (tendsto_add_atTop_iff_nat M).1 ha⟩
  exact LengthSpaces.properSpace_of_completeSpace

/-- Under the hypotheses of `properSpace_of_compactSpace_quotient`, only finitely many elements of
`G` move `x` by at most `r`. -/
theorem finite_displacementSet_of_compactSpace_quotient [IsLengthSpace X] (x : X) (r : ℝ) :
    (displacementSet G x r).Finite := by
  classical
  have := properSpace_of_compactSpace_quotient hsep hstab
  obtain ⟨ε, hε, hεx⟩ := hsep x
  refine Finite.of_finite_fibers (fun g : G ↦ g • x) ?_ ?_
  · obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall x r)
      (half_pos hε)
    refine Finite.of_finite_fibers (fun y ↦ if h : ∃ z ∈ t, y ∈ ball z (ε / 2) then h.choose else x)
      ((ht.insert x).subset ?_) ?_
    · rintro _ ⟨y, -, rfl⟩
      dsimp only
      split_ifs with h
      · exact mem_insert_of_mem _ h.choose_spec.1
      · exact mem_insert _ _
    · rintro z -
      refine Set.Subsingleton.finite ?_
      rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩ _ ⟨⟨b, hb, rfl⟩, hb'⟩
      have hex (a : G) (ha : a ∈ displacementSet G x r) : ∃ z ∈ t, a • x ∈ ball z (ε / 2) := by
        simpa using hcov (mem_closedBall'.2 ha)
      have key (a : G) (ha : a ∈ displacementSet G x r) (ha' : (if h : ∃ z ∈ t,
          a • x ∈ ball z (ε / 2) then h.choose else x) = z) : dist (a • x) z < ε / 2 := by
        rw [dite_eq_left (hex a ha)] at ha'
        exact ha' ▸ (hex a ha).choose_spec.2
      by_contra hne
      have h1 := hεx (a⁻¹ * b) fun h ↦ hne (by
        rw [mul_smul, inv_smul_eq_iff] at h; exact h.symm)
      rw [← dist_smul_smul_eq] at h1
      linarith [dist_triangle_right (a • x) (b • x) z, key a ha ha', key b hb hb']
  · rintro _ ⟨a, -, rfl⟩
    refine ((hstab x).image (a * ·)).subset fun b hb ↦ ⟨a⁻¹ * b, ?_, by simp⟩
    have hb' : b • x = a • x := hb.2
    simp [mul_smul, hb']

variable [IsLengthSpace X]

/-- A group with a cocompact action on a length space, with finite stabilizers and with a positive
distance of each point from the other points of its orbit, is finitely generated. -/
theorem group_fg_of_compactSpace_quotient [Nonempty X] : Group.FG G :=
  let x := Classical.arbitrary X
  group_fg_of_finite_displacementSet (exists_forall_exists_dist_smul_le x)
    (finite_displacementSet_of_compactSpace_quotient hsep hstab x)

/-- **The lemma of Švarc and Milnor for cocompact actions on length spaces**, not necessarily free
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.3.21): the orbit map
of every point is a quasi-isometry from `G`, with the word metric of any finite generating set, to
the space. -/
theorem exists_isQuasiIsometry_smul_of_compactSpace_quotient (x : X) {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] :
    ∃ L C : ℝ, IsQuasiIsometry L C (fun g : WithWordDist S ↦ g.toGroup • x) :=
  exists_isQuasiIsometry_smul (exists_forall_exists_dist_smul_le x)
    (finite_displacementSet_of_compactSpace_quotient hsep hstab x) hS

/-- **The orbit metric of a cocompact action on a length space is bi-Lipschitz equivalent to every
word metric** if only `1` fixes the point `x` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 8.3.19). -/
theorem exists_wordDist_le_and_dist_smul_le_of_compactSpace_quotient (x : X)
    (hx : ∀ g : G, g • x = x → g = 1) {S : Set G} (hS : S.Finite)
    (hS' : Subgroup.closure S = ⊤) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ g h : G, wordDist S g h ≤ K * dist (g • x) (h • x) ∧
      dist (g • x) (h • x) ≤ K * wordDist S g h :=
  exists_wordDist_le_and_dist_smul_le (exists_forall_exists_dist_smul_le x)
    (finite_displacementSet_of_compactSpace_quotient hsep hstab x)
    (fun g hg ↦ dist_pos.2 fun h ↦ hg (hx g h.symm)) hS hS'

end Cocompact

/-! ### Properly discontinuous actions -/

section ProperlyDiscontinuous

variable {G X Y : Type*} [Group G] [MetricSpace X] [IsLengthSpace X] [MulAction G X]
  [IsIsometricSMul G X] [ProperlyDiscontinuousSMul G X] [CompactSpace (orbitRel.Quotient G X)]
  [MetricSpace Y] [IsLengthSpace Y] [MulAction G Y] [IsIsometricSMul G Y]
  [ProperlyDiscontinuousSMul G Y] [CompactSpace (orbitRel.Quotient G Y)]

omit [IsLengthSpace X] [IsIsometricSMul G X] [CompactSpace (orbitRel.Quotient G X)] in
theorem exists_pos_forall_le_dist_smul_of_ne (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : G, g • x ≠ x → r ≤ dist x (g • x) :=
  let ⟨r, hr, h⟩ := exists_pos_forall_le_dist_smul (G := G) x
  ⟨r, hr, fun g hg ↦ h g (dist_pos.2 hg.symm)⟩

/-- A length space with a properly discontinuous cocompact action by isometries is quasi-isometric
to the group, with the word metric of an arbitrary finite generating set. -/
theorem isQuasiIsometric_withWordDist_of_properlyDiscontinuousSMul [Nonempty X] {S : Set G}
    (hS : S.Finite) [Fact (Subgroup.closure S = ⊤)] : IsQuasiIsometric (WithWordDist S) X :=
  let ⟨_, _, h⟩ := exists_isQuasiIsometry_smul_of_compactSpace_quotient
    exists_pos_forall_le_dist_smul_of_ne finite_stabilizer (Classical.arbitrary X) hS
  h.isQuasiIsometric

/-- **Two length spaces with properly discontinuous cocompact actions of the same group are
quasi-isometric** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary
8.3.20). -/
theorem isQuasiIsometric_of_properlyDiscontinuousSMul (G : Type*) [Group G] [MulAction G X]
    [IsIsometricSMul G X] [ProperlyDiscontinuousSMul G X] [CompactSpace (orbitRel.Quotient G X)]
    [MulAction G Y] [IsIsometricSMul G Y] [ProperlyDiscontinuousSMul G Y]
    [CompactSpace (orbitRel.Quotient G Y)] [Nonempty X] [Nonempty Y] : IsQuasiIsometric X Y := by
  obtain ⟨S, hS, hS'⟩ := Group.fg_iff.1 (group_fg_of_compactSpace_quotient (G := G) (X := X)
    exists_pos_forall_le_dist_smul_of_ne finite_stabilizer)
  have := Fact.mk hS
  exact (isQuasiIsometric_withWordDist_of_properlyDiscontinuousSMul hS').symm.trans
    (isQuasiIsometric_withWordDist_of_properlyDiscontinuousSMul hS')

end ProperlyDiscontinuous

end TopComb.QuasiIsometries
