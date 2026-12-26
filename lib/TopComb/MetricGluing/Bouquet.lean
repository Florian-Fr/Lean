module

public import TopComb.MetricGluing.CommonSubset

/-!
# Bouquets of segments

Take the segments `[0, ℓ i]` and glue all left ends. The *bouquet* `Bouquet ℓ` is the result as a
metric space: the distance of two points of the same segment is the distance in the segment, and for
points of different segments the distances from the common end are added.

* `Bouquet.compactSpace_iff`: the bouquet is compact if and only if for each `ε > 0` only finitely
  many segments have length at least `ε`. So infinitely many segments of length `1` give a space
  that is not compact, and segments of the lengths `1, 1/2, 1/3, …` give a compact space.
* `Bouquet.isEmpty_homeomorph`: for infinitely many segments of positive length the topological
  quotient, with the same points, is not homeomorphic to the bouquet, whatever the lengths are. The
  common end has no countable basis of neighbourhoods in the topological quotient.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.1.17.
-/

@[expose] public section

open Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

variable {ι : Type*} {ℓ : ι → ℝ≥0} {i j : ι}

variable (ℓ) in
/-- The disjoint union of the segments `[0, ℓ i]`. -/
abbrev Segments : Type _ := DisjointUnion fun i => Icc (0 : ℝ) (ℓ i)

variable (ℓ) in
/-- The left end of the segment `[0, ℓ i]`. -/
def leftEnd (i : ι) : Icc (0 : ℝ) (ℓ i) := ⟨0, le_rfl, (ℓ i).2⟩

variable (ℓ) in
/-- The right end of the segment `[0, ℓ i]`. -/
def rightEnd (i : ι) : Icc (0 : ℝ) (ℓ i) := ⟨ℓ i, (ℓ i).2, le_rfl⟩

variable (ℓ) in
/-- The **bouquet of segments** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Example 3.1.17): the segments `[0, ℓ i]` with all left ends glued together, as a metric space.
-/
abbrev Bouquet : Type _ := MetricQuotient (wedgeRel (leftEnd ℓ))

namespace Bouquet

variable (ℓ) in
/-- The point `t` of the segment `[0, ℓ i]` in the bouquet. -/
noncomputable def mk (i : ι) (t : Icc (0 : ℝ) (ℓ i)) : Bouquet ℓ := MetricQuotient.mk _ (.mk i t)

@[elab_as_elim]
theorem ind {P : Bouquet ℓ → Prop} (h : ∀ i t, P (mk ℓ i t)) (p : Bouquet ℓ) : P p := by
  obtain ⟨q, rfl⟩ := MetricQuotient.mk_surjective p
  exact DisjointUnion.ind (P := fun q => P (MetricQuotient.mk _ q)) h q

theorem edist_mk_same (s t : Icc (0 : ℝ) (ℓ i)) : edist (mk ℓ i s) (mk ℓ i t) = edist s t :=
  gluingEDist_wedgeRel_same (leftEnd ℓ) s t

theorem isometry_mk (i : ι) : Isometry (mk ℓ i) := edist_mk_same

private theorem edist_leftEnd (t : Icc (0 : ℝ) (ℓ i)) :
    edist (leftEnd ℓ i) t = ENNReal.ofReal t := by
  rw [Subtype.edist_eq, edist_dist, leftEnd, dist_zero_left, Real.norm_of_nonneg t.2.1]

/-- For points of different segments the distances from the common end are added. -/
theorem edist_mk_of_ne (h : i ≠ j) (s : Icc (0 : ℝ) (ℓ i)) (t : Icc (0 : ℝ) (ℓ j)) :
    edist (mk ℓ i s) (mk ℓ j t) = ENNReal.ofReal s + ENNReal.ofReal t := by
  rw [mk, mk, MetricQuotient.edist_mk, gluingEDist_wedgeRel_of_ne _ h, edist_comm, edist_leftEnd,
    edist_leftEnd]

/-- The distance from the common end. -/
theorem edist_mk_leftEnd (i j : ι) (t : Icc (0 : ℝ) (ℓ j)) :
    edist (mk ℓ i (leftEnd ℓ i)) (mk ℓ j t) = ENNReal.ofReal t := by
  rw [mk, mk, MetricQuotient.edist_mk, gluingEDist_wedgeRel_base (leftEnd ℓ) i j t, edist_leftEnd]

theorem mk_leftEnd_eq (i j : ι) : mk ℓ i (leftEnd ℓ i) = mk ℓ j (leftEnd ℓ j) :=
  MetricQuotient.mk_eq_of_rel (wedgeRel_mk _ i j)

/-- The right ends of two different segments have distance `ℓ i + ℓ j`. -/
theorem edist_mk_rightEnd (h : i ≠ j) :
    edist (mk ℓ i (rightEnd ℓ i)) (mk ℓ j (rightEnd ℓ j)) = ℓ i + ℓ j := by
  rw [edist_mk_of_ne h, rightEnd, rightEnd, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Compactness of a bouquet of segments** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Example 3.1.17). The bouquet of the segments `[0, ℓ i]` is compact if and only if
the lengths `ℓ i` tend to `0`: for each `ε > 0` only finitely many are at least `ε`. -/
theorem compactSpace_iff : CompactSpace (Bouquet ℓ) ↔ Tendsto ℓ cofinite (𝓝 0) := by
  have h0 : Tendsto ℓ cofinite (𝓝 0) ↔ ∀ ε : ℝ≥0, 0 < ε → {i | ε ≤ ℓ i}.Finite := by
    rw [← NNReal.bot_eq_zero, nhds_bot_basis.tendsto_right_iff]
    simp only [NNReal.bot_eq_zero, eventually_cofinite, Set.mem_Iio, not_lt]
  rw [h0]
  constructor
  · intro _ ε hε
    by_contra hinf
    have hinf : {i | ε ≤ ℓ i}.Infinite := hinf
    let u (n : ℕ) : Bouquet ℓ := mk ℓ (hinf.natEmbedding _ n) (rightEnd ℓ _)
    obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq u
    obtain ⟨n, hn⟩ := EMetric.cauchySeq_iff.1 hp.cauchySeq ε (ENNReal.coe_pos.2 hε)
    have hne : (hinf.natEmbedding _ (φ n) : ι) ≠ hinf.natEmbedding _ (φ (n + 1)) := fun h =>
      (hφ n.lt_succ_self).ne ((hinf.natEmbedding _).injective (Subtype.ext h))
    have h := hn n le_rfl (n + 1) n.le_succ
    simp only [Function.comp_apply, u] at h
    rw [edist_mk_rightEnd hne, ← ENNReal.coe_add, ENNReal.coe_lt_coe] at h
    have h1 : ε ≤ ℓ (hinf.natEmbedding _ (φ n)) := (hinf.natEmbedding _ (φ n)).2
    exact h.not_ge (h1.trans le_self_add)
  · intro h
    refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun F _ => ?_⟩
    by_cases hF : ∃ i, range (mk ℓ i) ∈ F
    · -- An ultrafilter on one segment converges.
      obtain ⟨i, hi⟩ := hF
      obtain ⟨p, -, hp⟩ := isCompact_iff_ultrafilter_le_nhds.1
        (isCompact_range (isometry_mk (ℓ := ℓ) i).continuous) F (le_principal_iff.2 hi)
      exact ⟨p, mem_univ p, hp⟩
    · -- All other ultrafilters converge to the common end.
      push Not at hF
      obtain ⟨q⟩ : Nonempty (Bouquet ℓ) := F.neBot.nonempty
      induction q using ind with | h i t => ?_
      refine ⟨mk ℓ i (leftEnd ℓ i), mem_univ _, (Metric.nhds_basis_eball.ge_iff).2 fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      have hfin := h δ (ENNReal.coe_pos.1 hδ)
      have h1 : (⋃ i ∈ {i | δ ≤ ℓ i}, range (mk ℓ i)) ∉ F := by
        rw [Ultrafilter.finite_biUnion_mem_iff hfin]
        push Not
        exact fun i _ => hF i
      refine mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 h1) fun q hq => ?_
      induction q using ind with | h j t => ?_
      rw [Metric.mem_eball, edist_comm, edist_mk_leftEnd]
      refine lt_of_le_of_lt ?_ hδε
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal (t.2.2.trans ?_)
      by_contra! hlt
      exact hq (mem_biUnion (show j ∈ {i | δ ≤ ℓ i} from NNReal.coe_le_coe.1 hlt.le) ⟨t, rfl⟩)

/-- For segments of positive length only the left ends are identified. -/
theorem eqvGen_of_gluingEDist_eq_zero (p q : Segments ℓ)
    (h : gluingEDist (wedgeRel (leftEnd ℓ)) p q = 0) :
    Relation.EqvGen (wedgeRel (leftEnd ℓ)) p q := by
  revert h
  refine DisjointUnion.ind (fun i s => ?_) p
  refine DisjointUnion.ind (fun j t => ?_) q
  intro h
  rcases eq_or_ne i j with rfl | hne
  · rw [gluingEDist_wedgeRel_same, edist_eq_zero] at h
    rw [h]
    exact .refl _
  · rw [gluingEDist_wedgeRel_of_ne _ hne, add_eq_zero, edist_eq_zero, edist_eq_zero] at h
    rw [h.1, ← h.2]
    exact .rel _ _ (wedgeRel_mk _ i j)

/-- **The topological quotient is different from the bouquet**: for infinitely many segments of
positive length the quotient space that is obtained from the disjoint union by identifying the left
ends has no countable basis of neighbourhoods at the common end. The metric quotient has the same
points; see `eqvGen_of_gluingEDist_eq_zero`. -/
theorem not_firstCountableTopology_quot [Infinite ι] (hℓ : ∀ i, 0 < ℓ i) :
    ¬FirstCountableTopology (Quot (wedgeRel (leftEnd ℓ))) := by
  intro _
  obtain ⟨e⟩ : Nonempty (ℕ ↪ ι) := ⟨Infinite.natEmbedding ι⟩
  let π (i : ι) (t : Icc (0 : ℝ) (ℓ i)) : Quot (wedgeRel (leftEnd ℓ)) := Quot.mk _ (.mk i t)
  have hπ (i : ι) : Continuous (π i) :=
    continuous_quot_mk.comp (DisjointUnion.isometry_mk i).continuous
  have hbase (i : ι) : π i (leftEnd ℓ i) = π (e 0) (leftEnd ℓ (e 0)) :=
    Quot.sound (wedgeRel_mk _ _ _)
  obtain ⟨V, hV⟩ := (𝓝 (π (e 0) (leftEnd ℓ (e 0)))).exists_antitone_basis
  -- In the `n`-th segment choose a point of `V n` that is not the left end.
  have key (n : ℕ) : ∃ t : Icc (0 : ℝ) (ℓ (e n)), 0 < (t : ℝ) ∧ π (e n) t ∈ V n := by
    have h1 : (π (e n)) ⁻¹' V n ∈ 𝓝 (leftEnd ℓ (e n)) :=
      (hπ _).continuousAt.preimage_mem_nhds (by rw [hbase]; exact hV.mem n)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    have h3 : (0 : ℝ) < ℓ (e n) := hℓ _
    have h4 : 0 < min (ε / 2) (ℓ (e n)) := lt_min (by positivity) h3
    refine ⟨⟨min (ε / 2) (ℓ (e n)), h4.le, min_le_right _ _⟩, h4, h2 ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, leftEnd, dist_zero_right, Real.norm_of_nonneg h4.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  choose t ht0 htV using key
  -- The points before the chosen ones form an open set that contains no `V n`.
  let P (p : Segments ℓ) : Prop := ∀ n, p.index = e n → (p.2 : ℝ) < t n
  have hP (i : ι) : P (.mk i (leftEnd ℓ i)) := fun n _ => ht0 n
  let W : Set (Quot (wedgeRel (leftEnd ℓ))) := {q | Quot.lift P (fun p q h => by
    obtain ⟨_, i, j, rfl, rfl⟩ := h
    exact propext ⟨fun _ => hP j, fun _ => hP i⟩) q}
  have hW : IsOpen W := by
    refine isOpen_coinduced.2 (DisjointUnion.homeomorph.symm.isOpen_preimage.1 ?_)
    refine isOpen_sigma_iff.2 fun i => ?_
    change IsOpen {s : Icc (0 : ℝ) (ℓ i) | ∀ n, i = e n → (s : ℝ) < t n}
    by_cases hi : ∃ n, i = e n
    · obtain ⟨n, rfl⟩ := hi
      have h1 : {s : Icc (0 : ℝ) (ℓ (e n)) | ∀ m, e n = e m → (s : ℝ) < t m} =
          {s : Icc (0 : ℝ) (ℓ (e n)) | (s : ℝ) < t n} := by
        ext s
        exact ⟨fun h => h n rfl, fun h m hm => by rw [← e.injective hm]; exact h⟩
      rw [h1]
      exact isOpen_lt continuous_subtype_val continuous_const
    · push Not at hi
      have h1 : {s : Icc (0 : ℝ) (ℓ i) | ∀ n, i = e n → (s : ℝ) < t n} = Set.univ :=
        eq_univ_of_forall fun s n h => (hi n h).elim
      exact h1 ▸ isOpen_univ
  obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.1 (hW.mem_nhds (hP (e 0)))
  exact lt_irrefl _ (hn (htV n) n rfl)

/-- **The two quotients are not homeomorphic**: for infinitely many segments of positive length the
topological quotient is not homeomorphic to the metric quotient, also if all lengths are `1`. -/
theorem isEmpty_homeomorph [Infinite ι] (hℓ : ∀ i, 0 < ℓ i) :
    IsEmpty (Quot (wedgeRel (leftEnd ℓ)) ≃ₜ Bouquet ℓ) :=
  ⟨fun h => not_firstCountableTopology_quot hℓ h.isInducing.firstCountableTopology⟩

end Bouquet

end TopComb.MetricGluing
