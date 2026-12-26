module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
public import TopComb.ClosedCovers.CombExample

/-!
# A locally finite closed cover of the circle

The unit circle is the union of the arcs `{exp (2πit) | 1/(i+1) ≤ t ≤ 1/i}` for `i = 1, 2, …`. The
arcs are closed, every point lies in at most two of them, and every nonempty intersection of arcs is
an arc or a point. The nerve is an infinite path with one end, so it is contractible, and the circle
is not homotopy equivalent to it (`TopComb.ClosedCovers.not_nonempty_homotopyEquiv_nerve_arcs`). So
the nerve theorem for finite closed covers does not extend to infinite closed covers such that every
point lies in finitely many sets.

The arc with the parameters between `1/(n+2)` and `1/(n+1)` is `arc n` here, for `n = 0, 1, …`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, p. 1850.
-/

@[expose] public section

open Set Topology AbstractSimplicialComplex Real
open scoped ContinuousMap

namespace TopComb.ClosedCovers

/-- The point `exp (2πit)` of the unit circle. -/
noncomputable def turn (t : ℝ) : Circle := Circle.exp (2 * π * t)

theorem continuous_turn : Continuous turn := by
  unfold turn
  fun_prop

/-- The set of parameters of the `n`-th arc. -/
noncomputable def arcParameters (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

/-- The arc `{exp (2πit) | 1/(n+2) ≤ t ≤ 1/(n+1)}` of the unit circle. -/
noncomputable def arc (n : ℕ) : Set Circle := turn '' arcParameters n

theorem arcParameters_subset (n : ℕ) : arcParameters n ⊆ Ioc 0 1 := fun t ht =>
  ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.trans (by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)])⟩

/-- A number `t > 0` is a parameter of the `n`-th arc if and only if `n + 1 ≤ 1/t ≤ n + 2`. -/
theorem mem_arcParameters_iff {n : ℕ} {t : ℝ} (ht : 0 < t) :
    t ∈ arcParameters n ↔ (n : ℝ) + 1 ≤ 1 / t ∧ 1 / t ≤ n + 2 := by
  rw [arcParameters, mem_Icc, and_comm, le_one_div ht (by positivity),
    one_div_le (by positivity) ht]

theorem injOn_turn : InjOn turn (Ioc 0 1) := fun s hs t ht h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : s = t + m := by
    have : 2 * π * (s - (t + m)) = 0 := by linear_combination hm
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have h2 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h3 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
  have h4 : m = 0 := by
    have h5 : m < 1 := by exact_mod_cast h2
    have h6 : -1 < m := by exact_mod_cast h3
    omega
  rw [h1, h4, Int.cast_zero, add_zero]

theorem image_turn_Ioc : turn '' Ioc 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  have h1 := Circle.exp_arg z
  have hπ := Real.pi_pos
  have h2 := Complex.neg_pi_lt_arg (z : ℂ)
  have h3 := Complex.arg_le_pi (z : ℂ)
  by_cases h : 0 < Complex.arg z
  · refine ⟨Complex.arg z / (2 * π), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [turn, mul_div_cancel₀ _ (by positivity), h1]
  · refine ⟨Complex.arg z / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
    · have : -1 < Complex.arg z / (2 * π) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    · have : Complex.arg z / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h)
        (by positivity)
      linarith
    · rw [turn, mul_add, mul_div_cancel₀ _ (by positivity), mul_one, Circle.exp_add_two_pi, h1]

theorem isClosed_arc (n : ℕ) : IsClosed (arc n) :=
  (isCompact_Icc.image continuous_turn).isClosed

theorem arc_nonempty (n : ℕ) : (arc n).Nonempty :=
  (nonempty_Icc.2 (one_div_le_one_div_of_le (by positivity) (by linarith))).image _

/-- The arcs cover the circle. -/
theorem iUnion_arc : ⋃ n, arc n = univ := by
  rw [← image_turn_Ioc]
  simp only [arc, ← image_iUnion]
  refine congrArg _ (Subset.antisymm (iUnion_subset arcParameters_subset) fun t ht => ?_)
  have h1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht.1]; linarith [ht.2]
  have h2 := Nat.floor_le (zero_le_one.trans h1)
  have h3 := Nat.lt_floor_add_one (1 / t)
  obtain ⟨n, hn⟩ : ∃ n, ⌊1 / t⌋₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.floor_pos.2 h1).ne'
  rw [hn] at h2 h3
  push_cast at h2 h3
  exact mem_iUnion.2 ⟨n, (mem_arcParameters_iff ht.1).2 ⟨h2, by linarith⟩⟩

theorem turn_mem_arc_iff {t : ℝ} (ht : t ∈ Ioc 0 1) {n : ℕ} :
    turn t ∈ arc n ↔ t ∈ arcParameters n :=
  injOn_turn.mem_image_iff (arcParameters_subset n) ht

/-- Every point of the circle lies in finitely many arcs. -/
theorem finite_setOf_mem_arc (z : Circle) : {n | z ∈ arc n}.Finite := by
  obtain ⟨t, ht, rfl⟩ := image_turn_Ioc.ge (mem_univ z)
  refine (finite_Iic ⌊1 / t⌋₊).subset fun n hn => ?_
  have h := ((mem_arcParameters_iff ht.1).1 ((turn_mem_arc_iff ht).1 hn)).1
  exact Nat.le_floor (by linarith)

theorem biInter_arc (J : Finset ℕ) :
    ⋂ n ∈ J, arc n = turn '' ⋂ n ∈ J, arcParameters n := by
  refine Subset.antisymm (fun z hz => ?_) (image_iInter₂_subset _ _)
  obtain ⟨t, ht, rfl⟩ := image_turn_Ioc.ge (mem_univ z)
  exact ⟨t, mem_iInter₂.2 fun n hn => (turn_mem_arc_iff ht).1 (mem_iInter₂.1 hz n hn), rfl⟩

/-- Every nonempty intersection of finitely many arcs is contractible. -/
theorem contractibleSpace_biInter_arc {J : Finset ℕ} (hJ : J.Nonempty)
    (hne : (⋂ n ∈ J, arc n).Nonempty) : ContractibleSpace ↥(⋂ n ∈ J, arc n) := by
  rw [biInter_arc] at hne ⊢
  let S := ⋂ n ∈ J, arcParameters n
  have hS : ContractibleSpace S :=
    (convex_iInter₂ fun n _ => convex_Icc _ _).contractibleSpace (image_nonempty.1 hne)
  obtain ⟨m, hm⟩ := hJ
  have hSm : S ⊆ arcParameters m := biInter_subset_of_mem hm
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_Icc.of_isClosed_subset
    (isClosed_biInter fun n _ => isClosed_Icc) hSm)
  let e := Equiv.Set.imageOfInjOn turn S (injOn_turn.mono (hSm.trans (arcParameters_subset m)))
  have he : Continuous e := (continuous_turn.comp continuous_subtype_val).subtype_mk _
  exact (he.homeoOfEquivCompactToT2).symm.contractibleSpace

/-- The nerve of the cover by arcs is contractible. It has the same faces as the nerve of the
intervals `(n + 2/3, n + 7/3)`, whose union is a half-line. -/
theorem contractibleSpace_nerve_arc : ContractibleSpace (nerve arc arc_nonempty).Realization := by
  refine contractibleSpace_nerve_of_convex arc_nonempty
    (U := fun n : ℕ => Ioo ((n : ℝ) + 2 / 3) (n + 7 / 3)) (fun _ => isOpen_Ioo)
    (fun _ => convex_Ioo _ _) ?_ fun J hJ => ?_
  · have : ⋃ n : ℕ, Ioo ((n : ℝ) + 2 / 3) (n + 7 / 3) = Ioi (2 / 3) := by
      refine Subset.antisymm (iUnion_subset fun n x hx => ?_) fun x hx => ?_
      · exact lt_of_le_of_lt (by linarith [n.cast_nonneg (α := ℝ)]) hx.1
      · have hx : 2 / 3 < x := hx
        have h1 := Nat.floor_le (sub_pos.2 hx).le
        have h2 := Nat.lt_floor_add_one (x - 2 / 3)
        by_cases h : (⌊x - 2 / 3⌋₊ : ℝ) = x - 2 / 3
        · have h3 : ⌊x - 2 / 3⌋₊ ≠ 0 := fun h0 => by
            rw [h0, Nat.cast_zero] at h
            linarith
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h3
          rw [hn] at h
          push_cast at h
          exact mem_iUnion.2 ⟨n, by linarith, by linarith⟩
        · have := lt_of_le_of_ne h1 h
          exact mem_iUnion.2 ⟨⌊x - 2 / 3⌋₊, by linarith, by linarith⟩
    rw [this]
    exact (convex_Ioi _).contractibleSpace nonempty_Ioi
  · rw [biInter_arc, image_nonempty]
    constructor
    · rintro ⟨t, ht⟩
      rw [mem_iInter₂] at ht
      have h0 : 0 < t := (arcParameters_subset _ (ht _ hJ.choose_spec)).1
      refine ⟨1 / t, mem_iInter₂.2 fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := (mem_arcParameters_iff h0).1 (ht n hn)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨x, hx⟩
      rw [mem_iInter₂] at hx
      have hmax := J.max'_mem hJ
      set m := J.max' hJ
      have hm : (0 : ℝ) < m + 1 := by positivity
      refine ⟨1 / ((m : ℝ) + 1), mem_iInter₂.2 fun n hn => ?_⟩
      rw [mem_arcParameters_iff (by positivity), one_div_one_div]
      have h1 : n ≤ m := J.le_max' n hn
      have h2 : m < n + 2 := by
        have h3 := (hx m hmax).1.trans (hx n hn).2
        have h4 : (m : ℝ) < n + 2 := by linarith
        exact_mod_cast h4
      have h3 : m ≤ n + 1 := by omega
      have h1' : (n : ℝ) ≤ m := by exact_mod_cast h1
      have h3' : (m : ℝ) ≤ n + 1 := by exact_mod_cast h3
      constructor <;> linarith

/-- **The nerve theorem does not hold for infinite closed covers**, even if every point lies in
finitely many sets of the cover: the circle is not homotopy equivalent to the nerve of the cover by
the arcs `arc n`. -/
theorem not_nonempty_homotopyEquiv_nerve_arcs :
    ¬ Nonempty (Circle ≃ₕ (nerve arc arc_nonempty).Realization) := fun ⟨e⟩ =>
  have := contractibleSpace_nerve_arc
  Circle.not_contractibleSpace e.contractibleSpace

end TopComb.ClosedCovers
