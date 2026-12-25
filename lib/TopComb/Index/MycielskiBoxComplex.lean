module

public import TopComb.Index.SchrijverBoxComplex
public import TopComb.Index.Use
public import TopComb.Nerve.MycielskiSuspension

@[expose] public section

/-!
# The coindex of the box complex of a generalized Mycielski graph

The generalized Mycielski construction `M_r(G)` (`TopComb.mycielskiGraph r G`) raises the coindex of
the box complex `B₀` by at least one: an odd map `Sᵈ → B₀(G)` gives an odd map
`Sᵈ⁺¹ → B₀(M_r(G))` for `r ≥ 1` (`TopComb.BoxComplex.coindexGE_mycielskiGraph`). With a coloring of
`M_r(G)` by one more color than `G` (`TopComb.colorable_mycielskiGraph`) this gives the theorem of
M. Stiebitz that the construction raises the chromatic number by one if `χ(G) = coind B₀(G) + 1`
(`TopComb.chromaticNumber_mycielskiGraph_eq`). P. Csorba (*Non-tidy spaces and graph
colorings*, Ph.D. thesis, 2005) proved that `B(M_r(G))` is equivariantly homotopy equivalent to the
suspension of `B(G)`.

For the map, call `r - 1 - i` the height of the vertex `(v, i)`, and `r` that of the vertex `z`. Two
vertices `(v, i)` and `(w, j)` with `v` adjacent to `w` are adjacent if their heights differ by one
or are both `0`. Along the last coordinate of `Sᵈ⁺¹` the vertices of `G` on the positive side move
through the heights `…, 3, 1, 0, 2, 4, …` and those on the negative side through
`…, 4, 2, 0, 1, 3, …`, such that the heights that occur at the same time on the two sides are
consecutive or both `0`, until one of the sides reaches the vertex `z`.
-/

open Finset

namespace TopComb

open Examples

variable {V : Type*}

namespace BoxComplex

/-- Homogeneous weights: an odd map `Sᵈ → B₀(G)`, multiplied by the norm, gives continuous
nonnegative functions `P v` on `ℝᵈ⁺¹` such that `P u y ≠ 0 ≠ P v (-y)` only for adjacent `u, v`,
and some `P v` is nonzero at `y` or at `-y` for `y ≠ 0`. -/
theorem exists_homogeneous_weights [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : CoindexGE (involution G) d) : ∃ P : V → EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      (∀ v, Continuous (P v)) ∧ (∀ v y, 0 ≤ P v y) ∧
      (∀ u v y, P u y ≠ 0 → P v (-y) ≠ 0 → G.Adj u v) ∧
      ∀ y ≠ 0, ∃ v, P v y ≠ 0 ∨ P v (-y) ≠ 0 := by
  obtain ⟨g, hg⟩ := h
  have hsph {y : EuclideanSpace ℝ (Fin (d + 1))} (hy : y ≠ 0) :
      NormedSpace.normalize y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simpa using NormedSpace.norm_normalize hy
  classical
  let P (v : V) (y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
    if hy : y ≠ 0 then ‖y‖ * (g ⟨_, hsph hy⟩).val (.inl v) else 0
  have hP (v) {y} (hy : y ≠ 0) : P v y = ‖y‖ * (g ⟨_, hsph hy⟩).val (.inl v) := dite_eq_left hy
  have hP0 (v) : P v 0 = 0 := dite_eq_right (by simp)
  have hb (x : Sphere d) (l) : 0 ≤ (g x).val l ∧ (g x).val l ≤ 1 := by
    have h0 := (g x).property.1.1
    refine ⟨h0 l, ?_⟩
    exact (single_le_sum (fun i _ => h0 i) (mem_univ l)).trans_eq (g x).property.1.2
  have hPneg (v) {y} (hy : y ≠ 0) : P v (-y) = ‖y‖ * (g ⟨_, hsph hy⟩).val (.inr v) := by
    rw [hP v (neg_ne_zero.2 hy), norm_neg]
    have : (⟨_, hsph (neg_ne_zero.2 hy)⟩ : Sphere d) = -⟨_, hsph hy⟩ :=
      Subtype.ext (by simp [NormedSpace.normalize])
    rw [this, hg, flip_inl]
  refine ⟨P, fun v => ?_, fun v y => ?_, fun u v y hu hv => ?_, fun y hy => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [ContinuousAt, hP0]
      refine squeeze_zero_norm (a := fun y => ‖y‖) (fun y => ?_)
        (by simpa using (continuous_norm (E := EuclideanSpace ℝ (Fin (d + 1)))).tendsto 0)
      by_cases hy : y = 0
      · simp [hy, hP0]
      · rw [hP v hy, norm_mul, norm_norm, Real.norm_of_nonneg (hb _ _).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _).2
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (d + 1)) | y ≠ 0} := isOpen_ne
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hopen.mem_nhds hy)
      have : {y : EuclideanSpace ℝ (Fin (d + 1)) | y ≠ 0}.domRestrict (P v) =
          fun y => ‖y.val‖ * (g ⟨_, hsph y.2⟩).val (.inl v) := funext fun y => hP v y.2
      rw [this]
      refine (continuous_norm.comp continuous_subtype_val).mul
        ((continuous_apply _).comp (continuous_subtype_val.comp (g.continuous.comp ?_)))
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
        continuous_subtype_val)
  · by_cases hy : y = 0
    · rw [hy, hP0]
    · rw [hP v hy]
      exact mul_nonneg (norm_nonneg _) (hb _ _).1
  · have hy : y ≠ 0 := fun h0 => hu (h0 ▸ hP0 u)
    rw [hP u hy] at hu
    rw [hPneg v hy] at hv
    exact (g _).property.2 (.inl u) (.inr v) (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hv)
  · obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero
      ((g ⟨_, hsph hy⟩).property.1.2.trans_ne one_ne_zero)
    have hn := norm_ne_zero_iff.2 hy
    rcases l with v | v
    · exact ⟨v, Or.inl (by rw [hP v hy]; exact mul_ne_zero hn hl)⟩
    · exact ⟨v, Or.inr (by rw [hPneg v hy]; exact mul_ne_zero hn hl)⟩

/-- The place of the height `n` on the path `…, 3, 1, 0, 2, 4, …` of the positive side: `n` for even
`n` and `-1 - n` for odd `n`. -/
def heightPlace (n : ℕ) : ℤ := if Even n then n else -1 - n

theorem heightPlace_add_add_one {m n : ℕ} (h : |heightPlace m + heightPlace n + 1| ≤ 2) :
    m + 1 = n ∨ n + 1 = m ∨ (m = 0 ∧ n = 0) := by
  unfold heightPlace at h
  rw [abs_le] at h
  split_ifs at h with h1 h2 h2 <;> grind

/-- **The coindex of a generalized Mycielski graph**: `coind B₀(M_r(G)) ≥ coind B₀(G) + 1` for
`r ≥ 1`. -/
theorem coindexGE_mycielskiGraph [Fintype V] {G : SimpleGraph V} {d r : ℕ} (hr : 1 ≤ r)
    (h : CoindexGE (involution G) d) :
    CoindexGE (involution (mycielskiGraph r G)) (d + 1) := by
  obtain ⟨P, hPc, hP0, hPadj, hPne⟩ := exists_homogeneous_weights h
  let y (x : Sphere (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 fun k => x.val k.castSucc
  let τ (x : Sphere (d + 1)) : ℝ := (r + 1 / 2) * x.val (Fin.last (d + 1))
  have hy : Continuous y := by unfold y; fun_prop
  have hτ : Continuous τ := by unfold τ; fun_prop
  have hyn (x) : y (-x) = -y x := by ext k; simp [y]
  have hτn (x) : τ (-x) = -τ x := by simp [τ]
  -- the weight of the height `n` on the positive side
  let a (n : ℕ) (x : Sphere (d + 1)) : ℝ := max 0 (5 / 4 - |τ x - 1 / 2 - heightPlace n|)
  have hac (n) : Continuous (a n) := by unfold a; fun_prop
  have ha0 (n x) : 0 ≤ a n x := le_max_left _ _
  have ha (n x) : a n x ≠ 0 ↔ |τ x - 1 / 2 - heightPlace n| < 5 / 4 := by
    unfold a
    constructor
    · intro h1
      by_contra! h2
      exact h1 (max_eq_left (by linarith))
    · intro h1
      exact ne_of_gt (lt_max_of_lt_right (by linarith))
  -- heights that occur at the same time
  have hcross {m n x} (h1 : a m x ≠ 0) (h2 : a n (-x) ≠ 0) :
      m + 1 = n ∨ n + 1 = m ∨ (m = 0 ∧ n = 0) := by
    rw [ha, abs_lt] at h1 h2
    rw [hτn] at h2
    refine heightPlace_add_add_one ?_
    have h3 : ((heightPlace m + heightPlace n + 1 : ℤ) : ℝ) < 3 := by push_cast; linarith
    have h4 : (-3 : ℝ) < ((heightPlace m + heightPlace n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3' : heightPlace m + heightPlace n + 1 < 3 := by exact_mod_cast h3
    have h4' : -3 < heightPlace m + heightPlace n + 1 := by exact_mod_cast h4
    rw [abs_le]
    omega
  -- at every time some height is at most `r`
  have hτr (x) : |τ x| ≤ r + 1 / 2 := by
    have h1 : |x.val (Fin.last (d + 1))| ≤ 1 := by
      have := EuclideanSpace.norm_eq x.val
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x.val _).trans (mem_sphere_zero_iff_norm.1 x.property).le
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + 1 / 2)]
    exact mul_le_of_le_one_right (by positivity) h1
  have hex (x) : ∃ n ≤ r, a n x ≠ 0 := by
    have h1 := abs_le.1 (hτr x)
    -- the even integer closest to `τ x - 1 / 2`
    set m : ℤ := round ((τ x - 1 / 2) / 2) with hm
    have h2 := abs_le.1 (abs_sub_round ((τ x - 1 / 2) / 2))
    rw [← hm] at h2
    have h3 : |τ x - 1 / 2 - (2 * m : ℤ)| ≤ 1 := by
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have h3' := abs_le.1 h3
    push_cast at h3'
    have key {n : ℕ} (hn : |τ x - 1 / 2 - heightPlace n| ≤ 1) : a n x ≠ 0 := by
      rw [ha]
      linarith
    have hev {n : ℕ} (hn : Even n) : heightPlace n = n := ite_eq_left hn
    have hodd {n : ℕ} (hn : ¬ Even n) : heightPlace n = -1 - n := ite_eq_right hn
    have h4 : (2 * m : ℤ) ≤ r + 1 := by
      have : ((2 * m : ℤ) : ℝ) ≤ ((r + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h5 : -(r : ℤ) - 2 ≤ 2 * m := by
      have : ((-(r : ℤ) - 2 : ℤ) : ℝ) ≤ ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hr
    push_cast at h1 h4 h5
    rcases le_or_gt 0 m with h0 | h0
    · by_cases h6 : 2 * m = e + 1 + 1
      · refine ⟨e, by omega, key ?_⟩
        have h7 : (2 * m : ℝ) = e + 1 + 1 := by exact_mod_cast h6
        rw [hev ⟨(m - 1).toNat, by omega⟩, abs_le]
        push_cast
        constructor <;> linarith
      · refine ⟨(2 * m).toNat, by omega, key ?_⟩
        rwa [hev ⟨m.toNat, by omega⟩, Int.toNat_of_nonneg (by omega)]
    · by_cases h6 : 2 * m = -((e : ℤ) + 1) - 2
      · refine ⟨e, by omega, key ?_⟩
        have h7 : (2 * m : ℝ) = -((e : ℝ) + 1) - 2 := by exact_mod_cast h6
        rw [hodd (by rw [Nat.not_even_iff]; omega), abs_le]
        push_cast
        constructor <;> linarith
      · refine ⟨(-1 - 2 * m).toNat, by omega, key ?_⟩
        rwa [hodd (by rw [Nat.not_even_iff]; omega), Int.toNat_of_nonneg (by omega),
          sub_sub_cancel]
  -- the weights
  refine coindexGE_of_weights
    (fun p x => Option.elim p (a r x) fun q => P q.1 (y x) * a (r - 1 - q.2) x)
    (fun p => ?_) (fun p x => ?_) (fun p q x hp hq => ?_) fun x => ?_
  · rcases p with _ | ⟨v, i⟩
    · exact hac r
    · exact ((hPc v).comp hy).mul (hac _)
  · rcases p with _ | ⟨v, i⟩
    · exact ha0 _ _
    · exact mul_nonneg (hP0 _ _) (ha0 _ _)
  · rcases p with _ | ⟨v, i⟩ <;> rcases q with _ | ⟨w, j⟩
    · have := hcross hp hq
      omega
    · have := hcross hp (right_ne_zero_of_mul hq)
      have := j.2
      change j.val = 0
      grind
    · have := hcross (right_ne_zero_of_mul hp) hq
      change i.val = 0
      grind
    · have h1 := hcross (right_ne_zero_of_mul hp) (right_ne_zero_of_mul hq)
      have h2 := left_ne_zero_of_mul hq
      rw [hyn] at h2
      refine ⟨hPadj v w _ (left_ne_zero_of_mul hp) h2, ?_⟩
      have := i.2
      have := j.2
      change i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 = r ∧ j.val + 1 = r)
      grind
  · -- some weight is positive on one of the sides
    have side (x) (v) (hv : P v (y x) ≠ 0) : ∃ p : Option (V × Fin r),
        Option.elim p (a r x) (fun q => P q.1 (y x) * a (r - 1 - q.2) x) ≠ 0 := by
      obtain ⟨n, hn, hne⟩ := hex x
      rcases hn.eq_or_lt with rfl | hn
      · exact ⟨none, hne⟩
      · refine ⟨some (v, ⟨r - 1 - n, by omega⟩), mul_ne_zero hv ?_⟩
        rwa [show r - 1 - (r - 1 - n) = n by omega]
    by_cases h0 : y x = 0
    · have h1 : x.val (Fin.last (d + 1)) ^ 2 = 1 := by
        have h2 := EuclideanSpace.norm_sq_eq x.val
        rw [mem_sphere_zero_iff_norm.1 x.property, Fin.sum_univ_castSucc] at h2
        have h3 (k : Fin (d + 1)) : x.val k.castSucc = 0 := congrArg (fun z => z.ofLp k) h0
        simpa [h3] using h2.symm
      have hz : a r x ≠ 0 ∨ a r (-x) ≠ 0 := by
        rw [ha, ha, hτn]
        have hτx : τ x = r + 1 / 2 ∨ τ x = -(r + 1 / 2) := by
          rcases sq_eq_one_iff.1 h1 with h2 | h2 <;> simp [τ, h2]
        unfold heightPlace
        rcases hτx with h2 | h2 <;> split_ifs
        · exact Or.inl (by rw [h2]; push_cast; ring_nf; norm_num)
        · exact Or.inr (by rw [h2]; push_cast; ring_nf; norm_num)
        · exact Or.inr (by rw [h2]; push_cast; ring_nf; norm_num)
        · exact Or.inl (by rw [h2]; push_cast; ring_nf; norm_num)
      exact ⟨none, hz⟩
    · obtain ⟨v, hv | hv⟩ := hPne _ h0
      · exact (side x v hv).imp fun p hp => Or.inl hp
      · rw [← hyn] at hv
        exact (side (-x) v hv).imp fun p hp => Or.inr hp

end BoxComplex

/-- If `G` has a proper coloring with `n` colors, `M_r(G)` has one with `n + 1` colors. -/
theorem colorable_mycielskiGraph {G : SimpleGraph V} {n : ℕ} (r : ℕ) (h : G.Colorable n) :
    (mycielskiGraph r G).Colorable (n + 1) := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk
    (fun p => Option.elim p (Fin.last n) fun q => (c q.1).castSucc) ?_⟩
  rintro (_ | ⟨u, i⟩) (_ | ⟨v, j⟩) hadj
  · exact hadj.elim
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact fun h => c.valid hadj.1 (Fin.castSucc_injective _ h)

/-- **The chromatic number of a generalized Mycielski graph** (M. Stiebitz; see A. Gyárfás,
T. Jensen and M. Stiebitz, *On graphs with strongly independent color-classes*, J. Graph Theory 46
(2004)): if `χ(G) ≤ d + 1` and `coind B₀(G) ≥ d`, the graph `M_r(G)` has chromatic number `d + 2`
for `r ≥ 1`. The hypotheses hold for `M_r(G)` and `d + 1`, so the construction can be repeated. -/
theorem chromaticNumber_mycielskiGraph_eq [Fintype V] {G : SimpleGraph V} {d r : ℕ} (hr : 1 ≤ r)
    (hc : G.Colorable (d + 1)) (h : CoindexGE (BoxComplex.involution G) d) :
    (mycielskiGraph r G).chromaticNumber = (d + 2 : ℕ) :=
  le_antisymm (colorable_mycielskiGraph r hc).chromaticNumber_le
    (BoxComplex.coindexGE_succ_le_chromaticNumber _
      (BoxComplex.coindexGE_mycielskiGraph hr h))

end TopComb
