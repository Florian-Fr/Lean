module

public import TopComb.AlexandrovSpaces.Conditions
public import TopComb.AlexandrovVolume.Homothety

/-!
# Strainers

Let `X` be a metric space and `κ` a real number. For points `p`, `a`, `b` the **comparison angle**
`pointAngle κ p a b` is the angle at `p` in the triangle with the same sides in the plane of
curvature `κ`. An **`(m, ε)`-strainer** for `p` consists of `m` pairs of points `(a i, b i)` such
that the comparison angle at `p` between `a i` and `b i` is larger than `π - ε`, and the comparison
angles between points of different pairs are larger than `π / 2 - 10 ε` (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 10.8.9). It resembles an orthogonal frame.
The pairs are indexed by an arbitrary type `ι`.

* `IsStrainer κ ε p a b`: the points `a`, `b` form a strainer for `p`.
* `IsStrained κ m ε p`: the point `p` has an `(m, ε)`-strainer.
* `strainerNumber κ X`, `localStrainerNumber κ x`: the supremum of the numbers `m` such that there
  is an `m`-strained point in `X`, or in every neighbourhood of `x`. Here `ε = 1 / (100 m)`.
* `IsStrainer.eventually`, `IsStrainer.exists_forall_abs_sub_lt`: strainers are stable under small
  changes of the distances between the points. In particular the set of strained points is open.
* `IsStrainer.lt_pi_div_two_add`: in an Alexandrov space the angles between different pairs are also
  smaller than `π / 2 + 11 ε`.
* `IsStrainer.of_between`: the points of a strainer can be moved towards `p` along shortest paths.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovVolume
open scoped Topology

namespace TopComb.Strainers

/-! ### Comparison angles of three points -/

section Angle

/-- Comparison angles are lower semicontinuous functions of the sides, also at sides of length `0`
or `π / √κ`, where the angle is `0` by definition. -/
theorem eventually_lt_compAngle {α : Type*} {l : Filter α} {u v w : α → ℝ} {a b c κ x : ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l (𝓝 c))
    (h : x < compAngle κ a b c) : ∀ᶠ t in l, x < compAngle κ (u t) (v t) (w t) := by
  rcases lt_or_ge x 0 with hx | hx
  · exact .of_forall fun t => hx.trans_le (compAngle_nonneg _ _ _ _)
  have h0 := hx.trans_lt h
  refine (tendsto_compAngle hu hv hw (fun h1 => ?_) fun h1 => ?_).eventually_const_lt h
  · rw [compAngle, compHav_of_sn_eq_zero_left h1] at h0
    simp at h0
  · rw [compAngle, compHav_of_sn_eq_zero_right h1] at h0
    simp at h0

variable {X : Type*} [MetricSpace X] {κ x : ℝ} {p a b c a' b' : X}

/-- The **comparison angle** at `p` for the points `a` and `b` in the plane of curvature `κ`. -/
noncomputable abbrev pointAngle (κ : ℝ) (p a b : X) : ℝ :=
  compAngle κ (dist p a) (dist p b) (dist a b)

theorem pointAngle_comm (κ : ℝ) (p a b : X) : pointAngle κ p a b = pointAngle κ p b a := by
  rw [pointAngle, compAngle_comm, dist_comm a b]

/-- A lower bound for a comparison angle is stable under small changes of the three points. -/
theorem eventually_lt_pointAngle {α : Type*} {l : Filter α} {q u v : α → X}
    (hq : Tendsto q l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (h : x < pointAngle κ p a b) : ∀ᶠ t in l, x < pointAngle κ (q t) (u t) (v t) :=
  eventually_lt_compAngle (hq.dist hu) (hq.dist hv) (hu.dist hv) h

theorem isOpen_setOf_lt_pointAngle (κ x : ℝ) (a b : X) : IsOpen {p | x < pointAngle κ p a b} :=
  isOpen_iff_mem_nhds.2 fun _ hp =>
    eventually_lt_pointAngle tendsto_id tendsto_const_nhds tendsto_const_nhds hp

theorem pos_of_pointAngle_pos (h : 0 < pointAngle κ p a b) : 0 < dist p a := by
  refine dist_nonneg.lt_of_ne fun h0 => h.ne' ?_
  rw [pointAngle, ← h0, compAngle_zero_side_left]

/-- If the comparison angle at `p` between `a` and `b` is positive, then `a` has distance less than
`π / √κ` from `p`. -/
theorem lt_pi_of_pointAngle_pos [H : IsAlexandrov κ X] (h : 0 < pointAngle κ p a b) :
    √κ * dist p a < π := by
  refine (H.sqrt_mul_dist_le p a).lt_of_ne fun h0 => h.ne' ?_
  have hs : curvatureSine κ (dist p a) = 0 := by
    have hκ : 0 < √κ := by
      refine (sqrt_nonneg κ).lt_of_ne fun h1 => ?_
      rw [← h1, zero_mul] at h0
      exact pi_pos.ne h0
    rw [← curvatureSine_pi_div_sqrt κ, ← h0, mul_div_cancel_left₀ _ hκ.ne']
  rw [pointAngle, compAngle, compHav_of_sn_eq_zero_left hs]
  simp

/-- **Monotonicity of comparison angles in an Alexandrov space**: if `a'` and `b'` lie on shortest
paths from `p` to `a` and `b` and differ from `p`, then the comparison angle for `a'`, `b'` is at
least that for `a`, `b`. There is no condition on the perimeter. -/
theorem pointAngle_le_of_between [H : IsAlexandrov κ X] (ha : dist p a' + dist a' a = dist p a)
    (hb : dist p b' + dist b' b = dist p b) (ha' : a' ≠ p) (hb' : b' ≠ p) :
    pointAngle κ p a b ≤ pointAngle κ p a' b' := by
  rcases (compAngle_nonneg κ (dist p a) (dist p b) (dist a b)).eq_or_lt with h0 | h0
  · exact h0.symm.trans_le (compAngle_nonneg _ _ _ _)
  have h1 := lt_pi_of_pointAngle_pos h0
  have h2 := lt_pi_of_pointAngle_pos (p := p) (a := b) (b := a)
    (by rw [pointAngle_comm]; exact h0)
  have hs := sqrt_nonneg κ
  have sa : 0 < curvatureSine κ (dist p a') := sn_pos (dist_pos.2 ha'.symm)
    ((mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := a') (y := a)]) hs).trans_lt h1)
  have sb : 0 < curvatureSine κ (dist p b') := sn_pos (dist_pos.2 hb'.symm)
    ((mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := b') (y := b)]) hs).trans_lt h2)
  have h3 := H.hav_hinge_le ha hb h1 h2
  have h4 := compHav_mul (c := dist a' b') sa.ne' sb.ne'
  have h5 : compHav κ (dist p a) (dist p b) (dist a b) ≤
      compHav κ (dist p a') (dist p b') (dist a' b') :=
    le_of_mul_le_mul_right (by linarith) (mul_pos sa sb)
  exact arccos_le_arccos (by linarith)

/-- The comparison angle at a point between `a` and `b` is `π`. -/
theorem pointAngle_eq_pi (h : dist a p + dist p b = dist a b) (ha : a ≠ p) (hb : b ≠ p)
    (hκ : √κ * dist a b < π) : pointAngle κ p a b = π := by
  have h0 := dist_nonneg (x := a) (y := p)
  have h1 := dist_nonneg (x := p) (y := b)
  rw [dist_comm a p] at h h0
  exact ((compAngle_eq_pi_iff ⟨by linarith, by linarith, by linarith, by
    rw [h, ← two_mul]; linarith⟩ (dist_pos.2 ha.symm) (dist_pos.2 hb.symm))).2 h.symm

/-- The **quadruple condition** in terms of the angles at a point. -/
theorem pointAngle_add_add_le [H : IsAlexandrov κ X] (p a b c : X) :
    pointAngle κ p a b + pointAngle κ p b c + pointAngle κ p a c ≤ 2 * π := by
  rw [pointAngle_comm κ p a c]
  exact H.quadruple κ p a b c

end Angle

/-! ### Strainers -/

section Defs

variable {X ι ι' : Type*} [MetricSpace X] {κ ε ε' : ℝ} {p q : X} {a b : ι → X}

/-- The pairs `(a, b)` and `(c, d)` are **almost orthogonal** at `p`: the four mixed comparison
angles are larger than `π / 2 - 10 ε`. -/
structure IsCross (κ ε : ℝ) (p a b c d : X) : Prop where
  left_left : π / 2 - 10 * ε < pointAngle κ p a c
  left_right : π / 2 - 10 * ε < pointAngle κ p a d
  right_left : π / 2 - 10 * ε < pointAngle κ p b c
  right_right : π / 2 - 10 * ε < pointAngle κ p b d

theorem IsCross.symm {a b c d : X} (h : IsCross κ ε p a b c d) : IsCross κ ε p c d a b :=
  ⟨by rw [pointAngle_comm]; exact h.1, by rw [pointAngle_comm]; exact h.3,
    by rw [pointAngle_comm]; exact h.2, by rw [pointAngle_comm]; exact h.4⟩

theorem IsCross.mono {a b c d : X} (h : IsCross κ ε p a b c d) (hε : ε ≤ ε') :
    IsCross κ ε' p a b c d :=
  ⟨by linarith [h.1], by linarith [h.2], by linarith [h.3], by linarith [h.4]⟩

/-- The points `a i`, `b i` form a **strainer** with constant `ε` for the point `p` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 10.8.9). The comparison angles
are those of the plane of curvature `κ`. If `ι` has `m` elements, this is an `(m, ε)`-strainer. -/
structure IsStrainer (κ ε : ℝ) (p : X) (a b : ι → X) : Prop where
  opposite (i : ι) : π - ε < pointAngle κ p (a i) (b i)
  cross (i j : ι) (hij : i ≠ j) : IsCross κ ε p (a i) (b i) (a j) (b j)

variable (κ ε p) in
/-- The strainer condition, written out as in the book. -/
theorem isStrainer_iff : IsStrainer κ ε p a b ↔ (∀ i, π - ε < pointAngle κ p (a i) (b i)) ∧
    ∀ i j, i ≠ j → π / 2 - 10 * ε < pointAngle κ p (a i) (a j) ∧
      π / 2 - 10 * ε < pointAngle κ p (a i) (b j) ∧
      π / 2 - 10 * ε < pointAngle κ p (b i) (b j) :=
  ⟨fun h => ⟨h.1, fun i j hij => ⟨(h.2 i j hij).1, (h.2 i j hij).2, (h.2 i j hij).4⟩⟩,
    fun h => ⟨h.1, fun i j hij => ⟨(h.2 i j hij).1, (h.2 i j hij).2.1, by
      rw [pointAngle_comm]; exact (h.2 j i hij.symm).2.1, (h.2 i j hij).2.2⟩⟩⟩

theorem IsStrainer.mono (h : IsStrainer κ ε p a b) (hε : ε ≤ ε') : IsStrainer κ ε' p a b :=
  ⟨fun i => by linarith [h.1 i], fun i j hij => (h.2 i j hij).mono hε⟩

theorem IsStrainer.comp (h : IsStrainer κ ε p a b) (e : ι' ↪ ι) :
    IsStrainer κ ε p (a ∘ e) (b ∘ e) :=
  ⟨fun i => h.1 (e i), fun i j hij => h.2 (e i) (e j) (e.injective.ne hij)⟩

/-- The two families of a strainer can be exchanged. -/
theorem IsStrainer.swap (h : IsStrainer κ ε p a b) : IsStrainer κ ε p b a :=
  ⟨fun i => by rw [pointAngle_comm]; exact h.1 i, fun i j hij =>
    ⟨(h.2 i j hij).4, (h.2 i j hij).3, (h.2 i j hij).2, (h.2 i j hij).1⟩⟩

theorem isStrainer_of_isEmpty [IsEmpty ι] (κ ε : ℝ) (p : X) (a b : ι → X) :
    IsStrainer κ ε p a b := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-- **Strainers are stable**: if the distances between finitely many points converge to those of a
strainer, then the points form a strainer eventually. The points may lie in varying spaces. -/
theorem IsStrainer.eventually [Finite ι] (h : IsStrainer κ ε p a b) {α : Type*} {l : Filter α}
    {Y : α → Type*} [∀ t, MetricSpace (Y t)] {q : ∀ t, Y t} {u v : ∀ t, ι → Y t}
    (hu : ∀ i, Tendsto (fun t => dist (q t) (u t i)) l (𝓝 (dist p (a i))))
    (hv : ∀ i, Tendsto (fun t => dist (q t) (v t i)) l (𝓝 (dist p (b i))))
    (huu : ∀ i j, Tendsto (fun t => dist (u t i) (u t j)) l (𝓝 (dist (a i) (a j))))
    (huv : ∀ i j, Tendsto (fun t => dist (u t i) (v t j)) l (𝓝 (dist (a i) (b j))))
    (hvv : ∀ i j, Tendsto (fun t => dist (v t i) (v t j)) l (𝓝 (dist (b i) (b j)))) :
    ∀ᶠ t in l, IsStrainer κ ε (q t) (u t) (v t) := by
  simp_rw [isStrainer_iff, eventually_and, eventually_all]
  rw [isStrainer_iff] at h
  exact ⟨fun i => eventually_lt_compAngle (hu i) (hv i) (huv i i) (h.1 i), fun i j hij =>
    (eventually_lt_compAngle (hu i) (hu j) (huu i j) (h.2 i j hij).1).and
      ((eventually_lt_compAngle (hu i) (hv j) (huv i j) (h.2 i j hij).2.1).and
        (eventually_lt_compAngle (hv i) (hv j) (hvv i j) (h.2 i j hij).2.2))⟩

theorem IsStrainer.eventually_nhds [Finite ι] (h : IsStrainer κ ε p a b) :
    ∀ᶠ q in 𝓝 p, IsStrainer κ ε q a b :=
  h.eventually (fun _ => tendsto_id.dist tendsto_const_nhds)
    (fun _ => tendsto_id.dist tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
    (fun _ _ => tendsto_const_nhds) fun _ _ => tendsto_const_nhds

/-- **The set of points with a given strainer is open.** -/
theorem isOpen_setOf_isStrainer [Finite ι] (κ ε : ℝ) (a b : ι → X) :
    IsOpen {p | IsStrainer κ ε p a b} := isOpen_iff_mem_nhds.2 fun _ h => h.eventually_nhds

/-- The constant of a strainer can be made smaller, since the inequalities are strict. -/
theorem IsStrainer.exists_lt [Finite ι] (h : IsStrainer κ ε p a b) :
    ∃ ε' < ε, IsStrainer κ ε' p a b := by
  have h1 : ∀ᶠ δ in 𝓝 ε, IsStrainer κ δ p a b := by
    simp_rw [isStrainer_iff, eventually_and, eventually_all]
    rw [isStrainer_iff] at h
    have hc (c d : ℝ) : Tendsto (fun δ : ℝ => d - c * δ) (𝓝 ε) (𝓝 (d - c * ε)) :=
      (Continuous.tendsto (by fun_prop) ε)
    exact ⟨fun i => by simpa using (hc 1 π).eventually_lt_const (by simpa using h.1 i),
      fun i j hij => ((hc _ _).eventually_lt_const (h.2 i j hij).1).and
        (((hc _ _).eventually_lt_const (h.2 i j hij).2.1).and
          ((hc _ _).eventually_lt_const (h.2 i j hij).2.2))⟩
  obtain ⟨δ, hδ, hδ'⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[<] ε, _)).exists
  exact ⟨δ, hδ', hδ⟩

/-- **Strainers in other metric spaces**: for every strainer there is a `δ > 0` such that all points
of any metric space whose mutual distances differ from those of the strainer by less than `δ` form a
strainer with the same constant. This is the form for Gromov-Hausdorff limits. -/
theorem IsStrainer.exists_forall_abs_sub_lt [Finite ι] (h : IsStrainer κ ε p a b) :
    ∃ δ > 0, ∀ (Y : Type*) [MetricSpace Y] (q : Y) (u v : ι → Y),
      (∀ i, |dist q (u i) - dist p (a i)| < δ) → (∀ i, |dist q (v i) - dist p (b i)| < δ) →
      (∀ i j, |dist (u i) (u j) - dist (a i) (a j)| < δ) →
      (∀ i j, |dist (u i) (v j) - dist (a i) (b j)| < δ) →
      (∀ i j, |dist (v i) (v j) - dist (b i) (b j)| < δ) → IsStrainer κ ε q u v := by
  have key {x r s t : ℝ} (hx : x < compAngle κ r s t) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r' s' t',
      |r' - r| < δ → |s' - s| < δ → |t' - t| < δ → x < compAngle κ r' s' t' := by
    have h1 : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (r, s, t), x < compAngle κ w.1 w.2.1 w.2.2 :=
      eventually_lt_compAngle continuous_fst.continuousAt
        (continuous_fst.comp continuous_snd).continuousAt
        (continuous_snd.comp continuous_snd).continuousAt hx
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' r' s' t' h2 h3 h4
    refine H (y := (r', s', t')) ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨h2.trans hδ'.2, h3.trans hδ'.2, h4.trans hδ'.2⟩
  rw [isStrainer_iff] at h
  have h1 := eventually_all.2 fun i => key (h.1 i)
  have h2 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
    key (h.2 i j hij).1
  have h3 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
    key (h.2 i j hij).2.1
  have h4 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
    key (h.2 i j hij).2.2
  obtain ⟨δ, h1, h2, h3, h4, hδ⟩ := (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
  refine ⟨δ, hδ, fun Y _ q u v hu hv huu huv hvv => (isStrainer_iff _ _ _).2 ⟨fun i =>
    h1 i _ _ _ (hu i) (hv i) (huv i i), fun i j hij => ⟨h2 i j hij _ _ _ (hu i) (hu j) (huu i j),
      h3 i j hij _ _ _ (hu i) (hv j) (huv i j), h4 i j hij _ _ _ (hv i) (hv j) (hvv i j)⟩⟩⟩

/-! ### Strained points -/

/-- The point `p` is an **`(m, ε)`-strained point**: it has an `(m, ε)`-strainer. -/
def IsStrained (κ : ℝ) (m : ℕ) (ε : ℝ) (p : X) : Prop :=
  ∃ a b : Fin m → X, IsStrainer κ ε p a b

theorem IsStrained.mono {m : ℕ} (h : IsStrained κ m ε p) (hε : ε ≤ ε') : IsStrained κ m ε' p :=
  let ⟨a, b, h⟩ := h; ⟨a, b, h.mono hε⟩

theorem IsStrained.of_le {m n : ℕ} (h : IsStrained κ n ε p) (hmn : m ≤ n) : IsStrained κ m ε p :=
  let ⟨_, _, h⟩ := h; ⟨_, _, h.comp (Fin.castLEEmb hmn)⟩

theorem IsStrainer.isStrained [Fintype ι] {m : ℕ} (h : IsStrainer κ ε p a b)
    (hm : m ≤ Fintype.card ι) : IsStrained κ m ε p :=
  .of_le ⟨_, _, h.comp (Fintype.equivFin ι).symm.toEmbedding⟩ hm

theorem isStrained_zero (κ ε : ℝ) (p : X) : IsStrained κ 0 ε p :=
  ⟨Fin.elim0, Fin.elim0, isStrainer_of_isEmpty _ _ _ _ _⟩

/-- **The set of `(m, ε)`-strained points is open.** -/
theorem isOpen_setOf_isStrained (κ : ℝ) (m : ℕ) (ε : ℝ) :
    IsOpen {p : X | IsStrained κ m ε p} := by
  simp only [IsStrained, Set.ofPred_exists]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_setOf_isStrainer κ ε a b

/-- A point is `(m, ε)`-strained if and only if it is `(m, ε')`-strained for some `ε' < ε`. -/
theorem isStrained_iff_exists_lt {m : ℕ} :
    IsStrained κ m ε p ↔ ∃ ε' < ε, IsStrained κ m ε' p :=
  ⟨fun ⟨a, b, h⟩ => let ⟨ε', h1, h2⟩ := h.exists_lt; ⟨ε', h1, a, b, h2⟩,
    fun ⟨_, h1, h2⟩ => h2.mono h1.le⟩

/-- An **`m`-strained point** is an `(m, ε)`-strained point for the fixed number
`ε = 1 / (100 m)`. By `isStrained_iff_exists_lt` it is equivalent to require this for some number
`ε < 1 / (100 m)`. -/
abbrev IsStrainedPoint (κ : ℝ) (m : ℕ) (p : X) : Prop := IsStrained κ m (1 / (100 * m)) p

theorem IsStrainedPoint.of_le {m n : ℕ} (h : IsStrainedPoint κ n p) (hmn : m ≤ n) :
    IsStrainedPoint κ m p := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact isStrained_zero _ _ _
  · refine (IsStrained.of_le h hmn).mono ?_
    have : (0 : ℝ) < m := by exact_mod_cast hm
    gcongr

/-- The **strainer number** of a space: the supremum of the numbers `m` such that there is an
`m`-strained point (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition
10.8.11). -/
noncomputable def strainerNumber (κ : ℝ) (X : Type*) [MetricSpace X] : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∃ p : X, IsStrainedPoint κ m p), (m : ℕ∞)

variable (κ) in
/-- The **strainer number at a point** `x`: the supremum of the numbers `m` such that every
neighbourhood of `x` contains an `m`-strained point (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 10.8.11). -/
noncomputable def localStrainerNumber (x : X) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∀ U ∈ 𝓝 x, ∃ p ∈ U, IsStrainedPoint κ m p), (m : ℕ∞)

theorem IsStrainedPoint.le_strainerNumber {m : ℕ} (h : IsStrainedPoint κ m p) :
    (m : ℕ∞) ≤ strainerNumber κ X := le_iSup₂ (f := fun (m : ℕ) _ => (m : ℕ∞)) m ⟨p, h⟩

theorem IsStrainedPoint.le_localStrainerNumber {m : ℕ} (h : IsStrainedPoint κ m p) :
    (m : ℕ∞) ≤ localStrainerNumber κ p :=
  le_iSup₂ (f := fun (m : ℕ) _ => (m : ℕ∞)) m fun _ hU => ⟨p, mem_of_mem_nhds hU, h⟩

theorem localStrainerNumber_le (κ : ℝ) (x : X) : localStrainerNumber κ x ≤ strainerNumber κ X :=
  iSup₂_le fun _ h => let ⟨_, _, hp⟩ := h univ univ_mem; hp.le_strainerNumber

/-- If the strainer number is less than `m`, there is no `m`-strained point. -/
theorem not_isStrainedPoint_of_lt {m : ℕ} (h : strainerNumber κ X < m) (p : X) :
    ¬ IsStrainedPoint κ m p := fun hp => h.not_ge hp.le_strainerNumber

/-- If the strainer number at `x` is less than `m`, there is no `m`-strained point near `x`. -/
theorem eventually_not_isStrainedPoint {m : ℕ} {x : X} (h : localStrainerNumber κ x < m) :
    ∀ᶠ p in 𝓝 x, ¬ IsStrainedPoint κ m p := by
  by_contra H
  refine h.not_ge (le_iSup₂ (f := fun (m : ℕ) _ => (m : ℕ∞)) m fun U hU => ?_)
  by_contra! H'
  exact H (mem_of_superset hU H')

private theorem exists_eq_of_iSup {P : ℕ → Prop} (h0 : P 0) {n : ℕ}
    (h : (⨆ (m : ℕ) (_ : P m), (m : ℕ∞)) = n) : P n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact h0
  by_contra H
  have h1 : (⨆ (m : ℕ) (_ : P m), (m : ℕ∞)) ≤ (n - 1 : ℕ) := iSup₂_le fun m hm => by
    have h2 : (m : ℕ∞) ≤ n := h ▸ le_iSup₂ (f := fun (m : ℕ) _ => (m : ℕ∞)) m hm
    have h3 : m ≠ n := fun h => H (h ▸ hm)
    exact_mod_cast Nat.le_sub_one_of_lt ((Nat.cast_le.1 h2).lt_of_ne h3)
  rw [h, Nat.cast_le] at h1
  omega

/-- A finite strainer number is attained. -/
theorem exists_isStrainedPoint_of_strainerNumber_eq [Nonempty X] {n : ℕ}
    (h : strainerNumber κ X = n) : ∃ p : X, IsStrainedPoint κ n p :=
  exists_eq_of_iSup (P := fun m => ∃ p : X, IsStrainedPoint κ m p)
    ⟨Classical.arbitrary X, isStrained_zero _ _ _⟩ h

/-- A finite strainer number at a point `x` is attained in every neighbourhood of `x`. -/
theorem exists_isStrainedPoint_of_localStrainerNumber_eq {x : X} {n : ℕ}
    (h : localStrainerNumber κ x = n) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ p ∈ U, IsStrainedPoint κ n p :=
  exists_eq_of_iSup (P := fun m => ∀ U ∈ 𝓝 x, ∃ p ∈ U, IsStrainedPoint κ m p)
    (fun _ hU => ⟨x, mem_of_mem_nhds hU, isStrained_zero _ _ _⟩) h U hU

end Defs

/-! ### Strainers in Alexandrov spaces -/

section Alexandrov

variable {X ι : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X] {p : X} {a b : ι → X}

include H

/-- **The mixed angles of a strainer are close to `π / 2`** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Remark 10.8.10). -/
theorem IsStrainer.lt_pi_div_two_add (h : IsStrainer κ ε p a b) {i j : ι} (hij : i ≠ j) :
    pointAngle κ p (a i) (a j) < π / 2 + 11 * ε ∧ pointAngle κ p (a i) (b j) < π / 2 + 11 * ε ∧
      pointAngle κ p (b i) (b j) < π / 2 + 11 * ε := by
  have h1 := pointAngle_add_add_le (κ := κ) p (a i) (a j) (b j)
  have h2 := pointAngle_add_add_le (κ := κ) p (b i) (a j) (b j)
  have h3 := h.1 j
  have h4 := h.2 i j hij
  exact ⟨by linarith [h4.2], by linarith [h4.1], by linarith [h4.3]⟩

/-- **The points of a strainer can be moved towards `p`** along shortest paths (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.8.12 (1)). -/
theorem IsStrainer.of_between (h : IsStrainer κ ε p a b) {a' b' : ι → X}
    (ha : ∀ i, dist p (a' i) + dist (a' i) (a i) = dist p (a i))
    (hb : ∀ i, dist p (b' i) + dist (b' i) (b i) = dist p (b i)) (ha' : ∀ i, a' i ≠ p)
    (hb' : ∀ i, b' i ≠ p) : IsStrainer κ ε p a' b' := by
  refine ⟨fun i => (h.1 i).trans_le (pointAngle_le_of_between (ha i) (hb i) (ha' i) (hb' i)),
    fun i j hij => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h.2 i j hij).1.trans_le (pointAngle_le_of_between (ha i) (ha j) (ha' i) (ha' j))
  · exact (h.2 i j hij).2.trans_le (pointAngle_le_of_between (ha i) (hb j) (ha' i) (hb' j))
  · exact (h.2 i j hij).3.trans_le (pointAngle_le_of_between (hb i) (ha j) (hb' i) (ha' j))
  · exact (h.2 i j hij).4.trans_le (pointAngle_le_of_between (hb i) (hb j) (hb' i) (hb' j))

/-- The points of a strainer differ from `p`, and have distance less than `π / √κ` from it. -/
theorem IsStrainer.pos_and_lt (h : IsStrainer κ ε p a b) (hε : ε ≤ π) (i : ι) :
    (0 < dist p (a i) ∧ √κ * dist p (a i) < π) ∧ 0 < dist p (b i) ∧ √κ * dist p (b i) < π := by
  have h1 : 0 < pointAngle κ p (a i) (b i) := by linarith [h.1 i]
  have h2 := h1
  rw [pointAngle_comm] at h2
  exact ⟨⟨pos_of_pointAngle_pos h1, lt_pi_of_pointAngle_pos h1⟩, pos_of_pointAngle_pos h2,
    lt_pi_of_pointAngle_pos h2⟩

/-- **Strainers can be chosen arbitrarily close to the point**: all points of the new strainer lie
on shortest paths from `p` to the points of the given one, at a prescribed small distance `r`. -/
theorem IsStrainer.exists_dist_eq_radius (h : IsStrainer κ ε p a b) {r : ℝ} (hr : 0 < r)
    (hra : ∀ i, r ≤ dist p (a i)) (hrb : ∀ i, r ≤ dist p (b i)) :
    ∃ a' b' : ι → X, IsStrainer κ ε p a' b' ∧ (∀ i, dist p (a' i) = r) ∧
      ∀ i, dist p (b' i) = r := by
  have := H.isGeodesicSpace
  choose a' ha1 ha2 using fun i => exists_dist_eq_and_dist_eq_sub p (a i) hr.le (hra i)
  choose b' hb1 hb2 using fun i => exists_dist_eq_and_dist_eq_sub p (b i) hr.le (hrb i)
  refine ⟨a', b', h.of_between (fun i => by rw [ha1, ha2]; ring) (fun i => by rw [hb1, hb2]; ring)
    (fun i h => ?_) fun i h => ?_, ha1, hb1⟩
  · have := ha1 i
    rw [h, dist_self] at this; exact hr.ne this
  · have := hb1 i
    rw [h, dist_self] at this; exact hr.ne this

/-- **There are `1`-strained points of any quality near every point**, unless the space is a single
point: midpoints of shortest paths. -/
theorem exists_isStrained_one [Nontrivial X] (p : X) (hε : 0 < ε) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, IsStrained κ 1 ε q := by
  have := H.isGeodesicSpace
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨x, hx⟩ := exists_ne p
  have hd := dist_pos.2 hx.symm
  obtain ⟨t, ht, ht1, ht2, ht3⟩ : ∃ t > 0, t ≤ dist p x ∧ t < r ∧ √κ * t < π := by
    refine ⟨min (dist p x) (min (r / 2) (1 / (√κ + 1))), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith), ?_⟩
    have h1 : √κ * (1 / (√κ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left (((min_le_right (dist p x) _).trans (min_le_right (r / 2)
      (1 / (√κ + 1))))) (sqrt_nonneg κ)
    linarith [Real.two_le_pi]
  obtain ⟨y, hy, -⟩ := exists_dist_eq_and_dist_eq_sub p x ht.le ht1
  obtain ⟨m, hm1, hm2⟩ := exists_dist_eq_and_dist_eq_sub p y (r := t / 2) (by positivity)
    (by rw [hy]; linarith)
  refine ⟨m, hrU (by rw [Metric.mem_ball, dist_comm, hm1]; linarith), fun _ => p, fun _ => y,
    fun i => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [pointAngle_eq_pi (by rw [hm1, hm2]; ring) _ _ (by rwa [hy])]
  · linarith
  · rintro rfl
    rw [dist_self] at hm1; linarith
  · rintro rfl
    rw [dist_self, hy] at hm2; linarith

end Alexandrov

end TopComb.Strainers
