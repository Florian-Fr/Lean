module

public import TopComb.MetricGluing.FundamentalDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Quotients by translations: circles, strips and tori

A subgroup `S` of a normed group `E` acts on `E` by translations. If `S` is closed, then the metric
quotient is the quotient group `E ⧸ S` with its norm (`quotientIsometryEquiv`). Together with the
theorem on gluing a domain this gives the following spaces.

* `intervalIsometryEquiv`: the interval `[0, 1]` with `0` and `1` glued is the circle
  `AddCircle (1 : ℝ)` of length `1`.
* `stripIsometryEquiv`, `gluingEDist_strip`: the strip `ℝ × [0, 1]` with `(x, 1)` glued to
  `(x + c, 0)` is the quotient of the plane by the translations by the multiples of `(c, -1)`.
* `cubeIsometryEquiv`: the unit cube in `ℝⁿ` with opposite faces glued is the flat torus
  `ℝⁿ / ℤⁿ`. For `n = 2` this is the square with opposite sides glued.
* `edist_flatTorus_mk`: the projection of `ℝⁿ` to the torus preserves the distances in each ball of
  radius `1 / 4`; so the points that come from the vertices of the cube are not distinguished.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Examples 3.1.6, 3.1.16,
  3.1.19, 3.3.8, Exercise 3.1.20.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped ENNReal Topology

namespace TopComb.MetricGluing

/-! ### Quotient groups -/

section Quotient

variable {E : Type*} [SeminormedAddCommGroup E] (S : AddSubgroup E)

/-- The action of a subgroup by translations is isometric. -/
instance instIsIsometricVAddAddSubgroup : IsIsometricVAdd S E :=
  ⟨fun g => (IsometryEquiv.addLeft (g : E)).isometry⟩

/-- The distance in the quotient `E ⧸ S` is the distance of the orbits for the action of `S` by
translations. -/
theorem edist_quotientAddGroup_mk (x y : E) :
    edist (x : E ⧸ S) (y : E ⧸ S) = gluingEDist (vaddRel S) x y := by
  rw [gluingEDist_vaddRel_eq_infEDist, edist_dist, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.norm_mk, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, S.zero_mem⟩)]
  refine le_antisymm (Metric.le_infEDist.2 ?_) (Metric.le_infEDist.2 fun s hs => ?_)
  · rintro _ ⟨s, rfl⟩
    refine (Metric.infEDist_le_edist_of_mem s.2).trans_eq ?_
    change edist (x - y) s = edist x (s + y)
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, sub_sub, add_comm y]
  · refine (Metric.infEDist_le_edist_of_mem (AddAction.mem_orbit y (⟨s, hs⟩ : S))).trans_eq ?_
    change edist x (s + y) = edist (x - y) s
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, sub_sub, add_comm y]

/-- The quotient of a length space by a subgroup is a length space. -/
instance instIsLengthSpaceQuotientAddGroup [IsLengthSpace E] : IsLengthSpace (E ⧸ S) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  induction p, q using Quotient.inductionOn₂ with | h x y => ?_
  have hc' : gluingEDist (vaddRel S) x y < c := (edist_quotientAddGroup_mk S x y).symm.trans_lt hc
  rw [gluingEDist_vaddRel, iInf_lt_iff] at hc'
  obtain ⟨g, hg⟩ := hc'
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hg
  have hLip : LipschitzWith 1 fun x : E => (x : E ⧸ S) := fun x y => by
    rw [ENNReal.coe_one, one_mul, edist_quotientAddGroup_mk]
    exact gluingEDist_le_edist _ x y
  have h := LengthStructures.isCurveJoining_comp hLip.continuous hγ
  have hy : ((g +ᵥ y : E) : E ⧸ S) = y := by
    rw [QuotientAddGroup.eq]
    change -((g : E) + y) + y ∈ S
    rw [neg_add, neg_add_cancel_right]
    exact S.neg_mem g.2
  rw [hy] at h
  exact ⟨_, h, (eVariationOn_comp_le_of_lipschitzWith_one hLip γ _).trans_lt hlen⟩

/-- **The metric quotient by a closed subgroup** is the quotient group with the quotient norm. -/
def quotientIsometryEquiv {E : Type*} [NormedAddCommGroup E] (S : AddSubgroup E)
    [IsClosed (S : Set E)] : MetricQuotient (vaddRel S (X := E)) ≃ᵢ E ⧸ S :=
  MetricQuotient.isometryEquivOfMap (fun x => (x : E ⧸ S))
    (fun x y => by
      rw [ENNReal.coe_one, one_mul, edist_quotientAddGroup_mk]
      exact gluingEDist_le_edist _ x y)
    (fun x y h => edist_eq_zero.1 <|
      (edist_quotientAddGroup_mk S x y).trans (gluingEDist_eq_zero_of_rel h))
    QuotientAddGroup.mk_surjective fun x y => (edist_quotientAddGroup_mk S x y).ge

@[simp]
theorem quotientIsometryEquiv_mk {E : Type*} [NormedAddCommGroup E] (S : AddSubgroup E)
    [IsClosed (S : Set E)] (x : E) : quotientIsometryEquiv S (.mk _ x) = (x : E ⧸ S) := rfl

end Quotient

/-- Two nearby real numbers can be moved into `[0, 1]` by the same integer. -/
theorem eventually_exists_int_add_mem_Icc (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∃ n : ℤ, (n + x : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (n + y : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rcases h1.eq_or_lt with h | h
  · filter_upwards [Icc_mem_nhds (sub_one_lt x) (lt_add_one x)] with y hy
    rcases le_total x y with hxy | hxy
    · refine ⟨-⌊x⌋, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith [hy.2]
    · refine ⟨1 - ⌊x⌋, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith [hy.1]
  · filter_upwards [Icc_mem_nhds h h2] with y hy
    refine ⟨-⌊x⌋, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith [hy.1, hy.2]

/-- Two numbers in `[0, 1]` that differ by an integer are equal or the two end points. -/
theorem eq_or_eq_of_mem_Icc {s t : ℝ} {n : ℤ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : s = n + t) : (n = 0 ∧ s = t) ∨ (n = 1 ∧ s = 1 ∧ t = 0) ∨ (n = -1 ∧ s = 0 ∧ t = 1) := by
  have h1 : (n : ℝ) < 2 := by linarith [hs.2, ht.1]
  have h2 : (-2 : ℝ) < n := by linarith [hs.1, ht.2]
  have h3 : n < 2 := by exact_mod_cast h1
  have h4 : -2 < n := by exact_mod_cast h2
  have h5 : n = 0 ∨ n = 1 ∨ n = -1 := by omega
  rcases h5 with rfl | rfl | rfl
  · exact .inl ⟨rfl, by simpa using h⟩
  · refine .inr (.inl ⟨rfl, ?_, ?_⟩) <;> push_cast at h <;> linarith [hs.2, ht.1]
  · refine .inr (.inr ⟨rfl, ?_, ?_⟩) <;> push_cast at h <;> linarith [hs.1, ht.2]

/-! ### The circle -/

/-- **The interval with glued ends.** The gluing distance on `[0, 1]` for `0 ∼ 1` is the distance in
the circle `ℝ / ℤ`. -/
theorem gluingEDist_interval (s t : Icc (0 : ℝ) 1) :
    gluingEDist (fun p q : Icc (0 : ℝ) 1 => p = 0 ∧ q = 1) s t =
      edist ((s : ℝ) : AddCircle (1 : ℝ)) ((t : ℝ) : AddCircle (1 : ℝ)) := by
  refine Eq.trans ?_ (edist_quotientAddGroup_mk _ _ _).symm
  rw [gluingEDist_vaddRel]
  refine gluingEDist_eq_iInf_edist_vadd (G := AddSubgroup.zmultiples (1 : ℝ)) (fun x => ?_) ?_
    ?_ s t
  · filter_upwards [eventually_exists_int_add_mem_Icc x] with y ⟨n, hn⟩
    exact ⟨⟨n, n, by simp⟩, hn⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨-1, -1, by simp⟩, neg_add_cancel (1 : ℝ)⟩
  · rintro p q ⟨⟨_, n, rfl⟩, h⟩
    have h1 : (p : ℝ) = n + q := by simpa using h.symm
    rcases eq_or_eq_of_mem_Icc p.2 q.2 h1 with ⟨-, h⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
    · rw [Subtype.ext h, gluingEDist_self]
    · rw [gluingEDist_comm]
      exact gluingEDist_eq_zero_of_rel ⟨Subtype.ext h', Subtype.ext h⟩
    · exact gluingEDist_eq_zero_of_rel ⟨Subtype.ext h, Subtype.ext h'⟩

/-- **The interval `[0, 1]` with `0` and `1` glued is the circle of length `1`** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 3.1.16). -/
def intervalIsometryEquiv :
    MetricQuotient (fun p q : Icc (0 : ℝ) 1 => p = 0 ∧ q = 1) ≃ᵢ AddCircle (1 : ℝ) :=
  MetricQuotient.isometryEquivOfMap (fun s => ((s : ℝ) : AddCircle (1 : ℝ)))
    (fun s t => by
      rw [ENNReal.coe_one, one_mul, ← gluingEDist_interval]
      exact gluingEDist_le_edist _ s t)
    (fun s t h => edist_eq_zero.1 <|
      (gluingEDist_interval s t).symm.trans (gluingEDist_eq_zero_of_rel h))
    (fun p => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
      obtain ⟨n, hn, -⟩ := (eventually_exists_int_add_mem_Icc x).self_of_nhds
      refine ⟨⟨n + x, hn⟩, (QuotientAddGroup.eq).2 ⟨-n, ?_⟩⟩
      simp)
    fun s t => (gluingEDist_interval s t).le

/-! ### Strips -/

/-- The strip `ℝ × [0, 1]` in the Euclidean plane. -/
def strip : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ∈ Icc (0 : ℝ) 1}

/-- The point `(x, 1)` of the strip is glued to `(x + c, 0)`. -/
def stripRel (c : ℝ) (p q : strip) : Prop := p.1 1 = 1 ∧ q.1 1 = 0 ∧ q.1 0 = p.1 0 + c

/-- The vector `(c, -1)`. -/
def stripVector (c : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[c, -1]

/-- Two nearby points of the plane can be moved into the strip by the same multiple of `(c, -1)`. -/
theorem eventually_exists_vadd_mem_strip (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ∀ᶠ y in 𝓝 x,
    ∃ g : AddSubgroup.zmultiples (stripVector c), g +ᵥ x ∈ strip ∧ g +ᵥ y ∈ strip := by
  have hv1 : stripVector c 1 = -1 := rfl
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1 := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (eventually_exists_int_add_mem_Icc (x 1))]
    with y ⟨n, hn1, hn2⟩
  refine ⟨⟨(-n) • stripVector c, -n, rfl⟩, ?_, ?_⟩
  · change ((-n) • stripVector c + x) 1 ∈ Icc (0 : ℝ) 1
    simpa [hv1] using hn1
  · change ((-n) • stripVector c + y) 1 ∈ Icc (0 : ℝ) 1
    simpa [hv1] using hn2

/-- Glued points of the strip differ by `(c, -1)`. -/
theorem mem_orbit_of_stripRel (c : ℝ) (p q : strip) (h : stripRel c p q) :
    p.1 ∈ AddAction.orbit (AddSubgroup.zmultiples (stripVector c)) q.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨(-1 : ℤ) • stripVector c, -1, rfl⟩, ?_⟩
  change (-1 : ℤ) • stripVector c + q.1 = p.1
  ext i
  fin_cases i
  · simp [stripVector, h3]
  · simp [stripVector, h1, h2]

/-- Points of the strip that differ by a multiple of `(c, -1)` are glued. -/
theorem gluingEDist_stripRel_eq_zero (c : ℝ) (p q : strip)
    (h : p.1 ∈ AddAction.orbit (AddSubgroup.zmultiples (stripVector c)) q.1) :
    gluingEDist (stripRel c) p q = 0 := by
  have hv0 : stripVector c 0 = c := rfl
  have hv1 : stripVector c 1 = -1 := rfl
  obtain ⟨⟨_, n, rfl⟩, h⟩ := h
  have h0 (i : Fin 2) : p.1 i = n * stripVector c i + q.1 i := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) h.symm
    change p.1 i = (n • stripVector c + q.1) i at h1
    simpa using h1
  have h1 : p.1 1 = (-n : ℤ) + q.1 1 := by rw [h0 1, hv1]; push_cast; ring
  rcases eq_or_eq_of_mem_Icc p.2 q.2 h1 with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · obtain rfl : n = 0 := by omega
    have : p = q := Subtype.ext (by ext i; simpa using h0 i)
    rw [this, gluingEDist_self]
  · obtain rfl : n = -1 := by omega
    refine gluingEDist_eq_zero_of_rel ⟨h3, h4, ?_⟩
    rw [h0 0, hv0]
    push_cast
    ring
  · obtain rfl : n = 1 := by omega
    rw [gluingEDist_comm]
    refine gluingEDist_eq_zero_of_rel ⟨h4, h3, ?_⟩
    rw [h0 0, hv0]
    push_cast
    ring

/-- **The strip with shifted edges glued is a quotient of the plane** by the group of translations
that is generated by `(c, -1)`. -/
def stripIsometryEquiv (c : ℝ) : MetricQuotient (stripRel c) ≃ᵢ
    MetricQuotient (vaddRel (AddSubgroup.zmultiples (stripVector c))
      (X := EuclideanSpace ℝ (Fin 2))) :=
  vaddIsometryEquivOfDomain (eventually_exists_vadd_mem_strip c) (mem_orbit_of_stripRel c)
    (gluingEDist_stripRel_eq_zero c)

@[simp]
theorem stripIsometryEquiv_mk (c : ℝ) (p : strip) :
    stripIsometryEquiv c (.mk _ p) = .mk _ p.1 := rfl

/-- **The strip with shifted edges glued** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Example 3.1.6): if `(x, 1)` is glued to `(x + c, 0)` for all `x`, then the distance
of two points `p`, `q` of the strip is the smallest distance of `p` from the points
`q + n • (c, -1)` for integers `n`. -/
theorem gluingEDist_strip (c : ℝ) (p q : strip) : gluingEDist (stripRel c) p q =
    ⨅ n : ℤ, ENNReal.ofReal √((p.1 0 - q.1 0 - n * c) ^ 2 + (p.1 1 - q.1 1 + n) ^ 2) := by
  have hv0 : stripVector c 0 = c := rfl
  have hv1 : stripVector c 1 = -1 := rfl
  have he (n : ℤ) : edist p.1 (n • stripVector c + q.1) =
      ENNReal.ofReal √((p.1 0 - q.1 0 - n * c) ^ 2 + (p.1 1 - q.1 1 + n) ^ 2) := by
    rw [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
    congr 3
    · simp only [PiLp.add_apply, PiLp.smul_apply, hv0, zsmul_eq_mul]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, hv1, zsmul_eq_mul]
      ring
  rw [gluingEDist_eq_iInf_edist_vadd (eventually_exists_vadd_mem_strip c) (mem_orbit_of_stripRel c)
    (gluingEDist_stripRel_eq_zero c)]
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf ?_)
  · exact (iInf_le _ (⟨n • stripVector c, n, rfl⟩ :
      AddSubgroup.zmultiples (stripVector c))).trans_eq (he n)
  · rintro ⟨_, n, rfl⟩
    exact (iInf_le _ n).trans_eq (he n).symm

/-! ### The torus -/

section Torus

variable (κ : Type*) [Fintype κ]

/-- The subgroup `ℤⁿ` of the vectors with integer coordinates in the Euclidean space `ℝⁿ`. -/
def integerVectors : AddSubgroup (EuclideanSpace ℝ κ) where
  carrier := {x | ∀ i, ∃ n : ℤ, (n : ℝ) = x i}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by simp [hm, hn]⟩
  neg_mem' {x} hx i := by
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by simp [hm]⟩

variable {κ}

omit [Fintype κ] in
theorem mem_integerVectors {x : EuclideanSpace ℝ κ} :
    x ∈ integerVectors κ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := Iff.rfl

/-- The nonzero vectors with integer coordinates have length at least `1`. -/
theorem one_le_norm_of_mem_integerVectors {x : EuclideanSpace ℝ κ} (hx : x ∈ integerVectors κ)
    (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact h0 (by ext i; simpa using h i)
  obtain ⟨n, hn⟩ := hx i
  refine le_trans ?_ (PiLp.norm_apply_le x i)
  rw [← hn, Real.norm_eq_abs, ← Int.cast_abs]
  have : n ≠ 0 := fun h => hi (by rw [← hn, h, Int.cast_zero])
  exact_mod_cast Int.one_le_abs this

instance : IsClosed (integerVectors κ : Set (EuclideanSpace ℝ κ)) := by
  have h : (integerVectors κ : Set (EuclideanSpace ℝ κ)) =
      ⋂ i, (fun x : EuclideanSpace ℝ κ => x i) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    simp [mem_integerVectors]
  rw [h]
  exact isClosed_iInter fun i => Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (by fun_prop)

variable (κ) in
/-- The **flat torus** `ℝⁿ / ℤⁿ`, with the quotient of the Euclidean metric. -/
abbrev FlatTorus : Type _ := EuclideanSpace ℝ κ ⧸ integerVectors κ

variable (κ) in
/-- The unit cube `[0, 1]ⁿ` in Euclidean space. -/
def unitCube : Set (EuclideanSpace ℝ κ) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- Two points of the unit cube on opposite faces are related if they differ only in the coordinate
that is `0` for the first and `1` for the second point. -/
def oppositeFaces (p q : unitCube κ) : Prop :=
  ∃ i, p.1 i = 0 ∧ q.1 i = 1 ∧ ∀ j, j ≠ i → p.1 j = q.1 j

/-- Two points of the unit cube that differ by an integer vector are connected by a chain of
identifications of opposite faces. -/
theorem eqvGen_oppositeFaces {p q : unitCube κ} (h : p.1 - q.1 ∈ integerVectors κ) :
    Relation.EqvGen oppositeFaces p q := by
  classical
  -- Induction on a finite set of coordinates that contains those where the points differ.
  suffices H : ∀ (s : Finset κ) (p : unitCube κ), p.1 - q.1 ∈ integerVectors κ →
      (∀ i ∉ s, p.1 i = q.1 i) → Relation.EqvGen oppositeFaces p q from
    H Finset.univ p h fun i hi => (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p _ hp
    have : p = q := Subtype.ext (by ext i; exact hp i (Finset.notMem_empty i))
    rw [this]
    exact .refl _
  | insert i s _ ih =>
    intro p hpq hp
    -- Replace the `i`-th coordinate of `p` by the one of `q`.
    let p' : EuclideanSpace ℝ κ := WithLp.toLp 2 (Function.update p.1 i (q.1 i))
    have hi : p' i = q.1 i := by simp [p']
    have hne (j : κ) (hj : j ≠ i) : p' j = p.1 j := by simp [p', hj]
    have hp' : p' ∈ unitCube κ := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [hi]; exact q.2 j
      · rw [hne j hj]; exact p.2 j
    have h1 : Relation.EqvGen oppositeFaces p ⟨p', hp'⟩ := by
      obtain ⟨n, hn⟩ := hpq i
      have hn' : p.1 i = n + q.1 i := by
        rw [hn]
        exact (sub_add_cancel _ _).symm
      rcases eq_or_eq_of_mem_Icc (p.2 i) (q.2 i) hn' with ⟨-, h⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
      · have : p = ⟨p', hp'⟩ := Subtype.ext (by
          ext j
          rcases eq_or_ne j i with rfl | hj
          · rw [h, hi]
          · exact (hne j hj).symm)
        rw [← this]
        exact .refl _
      · exact .symm _ _ (.rel _ _ ⟨i, hi.trans h3, h2, hne⟩)
      · exact .rel _ _ ⟨i, h2, hi.trans h3, fun j hj => (hne j hj).symm⟩
    refine h1.trans _ _ _ (ih ⟨p', hp'⟩ (fun j => ?_) fun j hj => ?_)
    · rcases eq_or_ne j i with rfl | hj
      · exact ⟨0, by simp [hi]⟩
      · obtain ⟨n, hn⟩ := hpq j
        exact ⟨n, by simpa [hne j hj] using hn⟩
    · rcases eq_or_ne j i with rfl | hji
      · exact hi
      · rw [hne j hji]
        exact hp j (by simp [hji, hj])

/-- **The cube with opposite faces glued.** The gluing distance on the unit cube is the distance in
the flat torus `ℝⁿ / ℤⁿ`. -/
theorem gluingEDist_oppositeFaces (p q : unitCube κ) :
    gluingEDist oppositeFaces p q = edist (p.1 : FlatTorus κ) (q.1 : FlatTorus κ) := by
  rw [edist_quotientAddGroup_mk, gluingEDist_vaddRel]
  refine gluingEDist_eq_iInf_edist_vadd (fun x => ?_) ?_ ?_ p q
  · have h (i : κ) : ∀ᶠ y : EuclideanSpace ℝ κ in 𝓝 x, ∃ n : ℤ, (n + x i : ℝ) ∈ Icc (0 : ℝ) 1 ∧
        (n + y i : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have hcont : Continuous fun y : EuclideanSpace ℝ κ => y i := by fun_prop
      exact hcont.continuousAt.eventually (eventually_exists_int_add_mem_Icc (x i))
    filter_upwards [eventually_all.2 h] with y hy
    choose n hn1 hn2 using hy
    refine ⟨⟨WithLp.toLp 2 fun i => (n i : ℝ), fun i => ⟨n i, rfl⟩⟩, fun i => ?_, fun i => ?_⟩
    · exact hn1 i
    · exact hn2 i
  · classical
    rintro p q ⟨i, h1, h2, h3⟩
    refine ⟨⟨p.1 - q.1, fun j => ?_⟩, sub_add_cancel p.1 q.1⟩
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨-1, by simp [h1, h2]⟩
    · exact ⟨0, by simp [h3 j hj]⟩
  · rintro p q ⟨g, hg⟩
    refine gluingEDist_eq_zero_of_eqvGen (eqvGen_oppositeFaces ?_)
    rw [← show (g : EuclideanSpace ℝ κ) + q.1 = p.1 from hg, add_sub_cancel_right]
    exact g.2

/-- **The unit cube with opposite faces glued is the flat torus** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Examples 3.1.19 and 3.3.8, for the square). -/
def cubeIsometryEquiv : MetricQuotient (oppositeFaces (κ := κ)) ≃ᵢ FlatTorus κ :=
  MetricQuotient.isometryEquivOfMap (fun p => (p.1 : FlatTorus κ))
    (fun p q => by
      rw [ENNReal.coe_one, one_mul, ← gluingEDist_oppositeFaces]
      exact gluingEDist_le_edist _ p q)
    (fun p q h => edist_eq_zero.1 <|
      (gluingEDist_oppositeFaces p q).symm.trans (gluingEDist_eq_zero_of_rel h))
    (fun p => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
      choose n hn using fun i => (eventually_exists_int_add_mem_Icc (x i)).self_of_nhds
      let g : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i => (n i : ℝ)
      refine ⟨⟨g + x, fun i => (hn i).1⟩, QuotientAddGroup.eq.2 ?_⟩
      rw [neg_add, neg_add_cancel_right]
      exact (integerVectors κ).neg_mem fun i => ⟨n i, rfl⟩)
    fun p q => (gluingEDist_oppositeFaces p q).le

@[simp]
theorem cubeIsometryEquiv_mk (p : unitCube κ) :
    cubeIsometryEquiv (.mk _ p) = (p.1 : FlatTorus κ) := rfl

/-- **The torus is flat**: the projection `ℝⁿ → ℝⁿ / ℤⁿ` preserves the distances of the points in a
ball of radius `1 / 4`. -/
theorem edist_flatTorus_mk {x y z : EuclideanSpace ℝ κ} (hy : edist x y < 1 / 4)
    (hz : edist x z < 1 / 4) : edist (y : FlatTorus κ) (z : FlatTorus κ) = edist y z := by
  rw [edist_quotientAddGroup_mk]
  refine gluingEDist_vaddRel_eq_edist (fun g => ?_) hy hz
  rcases eq_or_ne g 0 with rfl | hg
  · exact .inl fun w => zero_vadd _ w
  · refine .inr ?_
    rw [one_div, ENNReal.mul_inv_cancel four_ne_zero ENNReal.ofNat_ne_top]
    change 1 ≤ edist x ((g : EuclideanSpace ℝ κ) + x)
    rw [edist_dist, add_comm, dist_self_add_right, ENNReal.one_le_ofReal]
    exact one_le_norm_of_mem_integerVectors g.2 fun h => hg (Subtype.ext h)

end Torus

end TopComb.MetricGluing
