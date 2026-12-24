module

public import TopComb.TransformationGroups.PlumbingChainTangent

/-!
# The equivariant plumbing according to a chain of tangent disk bundles

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 267–269. Let `A_k` be the tree with vertices `0, 1, …, k - 1` and the edges
`(i, i + 1)`. The plumbing `P^{2n}(A_k)` is obtained from `k` copies of the tangent disk bundle
`E(τ_n)` of `Sⁿ` by identifying, for every edge `(i, i + 1)`, the point `(x, y)` of
`Dⁿ × Dⁿ ⊆ E(τ_n)` in the copy `i` with the point `μ(x, y) = (y, x)` of `Dⁿ × Dⁿ ⊆ E(τ_n)` in the
copy `i + 1`. Here the first `Dⁿ × Dⁿ` is the part of `E(τ_n)` over an invariant disk about the
fixed point `-x₀` of `O(n)` on `Sⁿ`, and the second the part over an invariant disk about `x₀`;
these two disks are disjoint, so that at most two points are identified to one point.

* `TopComb.Plumbing n k`: the plumbing `P^{2n}(A_k)`, a compact Hausdorff space with a continuous
  action of `O(n)`.
* `TopComb.plumbingBoundary n k`: the boundary `∂P^{2n}(A_k)`, the set of the points all of whose
  representatives lie in the sphere bundles `∂E(τ_n)`. A point of the sphere bundle in the copy `i`
  belongs to it exactly when it does not lie over the interior of a disk that is used for the
  plumbing (`TopComb.Plumbing.mk_mem_plumbingBoundary_iff`): across such a point the plumbing
  is continued in the neighbouring copy. Thus `∂P^{2n}(A_k)` is glued from `k` sphere bundles over
  `Sⁿ` with one or two open disks removed.
* `TopComb.plumbingBoundaryOneEquiv`: `∂P^{2n}(A_1)` is the unit tangent sphere bundle of `Sⁿ`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

/-- The image of a normal space under a closed surjective map with closed points is Hausdorff. -/
theorem t2Space_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [T1Space X] {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) : T2Space Y := by
  have h₁ (y : Y) : IsClosed ({y} : Set Y) := by
    obtain ⟨x, rfl⟩ := hs y
    rw [← image_singleton]
    exact hc _ isClosed_singleton
  refine ⟨fun y y' h => ?_⟩
  obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := normal_separation ((h₁ y).preimage hf)
    ((h₁ y').preimage hf) (Disjoint.preimage f (disjoint_singleton.2 h))
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (hyU hxy)
  · rintro ⟨x, hx, hxy⟩
    exact hx (hyV hxy)
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨x, rfl⟩ := hs z
    exact disjoint_left.1 hUV (by_contra fun h => hz ⟨x, h, rfl⟩)
      (by_contra fun h => hz' ⟨x, h, rfl⟩)

variable {n k : ℕ}

variable (n k) in
/-- The disjoint union of `k` copies of `E(τ_n)`. -/
abbrev PlumbingPieces : Type := Fin k × TangentDisk n

/-- **The identification along an edge of `A_k`** (Bredon, p. 267): `p = φ₋(x, y)` in the copy `i`
and `q = φ₊(y, x)` in the copy `i + 1`, where `φ₊`, `φ₋` are the charts of `E(τ_n)` at the fixed
points `x₀` and `-x₀`. -/
def PlumbingGlue (p q : PlumbingPieces n k) : Prop :=
  (p.1 : ℕ) + 1 = q.1 ∧ ∃ x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    p.2 = (TangentDisk.chart (x, y)).reflect ∧ q.2 = TangentDisk.chart (y, x)

namespace PlumbingGlue

variable {p q r : PlumbingPieces n k}

theorem height_fst (h : PlumbingGlue p q) : p.2.height ≤ -(4 / 5) := by
  obtain ⟨-, x, y, hp, -⟩ := h
  rw [hp, TangentDisk.height_reflect]
  exact neg_le_neg (TangentDisk.four_fifths_le_height_chart _)

theorem height_snd (h : PlumbingGlue p q) : 4 / 5 ≤ q.2.height := by
  obtain ⟨-, x, y, -, hq⟩ := h
  rw [hq]
  exact TangentDisk.four_fifths_le_height_chart _

theorem not_glue (h : PlumbingGlue p q) (h' : PlumbingGlue q r) : False := by
  linarith [h.height_snd, h'.height_fst]

theorem right_unique (h : PlumbingGlue p q) (h' : PlumbingGlue p r) : q = r := by
  obtain ⟨hi, x, y, hp, hq⟩ := h
  obtain ⟨hi', x', y', hp', hr⟩ := h'
  have h₁ := congrArg TangentDisk.reflect (hp.symm.trans hp')
  rw [TangentDisk.reflect_reflect, TangentDisk.reflect_reflect] at h₁
  have h₂ := TangentDisk.chart_injective h₁
  refine Prod.ext (Fin.ext (hi.symm.trans hi')) ?_
  rw [hq, hr, (Prod.mk.inj h₂).1, (Prod.mk.inj h₂).2]

theorem left_unique (h : PlumbingGlue p r) (h' : PlumbingGlue q r) : p = q := by
  obtain ⟨hi, x, y, hp, hq⟩ := h
  obtain ⟨hi', x', y', hp', hr⟩ := h'
  have h₂ := TangentDisk.chart_injective (hq.symm.trans hr)
  refine Prod.ext (Fin.ext (Nat.succ_injective (hi.trans hi'.symm))) ?_
  rw [hp, hp', (Prod.mk.inj h₂).1, (Prod.mk.inj h₂).2]

theorem smul (A : orthogonalGroup (Fin n) ℝ) (h : PlumbingGlue p q) :
    PlumbingGlue (p.1, A • p.2) (q.1, A • q.2) := by
  obtain ⟨hi, x, y, hp, hq⟩ := h
  refine ⟨hi, TangentDisk.ballSmul A x, TangentDisk.ballSmul A y, ?_, ?_⟩
  · rw [TangentDisk.chart_smul (x, y) A, TangentDisk.reflect_smul, hp]
  · rw [TangentDisk.chart_smul (y, x) A, hq]

end PlumbingGlue

variable (n k) in
/-- **The equivalence relation of the plumbing**: at most two points are identified. -/
def plumbingSetoid : Setoid (PlumbingPieces n k) where
  r p q := p = q ∨ PlumbingGlue p q ∨ PlumbingGlue q p
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => h.imp Eq.symm Or.symm
      trans := by
        rintro p q r (rfl | h | h) (rfl | h' | h')
        · exact .inl rfl
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inr (.inl h)
        · exact (h.not_glue h').elim
        · exact .inl (h.left_unique h')
        · exact .inr (.inr h)
        · exact .inl (h.right_unique h')
        · exact (h'.not_glue h).elim }

variable (n k) in
/-- **The plumbing `P^{2n}(A_k)`** (Bredon, pp. 267–269): `k` copies of the tangent disk bundle
`E(τ_n)` of `Sⁿ`, the copies `i` and `i + 1` plumbed together at the fixed points `-x₀` and `x₀`
of `O(n)`. -/
def Plumbing : Type := Quotient (plumbingSetoid n k)

namespace Plumbing

instance : TopologicalSpace (Plumbing n k) :=
  inferInstanceAs (TopologicalSpace (Quotient (plumbingSetoid n k)))

/-- The point of the plumbing of a point of the `i`-th copy of `E(τ_n)`. -/
def mk (p : PlumbingPieces n k) : Plumbing n k := Quotient.mk (plumbingSetoid n k) p

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk : PlumbingPieces n k → Plumbing n k) :=
  isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk : PlumbingPieces n k → Plumbing n k) :=
  isQuotientMap_mk.continuous

theorem surjective_mk : Function.Surjective (mk : PlumbingPieces n k → Plumbing n k) :=
  isQuotientMap_mk.surjective

theorem mk_eq_iff {p q : PlumbingPieces n k} :
    mk p = mk q ↔ p = q ∨ PlumbingGlue p q ∨ PlumbingGlue q p :=
  Quotient.eq

/-- **The identification of the plumbing**: `(x, y)` in the copy `i` is `(y, x)` in the copy
`i + 1`. -/
theorem mk_reflect_chart {i j : Fin k} (h : (i : ℕ) + 1 = j)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mk (i, (TangentDisk.chart (x, y)).reflect) = mk (j, TangentDisk.chart (y, x)) :=
  mk_eq_iff.2 (.inr (.inl ⟨h, x, y, rfl, rfl⟩))

instance : CompactSpace (Plumbing n k) :=
  inferInstanceAs (CompactSpace (Quotient (plumbingSetoid n k)))

/-- The relation of the plumbing is closed. -/
theorem isClosed_plumbingGlue :
    IsClosed {p : PlumbingPieces n k × PlumbingPieces n k | PlumbingGlue p.1 p.2} := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let f : {i : Fin k × Fin k // (i.1 : ℕ) + 1 = i.2} × (B × B) →
      PlumbingPieces n k × PlumbingPieces n k := fun t =>
    ((t.1.1.1, (TangentDisk.chart (t.2.1, t.2.2)).reflect),
      (t.1.1.2, TangentDisk.chart (t.2.2, t.2.1)))
  have hf : Continuous f := by
    have h₁ : Continuous fun t : {i : Fin k × Fin k // (i.1 : ℕ) + 1 = i.2} × (B × B) =>
        t.1.1 := continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous fun t : {i : Fin k × Fin k // (i.1 : ℕ) + 1 = i.2} × (B × B) =>
        TangentDisk.chart (t.2.1, t.2.2) := TangentDisk.continuous_chart.comp continuous_snd
    have h₃ : Continuous fun t : {i : Fin k × Fin k // (i.1 : ℕ) + 1 = i.2} × (B × B) =>
        TangentDisk.chart (t.2.2, t.2.1) :=
      TangentDisk.continuous_chart.comp (continuous_snd.snd.prodMk continuous_snd.fst)
    exact (h₁.fst.prodMk (TangentDisk.continuous_reflect.comp h₂)).prodMk (h₁.snd.prodMk h₃)
  convert (isCompact_range hf).isClosed using 1
  ext ⟨p, q⟩
  constructor
  · rintro ⟨hi, x, y, hp, hq⟩
    exact ⟨(⟨(p.1, q.1), hi⟩, (x, y)), Prod.ext (Prod.ext rfl hp.symm) (Prod.ext rfl hq.symm)⟩
  · rintro ⟨⟨⟨⟨i, j⟩, hi⟩, x, y⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hi, x, y, rfl, rfl⟩

instance : T2Space (Plumbing n k) := by
  have h : IsClosed {p : PlumbingPieces n k × PlumbingPieces n k | mk p.1 = mk p.2} := by
    have h₁ := isClosed_plumbingGlue (n := n) (k := k)
    convert isClosed_diagonal.union (h₁.union (h₁.preimage continuous_swap)) using 1
    ext p
    exact mk_eq_iff
  refine t2Space_of_isClosedMap continuous_mk (fun C hC => ?_) surjective_mk
  rw [← isQuotientMap_mk.isClosed_preimage]
  have h₂ : mk ⁻¹' (mk '' C) =
      Prod.snd '' ({p : PlumbingPieces n k × PlumbingPieces n k | mk p.1 = mk p.2} ∩
        Prod.fst ⁻¹' C) := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨(p, q), ⟨hpq, hp⟩, rfl⟩
    · rintro ⟨⟨p, q'⟩, ⟨hpq, hp⟩, rfl⟩
      exact ⟨p, hp, hpq⟩
  rw [h₂]
  exact ((h.inter (hC.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

/-- **The action of `O(n)` on the plumbing** (Bredon, pp. 268–269). -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (Plumbing n k) where
  smul A := Quotient.map (fun p => (p.1, A • p.2)) fun _ _ h =>
    h.imp (fun h => by rw [h]) (Or.imp (.smul A) (.smul A))
  one_smul z := by
    obtain ⟨p, rfl⟩ := surjective_mk z
    change mk (p.1, (1 : orthogonalGroup (Fin n) ℝ) • p.2) = mk p
    rw [one_smul]
  mul_smul A B z := by
    obtain ⟨p, rfl⟩ := surjective_mk z
    change mk (p.1, (A * B) • p.2) = mk (p.1, A • B • p.2)
    rw [mul_smul]

theorem smul_mk (A : orthogonalGroup (Fin n) ℝ) (p : PlumbingPieces n k) :
    A • mk p = mk (p.1, A • p.2) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (Plumbing n k) := by
  have : CompactSpace (orthogonalGroup (Fin n) ℝ) := inferInstance
  have h : Topology.IsQuotientMap
      (Prod.map id mk : orthogonalGroup (Fin n) ℝ × PlumbingPieces n k → _) :=
    (continuous_id.prodMap continuous_mk).isClosedMap.isQuotientMap
      (continuous_id.prodMap continuous_mk) (Function.surjective_id.prodMap surjective_mk)
  refine ⟨h.continuous_iff.2 ?_⟩
  exact continuous_mk.comp (continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd))

end Plumbing

/-! ### The boundary -/

variable (n k) in
/-- **The boundary `∂P^{2n}(A_k)` of the plumbing** (Bredon, p. 269): the set of the points of
`P^{2n}(A_k)` all of whose representatives in the copies of `E(τ_n)` are unit tangent vectors, that
is, lie in the boundary of `E(τ_n)`. -/
def plumbingBoundary : Set (Plumbing n k) :=
  {z | ∀ p : PlumbingPieces n k, Plumbing.mk p = z → p.2.IsUnit}

namespace Plumbing

theorem norm_eq_one_of_height_chart_le {x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : (TangentDisk.chart (x, y)).height ≤ 4 / 5) : ‖x.1‖ = 1 :=
  (TangentDisk.chartHeight_eq_iff (mem_closedBall_zero_iff.1 x.2)).1
    (le_antisymm h (TangentDisk.four_fifths_le_height_chart (x, y)))

theorem height_chart_le_of_isUnit {x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (h : (TangentDisk.chart (y, x)).IsUnit) : (TangentDisk.chart (x, y)).height ≤ 4 / 5 := by
  have h₁ : ‖x.1‖ = 1 := (TangentDisk.isUnit_chart_iff (y, x)).1 h
  have h₂ : TangentDisk.chartHeight x.1 = 4 / 5 := (TangentDisk.chartHeight_eq_iff h₁.le).2 h₁
  rw [TangentDisk.height_chart, h₂]

/-- Along an edge of `A_k`, the lower point is a unit vector exactly when the upper point does not
lie over the interior of the plumbing disk. -/
theorem isUnit_iff_of_plumbingGlue {p q : PlumbingPieces n k} (h : PlumbingGlue p q) :
    (p.2.IsUnit ↔ q.2.height ≤ 4 / 5) ∧ (q.2.IsUnit ↔ -(4 / 5) ≤ p.2.height) := by
  obtain ⟨-, x, y, hp, hq⟩ := h
  rw [hp, hq, TangentDisk.isUnit_reflect_iff, TangentDisk.height_reflect, neg_le_neg_iff]
  exact ⟨⟨fun h => height_chart_le_of_isUnit h, fun h =>
      (TangentDisk.isUnit_chart_iff _).2 (norm_eq_one_of_height_chart_le h)⟩,
    ⟨fun h => height_chart_le_of_isUnit h, fun h =>
      (TangentDisk.isUnit_chart_iff _).2 (norm_eq_one_of_height_chart_le h)⟩⟩

/-- The points over the disk about `-x₀` in the copy `i`, `i + 1 < k`, are identified. -/
theorem exists_plumbingGlue_right {p : PlumbingPieces n k} (hi : (p.1 : ℕ) + 1 < k)
    (h : p.2.height ≤ -(4 / 5)) : ∃ q, PlumbingGlue p q := by
  have h₁ : 4 / 5 ≤ p.2.reflect.height := by
    rw [TangentDisk.height_reflect]
    linarith
  obtain ⟨t, ht⟩ := TangentDisk.mem_range_chart_iff.2 h₁
  exact ⟨(⟨(p.1 : ℕ) + 1, hi⟩, TangentDisk.chart (t.2, t.1)), rfl, t.1, t.2,
    by rw [Prod.mk.eta, ht, TangentDisk.reflect_reflect], rfl⟩

/-- The points over the disk about `x₀` in the copy `i ≥ 1` are identified. -/
theorem exists_plumbingGlue_left {p : PlumbingPieces n k} (hi : 0 < (p.1 : ℕ))
    (h : 4 / 5 ≤ p.2.height) : ∃ q, PlumbingGlue q p := by
  obtain ⟨t, ht⟩ := TangentDisk.mem_range_chart_iff.2 h
  exact ⟨(⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩,
    (TangentDisk.chart (t.2, t.1)).reflect), Nat.sub_add_cancel hi, t.2, t.1, rfl,
    by rw [Prod.mk.eta, ht]⟩

/-- **The boundary of the plumbing in the copies of `E(τ_n)`**: the point `(u, v)`, `u = (a, x)`, of
the copy `i` lies in the boundary of the plumbing if and only if `|v| = 1` and `u` does not lie in
the interior `{a < -4/5}` of the disk used for the plumbing with the copy `i + 1`, `i + 1 < k`, or
in the interior `{a > 4/5}` of the disk used for the plumbing with the copy `i - 1`, `i ≥ 1`. -/
theorem mk_mem_plumbingBoundary_iff {p : PlumbingPieces n k} :
    mk p ∈ plumbingBoundary n k ↔ p.2.IsUnit ∧ ((p.1 : ℕ) + 1 < k → -(4 / 5) ≤ p.2.height) ∧
      (0 < (p.1 : ℕ) → p.2.height ≤ 4 / 5) := by
  constructor
  · intro h
    refine ⟨h _ rfl, fun hi => ?_, fun hi => ?_⟩
    · by_contra! h'
      obtain ⟨q, hq⟩ := exists_plumbingGlue_right hi h'.le
      exact absurd ((isUnit_iff_of_plumbingGlue hq).2.1 (h q (mk_eq_iff.2 (.inr (.inr hq)))))
        (not_le.2 h')
    · by_contra! h'
      obtain ⟨q, hq⟩ := exists_plumbingGlue_left hi h'.le
      exact absurd ((isUnit_iff_of_plumbingGlue hq).1.1 (h q (mk_eq_iff.2 (.inr (.inl hq)))))
        (not_le.2 h')
  · rintro ⟨h, h₁, h₂⟩ q hq
    rcases mk_eq_iff.1 hq with rfl | hq | hq
    · exact h
    · exact (isUnit_iff_of_plumbingGlue hq).1.2 (h₂ (by rw [← hq.1]; exact Nat.succ_pos _))
    · exact (isUnit_iff_of_plumbingGlue hq).2.2 (h₁ (by rw [hq.1]; exact q.1.2))

variable (n k) in
/-- The part of the copies of `E(τ_n)` over the boundary of the plumbing: the points `(u, v)` with
`|v| = 1` and `u` outside the open plumbing disks. -/
def boundaryPieces : Set (PlumbingPieces n k) :=
  {p | p.2.IsUnit ∧ ((p.1 : ℕ) + 1 < k → -(4 / 5) ≤ p.2.height) ∧
    (0 < (p.1 : ℕ) → p.2.height ≤ 4 / 5)}

theorem isClosed_boundaryPieces : IsClosed (boundaryPieces n k) := by
  have hh : Continuous fun p : PlumbingPieces n k => p.2.height :=
    TangentDisk.continuous_height.comp continuous_snd
  have hc (s : Set (Fin k)) : IsClosed {p : PlumbingPieces n k | p.1 ∈ s} :=
    (isClosed_discrete s).preimage continuous_fst
  have h₁ : IsClosed {p : PlumbingPieces n k | (p.1 : ℕ) + 1 < k → -(4 / 5) ≤ p.2.height} := by
    convert (hc {i | ¬((i : ℕ) + 1 < k)}).union (isClosed_le continuous_const hh) using 1
    ext p
    exact imp_iff_not_or
  have h₂ : IsClosed {p : PlumbingPieces n k | 0 < (p.1 : ℕ) → p.2.height ≤ 4 / 5} := by
    convert (hc {i | ¬(0 < (i : ℕ))}).union (isClosed_le hh continuous_const) using 1
    ext p
    exact imp_iff_not_or
  exact (TangentDisk.isClosed_isUnit.preimage (continuous_snd (X := Fin k))).inter (h₁.inter h₂)

/-- **The boundary of the plumbing is glued from sphere bundles** over `Sⁿ` without the open
plumbing disks. -/
theorem plumbingBoundary_eq_image : plumbingBoundary n k = mk '' boundaryPieces n k := by
  ext z
  obtain ⟨p, rfl⟩ := surjective_mk z
  constructor
  · exact fun h => ⟨p, mk_mem_plumbingBoundary_iff.1 h, rfl⟩
  · rintro ⟨q, hq, h⟩
    rw [← h]
    exact mk_mem_plumbingBoundary_iff.2 hq

theorem isClosed_plumbingBoundary : IsClosed (plumbingBoundary n k) := by
  rw [plumbingBoundary_eq_image]
  exact (isClosed_boundaryPieces.isCompact.image continuous_mk).isClosed

theorem smul_mem_plumbingBoundary (A : orthogonalGroup (Fin n) ℝ) {z : Plumbing n k}
    (hz : z ∈ plumbingBoundary n k) : A • z ∈ plumbingBoundary n k := by
  obtain ⟨p, rfl⟩ := surjective_mk z
  have h := mk_mem_plumbingBoundary_iff.1 hz
  exact mk_mem_plumbingBoundary_iff.2 ⟨(TangentDisk.isUnit_smul_iff A p.2).2 h.1, h.2⟩

end Plumbing

variable (n k) in
/-- **The `O(n)`-space `∂P^{2n}(A_k)`** (Bredon, p. 269). -/
def PlumbingBoundary : Type := ↥(plumbingBoundary n k)

namespace PlumbingBoundary

instance : TopologicalSpace (PlumbingBoundary n k) :=
  inferInstanceAs (TopologicalSpace (plumbingBoundary n k))

instance : T2Space (PlumbingBoundary n k) := inferInstanceAs (T2Space (plumbingBoundary n k))

instance : CompactSpace (PlumbingBoundary n k) :=
  isCompact_iff_compactSpace.1 Plumbing.isClosed_plumbingBoundary.isCompact

/-- The point of the plumbing underlying a point of its boundary. -/
def val (z : PlumbingBoundary n k) : Plumbing n k := Subtype.val (z : plumbingBoundary n k)

theorem val_injective : Function.Injective (val : PlumbingBoundary n k → _) :=
  Subtype.val_injective

theorem continuous_val : Continuous (val : PlumbingBoundary n k → _) := continuous_subtype_val

theorem val_mem (z : PlumbingBoundary n k) : z.val ∈ plumbingBoundary n k :=
  Subtype.prop (z : plumbingBoundary n k)

instance : MulAction (orthogonalGroup (Fin n) ℝ) (PlumbingBoundary n k) where
  smul A z := (⟨A • z.val, Plumbing.smul_mem_plumbingBoundary A z.val_mem⟩ :
    plumbingBoundary n k)
  one_smul z := val_injective (one_smul _ z.val)
  mul_smul A B z := val_injective (mul_smul A B z.val)

@[simp] theorem val_smul (A : orthogonalGroup (Fin n) ℝ) (z : PlumbingBoundary n k) :
    (A • z).val = A • z.val :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (PlumbingBoundary n k) :=
  ⟨(continuous_fst.smul (continuous_val.comp continuous_snd)).subtype_mk _⟩

/-- The point of the boundary of a point of `Plumbing.boundaryPieces`. -/
def mk (p : Plumbing.boundaryPieces n k) : PlumbingBoundary n k :=
  (⟨Plumbing.mk p.1, Plumbing.mk_mem_plumbingBoundary_iff.2 p.2⟩ : plumbingBoundary n k)

@[simp] theorem val_mk (p : Plumbing.boundaryPieces n k) : (mk p).val = Plumbing.mk p.1 := rfl

theorem continuous_mk : Continuous (mk : Plumbing.boundaryPieces n k → PlumbingBoundary n k) :=
  (Plumbing.continuous_mk.comp continuous_subtype_val).subtype_mk _

theorem surjective_mk :
    Function.Surjective (mk : Plumbing.boundaryPieces n k → PlumbingBoundary n k) := fun z => by
  obtain ⟨p, hp⟩ := Plumbing.surjective_mk z.val
  exact ⟨⟨p, Plumbing.mk_mem_plumbingBoundary_iff.1 (hp ▸ z.val_mem)⟩, val_injective hp⟩

/-- **The boundary of the plumbing has the quotient topology** of the disjoint union of the `k`
sphere bundles over `Sⁿ` without the open plumbing disks. -/
theorem isQuotientMap_mk :
    Topology.IsQuotientMap (mk : Plumbing.boundaryPieces n k → PlumbingBoundary n k) := by
  have : CompactSpace (Plumbing.boundaryPieces n k) :=
    isCompact_iff_compactSpace.1 Plumbing.isClosed_boundaryPieces.isCompact
  exact continuous_mk.isClosedMap.isQuotientMap continuous_mk surjective_mk

theorem mk_eq_iff {p q : Plumbing.boundaryPieces n k} :
    mk p = mk q ↔ p = q ∨ PlumbingGlue p.1 q.1 ∨ PlumbingGlue q.1 p.1 := by
  rw [← val_injective.eq_iff, val_mk, val_mk, Plumbing.mk_eq_iff, Subtype.ext_iff]

end PlumbingBoundary

/-! ### The case `k = 1` -/

/-- A unit tangent vector as a point of `E(τ_n)`. -/
def UnitTangentSphere.toDisk (p : UnitTangentSphere n) : TangentDisk n :=
  TangentDisk.mk p.1 ⟨p.2.1, p.2.2.1.le, p.2.2.2⟩

variable (n) in
/-- **The case `k = 1`**: `P^{2n}(A_1)` is `E(τ_n)`, and `∂P^{2n}(A_1)` is the unit tangent sphere
bundle of `Sⁿ` with the action of `O(n)`. -/
def plumbingBoundaryOneEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n)
      (PlumbingBoundary n 1) :=
  have hc : Continuous fun p : UnitTangentSphere n =>
      PlumbingBoundary.mk (n := n) (k := 1) ⟨(0, p.toDisk), p.2.2.1, fun h => by simp at h,
        fun h => by simp at h⟩ :=
    PlumbingBoundary.continuous_mk.comp ((continuous_const.prodMk
      (TangentDisk.continuous_mk continuous_subtype_val _)).subtype_mk _)
  have hb : Function.Bijective fun p : UnitTangentSphere n =>
      PlumbingBoundary.mk (n := n) (k := 1) ⟨(0, p.toDisk), p.2.2.1, fun h => by simp at h,
        fun h => by simp at h⟩ := by
    constructor
    · intro p q h
      rcases PlumbingBoundary.mk_eq_iff.1 h with h | h | h
      · exact Subtype.ext (congrArg (fun t => t.1.2.val) h)
      · exact absurd h.1 (by simp)
      · exact absurd h.1 (by simp)
    · intro z
      obtain ⟨⟨⟨i, e⟩, he⟩, rfl⟩ := PlumbingBoundary.surjective_mk z
      refine ⟨⟨e.val, e.val_mem.1, he.1, e.val_mem.2.2⟩, congrArg PlumbingBoundary.mk ?_⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  { hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) with
    map_smul' := fun _ _ => rfl }

theorem plumbingBoundaryOneEquiv_apply (p : UnitTangentSphere n) :
    (plumbingBoundaryOneEquiv n p).val = Plumbing.mk (0, p.toDisk) :=
  rfl

end TopComb
