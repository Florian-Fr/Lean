module

public import TopComb.Index.BoxComplex
public import TopComb.Index.JoinQuotient
public import TopComb.Index.Use
public import PaperLib.Combinatorics.SimpleGraph.Kneser

@[expose] public section

/-!
# Box complexes of joins of graphs

For finite graphs `G` on `V` and `H` on `W`, the join `G * H` (`SimpleGraph.completeJoin`: the
disjoint union with all edges between `V` and `W` added) has the box complex
`B₀(G * H) = B₀(G) * B₀(H)`: Proposition 7.3 of F. Daneshpajouh, F. Meunier, *Box complexes:
at the crossroad of graph theory and topology*, arXiv:2307.00299. A point of `B₀(G * H)` (a point
of the flag complex of signed vertices, `TopComb.FlagComplex.points`) splits into its signed
vertices of `G` and of `H`, and `joinPoint G H (x, y, t)` puts the weights `(1 - t) x` on the first
and `t y` on the second.

* `TopComb.BoxComplex.joinPoint`: the continuous, equivariant interpolation map
  `B₀(G) × B₀(H) × [0, 1] → B₀(G * H)`.
* `TopComb.BoxComplex.isQuotientMap_joinPoint`, `TopComb.BoxComplex.joinPoint_eq_iff`: for
  nonempty `V` and `W` it is a quotient map whose fibers are those of the topological join, so
  `B₀(G * H)` is the join `B₀(G) * B₀(H)`.
* `TopComb.BoxComplex.indexLE_completeJoin`, `TopComb.BoxComplex.coindexGE_completeJoin`: odd
  maps `B₀(G) → S^d` and `B₀(H) → S^e` give an odd map `B₀(G * H) → S^{d+e+1}`, and odd maps
  from spheres join likewise (the join inequalities of J. Matoušek, *Using the Borsuk–Ulam
  Theorem*: Proposition 5.3.2(iii) for the index and Exercise 5.3.8(a) for the coindex, through
  `TopComb.indexLE_of_joinQuotient` and `TopComb.coindexGE_of_joinMap`).
* `TopComb.BoxComplex.ind_completeJoin_le`, `TopComb.BoxComplex.le_coind_completeJoin`: the
  numerical forms `ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1` and
  `coind B₀(G) + coind B₀(H) + 1 ≤ coind B₀(G * H)`, for nonempty `V` and `W`.
-/

noncomputable section

open Set Topology

namespace TopComb

open Signed SphereJoin

namespace FlagComplex

variable {L : Type*} [Fintype L] (D : Data L)

/-- The realization of a flag complex is closed in `L → ℝ`. -/
theorem isClosed_points : IsClosed (points D) := by
  have hs : IsClosed (simplex L) := by
    have : simplex L = (⋂ l, {p : L → ℝ | 0 ≤ p l}) ∩ {p | ∑ j, p j = 1} := by
      ext p
      simp [simplex]
    rw [this]
    exact (isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)).inter
      (isClosed_eq (continuous_finsetSum _ fun l _ => continuous_apply l) continuous_const)
  have hR : IsClosed {p : L → ℝ | ∀ i j, p i ≠ 0 → p j ≠ 0 → D.R i j} := by
    have : {p : L → ℝ | ∀ i j, p i ≠ 0 → p j ≠ 0 → D.R i j} =
        ⋂ i, ⋂ j, {p : L → ℝ | p i = 0 ∨ p j = 0 ∨ D.R i j} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall₂_congr fun i j => ?_
      tauto
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases h : D.R i j
    · simp [h]
    · simp only [h, or_false]
      rw [Set.ofPred_or]
      exact (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)
  exact hs.inter hR

/-- The realization of a flag complex is compact. -/
instance compactSpace_points : CompactSpace (points D) := by
  refine isCompact_iff_compactSpace.mp ((isCompact_univ_pi fun _ => isCompact_Icc
    (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_points D) fun p hp => ?_)
  exact fun l _ => ⟨hp.1.1 l, coord_le_one hp.1 l⟩

end FlagComplex

namespace BoxComplex

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

/-- The signed vertices of `G` among those of `G * H`. -/
def embL : Label V → Label (V ⊕ W)
  | .inl v => .inl (.inl v)
  | .inr v => .inr (.inl v)

/-- The signed vertices of `H` among those of `G * H`. -/
def embR : Label W → Label (V ⊕ W)
  | .inl w => .inl (.inr w)
  | .inr w => .inr (.inr w)

omit [Fintype V] [Fintype W] in
theorem label_cases (l : Label (V ⊕ W)) : (∃ a, l = embL a) ∨ ∃ b, l = embR b := by
  rcases l with (v | w) | (v | w)
  exacts [Or.inl ⟨.inl v, rfl⟩, Or.inr ⟨.inl w, rfl⟩, Or.inl ⟨.inr v, rfl⟩, Or.inr ⟨.inr w, rfl⟩]

theorem sum_label (f : Label (V ⊕ W) → ℝ) :
    ∑ l, f l = ∑ a, f (embL a) + ∑ b, f (embR b) := by
  simp only [Fintype.sum_sum_type, embL, embR]
  ring

omit [Fintype V] [Fintype W] in
theorem compatible_embL (a a' : Label V) :
    compatible (G.completeJoin H) (embL a) (embL a') ↔ compatible G a a' := by
  rcases a with a | a <;> rcases a' with a' | a' <;> rfl

omit [Fintype V] [Fintype W] in
theorem compatible_embR (b b' : Label W) :
    compatible (G.completeJoin H) (embR b) (embR b') ↔ compatible H b b' := by
  rcases b with b | b <;> rcases b' with b' | b' <;> rfl

omit [Fintype V] [Fintype W] in
theorem compatible_embL_embR (a : Label V) (b : Label W) :
    compatible (G.completeJoin H) (embL a) (embR b) := by
  rcases a with a | a <;> rcases b with b | b <;> trivial

omit [Fintype V] [Fintype W] in
theorem compatible_embR_embL (b : Label W) (a : Label V) :
    compatible (G.completeJoin H) (embR b) (embL a) := by
  rcases a with a | a <;> rcases b with b | b <;> trivial

/-- The coordinates of the join point: `(1 - t) p` on the signed vertices of `G`, `t q` on those
of `H`. -/
def joinFun (p : Label V → ℝ) (q : Label W → ℝ) (t : ℝ) : Label (V ⊕ W) → ℝ
  | .inl (.inl v) => (1 - t) * p (.inl v)
  | .inr (.inl v) => (1 - t) * p (.inr v)
  | .inl (.inr w) => t * q (.inl w)
  | .inr (.inr w) => t * q (.inr w)

omit [Fintype V] [Fintype W] in
@[simp] theorem joinFun_embL (p : Label V → ℝ) (q : Label W → ℝ) (t : ℝ) (a : Label V) :
    joinFun p q t (embL a) = (1 - t) * p a := by
  rcases a with a | a <;> rfl

omit [Fintype V] [Fintype W] in
@[simp] theorem joinFun_embR (p : Label V → ℝ) (q : Label W → ℝ) (t : ℝ) (b : Label W) :
    joinFun p q t (embR b) = t * q b := by
  rcases b with b | b <;> rfl

theorem joinFun_mem {p : Label V → ℝ} (hp : p ∈ FlagComplex.points (graph G))
    {q : Label W → ℝ} (hq : q ∈ FlagComplex.points (graph H)) (t : Interval) :
    joinFun p q t ∈ FlagComplex.points (graph (G.completeJoin H)) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine ⟨⟨fun l => ?_, ?_⟩, fun l l' hl hl' => ?_⟩
  · rcases label_cases l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simpa using mul_nonneg ht1 (hp.1.1 a)
    · simpa using mul_nonneg ht0 (hq.1.1 b)
  · rw [sum_label]
    simp only [joinFun_embL, joinFun_embR, ← Finset.mul_sum, hp.1.2, hq.1.2]
    ring
  · change compatible _ l l'
    rcases label_cases l with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases label_cases l' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · simp only [joinFun_embL] at hl hl'
      exact (compatible_embL G H a a').mpr
        (hp.2 a a' (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hl'))
    · exact compatible_embL_embR G H a b'
    · exact compatible_embR_embL G H b a'
    · simp only [joinFun_embR] at hl hl'
      exact (compatible_embR G H b b').mpr
        (hq.2 b b' (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hl'))

/-- **The interpolation map** `B₀(G) × B₀(H) × [0, 1] → B₀(G * H)`, `(x, y, t) ↦ (1 - t) x + t y`
in the coordinates of the signed vertices. -/
def joinPoint :
    C(FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval,
      FlagComplex.points (graph (G.completeJoin H))) where
  toFun z := ⟨joinFun z.1.val z.2.1.val z.2.2, joinFun_mem G H z.1.2 z.2.1.2 z.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
    have hx (l : Label V) : Continuous fun z : FlagComplex.points (graph G) ×
        FlagComplex.points (graph H) × Interval => z.1.val l :=
      (continuous_apply l).comp (continuous_subtype_val.comp continuous_fst)
    have hy (l : Label W) : Continuous fun z : FlagComplex.points (graph G) ×
        FlagComplex.points (graph H) × Interval => z.2.1.val l :=
      (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd.fst)
    have ht : Continuous fun z : FlagComplex.points (graph G) ×
        FlagComplex.points (graph H) × Interval => (z.2.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd.snd
    rcases l with (v | w) | (v | w)
    · exact (continuous_const.sub ht).mul (hx _)
    · exact ht.mul (hy _)
    · exact (continuous_const.sub ht).mul (hx _)
    · exact ht.mul (hy _)

@[simp] theorem joinPoint_apply_embL
    (z : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval) (a : Label V) :
    (joinPoint G H z).val (embL a) = (1 - (z.2.2 : ℝ)) * z.1.val a :=
  joinFun_embL _ _ _ a

@[simp] theorem joinPoint_apply_embR
    (z : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval) (b : Label W) :
    (joinPoint G H z).val (embR b) = (z.2.2 : ℝ) * z.2.1.val b :=
  joinFun_embR _ _ _ b

/-- The interpolation map is equivariant for the involutions of the box complexes. -/
theorem joinPoint_flip
    (z : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval) :
    joinPoint G H (involution G z.1, involution H z.2.1, z.2.2) =
      involution (G.completeJoin H) (joinPoint G H z) := by
  apply Subtype.ext
  funext l
  rcases l with (v | w) | (v | w) <;> rfl

theorem joinPoint_zero (x : FlagComplex.points (graph G)) (y y' : FlagComplex.points (graph H))
    (t : Interval) (ht : (t : ℝ) = 0) : joinPoint G H (x, y, t) = joinPoint G H (x, y', t) := by
  apply Subtype.ext
  funext l
  rcases label_cases l with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp [ht]

theorem joinPoint_one (x x' : FlagComplex.points (graph G)) (y : FlagComplex.points (graph H))
    (t : Interval) (ht : (t : ℝ) = 1) : joinPoint G H (x, y, t) = joinPoint G H (x', y, t) := by
  apply Subtype.ext
  funext l
  rcases label_cases l with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp [ht]

/-- The weight of the signed vertices of `H` in `joinPoint G H (x, y, t)` is `t`. -/
theorem sum_joinPoint_embR
    (z : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval) :
    ∑ b, (joinPoint G H z).val (embR b) = z.2.2 := by
  simp only [joinPoint_apply_embR, ← Finset.mul_sum, z.2.1.2.1.2, mul_one]

/-- **The fibers of the interpolation map** are those of the topological join: equal images have
equal parameters `t`, equal first points unless `t = 1`, and equal second points unless `t = 0`. -/
theorem joinPoint_fibers
    (z z' : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval)
    (h : joinPoint G H z = joinPoint G H z') :
    (z.2.2 : ℝ) = z'.2.2 ∧ ((z.2.2 : ℝ) < 1 → z.1 = z'.1) ∧ (0 < (z.2.2 : ℝ) → z.2.1 = z'.2.1) := by
  have ht : (z.2.2 : ℝ) = z'.2.2 := by
    rw [← sum_joinPoint_embR G H z, ← sum_joinPoint_embR G H z', h]
  refine ⟨ht, fun h1 => Subtype.ext (funext fun a => ?_),
    fun h0 => Subtype.ext (funext fun b => ?_)⟩
  · have := congrArg (fun p => p.val (embL a)) h
    simp only [joinPoint_apply_embL, ← ht] at this
    exact mul_left_cancel₀ (sub_ne_zero.mpr h1.ne') this
  · have := congrArg (fun p => p.val (embR b)) h
    simp only [joinPoint_apply_embR, ← ht] at this
    exact mul_left_cancel₀ h0.ne' this

/-- A vertex of the box complex: the point with weight `1` on the signed vertex `.inl v`. -/
def vertexPoint {U : Type*} [Fintype U] [DecidableEq U] (K : SimpleGraph U) (v : U) :
    FlagComplex.points (graph K) :=
  ⟨Pi.single (.inl v) 1, ⟨fun l => by by_cases h : l = .inl v <;> simp [h], by simp⟩,
    fun i j hi hj => by
      have hi' : i = .inl v := by by_contra h; simp [h] at hi
      have hj' : j = .inl v := by by_contra h; simp [h] at hj
      subst hi' hj'
      trivial⟩

/-- The part of a point of `B₀(G * H)` on the signed vertices of `G`, normalized; a vertex if it
has no weight there. -/
theorem exists_left [Nonempty V] (z : FlagComplex.points (graph (G.completeJoin H))) :
    ∃ x : FlagComplex.points (graph G), ∀ a,
      (∑ a', z.val (embL a')) * x.val a = z.val (embL a) := by
  classical
  set m := ∑ a', z.val (embL a')
  have hnn (l : Label (V ⊕ W)) : 0 ≤ z.val l := z.2.1.1 l
  have h0 : 0 ≤ m := Finset.sum_nonneg fun a' (_ : a' ∈ Finset.univ) => hnn (embL a')
  rcases h0.eq_or_lt with hm | hm
  · refine ⟨vertexPoint G (Classical.arbitrary V), fun a => ?_⟩
    rw [← hm, zero_mul, eq_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hnn (embL a')).mp hm.symm a
      (Finset.mem_univ a)
  · refine ⟨⟨fun a => m⁻¹ * z.val (embL a), ⟨fun a => mul_nonneg (inv_nonneg.mpr hm.le) (hnn _),
      by rw [← Finset.mul_sum, inv_mul_cancel₀ hm.ne']⟩, fun a a' ha ha' => ?_⟩, fun a => ?_⟩
    · exact (compatible_embL G H a a').mp
        (z.2.2 _ _ (right_ne_zero_of_mul ha) (right_ne_zero_of_mul ha'))
    · change m * (m⁻¹ * z.val (embL a)) = z.val (embL a)
      rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-- The part of a point of `B₀(G * H)` on the signed vertices of `H`, normalized. -/
theorem exists_right [Nonempty W] (z : FlagComplex.points (graph (G.completeJoin H))) :
    ∃ y : FlagComplex.points (graph H), ∀ b,
      (∑ b', z.val (embR b')) * y.val b = z.val (embR b) := by
  classical
  set m := ∑ b', z.val (embR b')
  have hnn (l : Label (V ⊕ W)) : 0 ≤ z.val l := z.2.1.1 l
  have h0 : 0 ≤ m := Finset.sum_nonneg fun b' (_ : b' ∈ Finset.univ) => hnn (embR b')
  rcases h0.eq_or_lt with hm | hm
  · refine ⟨vertexPoint H (Classical.arbitrary W), fun b => ?_⟩
    rw [← hm, zero_mul, eq_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hnn (embR b')).mp hm.symm b
      (Finset.mem_univ b)
  · refine ⟨⟨fun b => m⁻¹ * z.val (embR b), ⟨fun b => mul_nonneg (inv_nonneg.mpr hm.le) (hnn _),
      by rw [← Finset.mul_sum, inv_mul_cancel₀ hm.ne']⟩, fun b b' hb hb' => ?_⟩, fun b => ?_⟩
    · exact (compatible_embR G H b b').mp
        (z.2.2 _ _ (right_ne_zero_of_mul hb) (right_ne_zero_of_mul hb'))
    · change m * (m⁻¹ * z.val (embR b)) = z.val (embR b)
      rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]

/-- For nonempty `V` and `W` every point of `B₀(G * H)` is a join point. -/
theorem joinPoint_surjective [Nonempty V] [Nonempty W] : Function.Surjective (joinPoint G H) := by
  intro z
  obtain ⟨x, hx⟩ := exists_left G H z
  obtain ⟨y, hy⟩ := exists_right G H z
  have hnn (l : Label (V ⊕ W)) : 0 ≤ z.val l := z.2.1.1 l
  have hsum := z.2.1.2
  rw [sum_label] at hsum
  have hL : 0 ≤ ∑ a, z.val (embL a) :=
    Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hnn (embL a)
  have hR : 0 ≤ ∑ b, z.val (embR b) :=
    Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hnn (embR b)
  let t : Interval := ⟨∑ b, z.val (embR b), hR, by linarith⟩
  refine ⟨(x, y, t), Subtype.ext (funext fun l => ?_)⟩
  rcases label_cases l with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [joinPoint_apply_embL, ← hx a]
    congr 1
    change 1 - ∑ b, z.val (embR b) = _
    linarith
  · rw [joinPoint_apply_embR, ← hy b]

/-- **`B₀(G * H)` is the join of `B₀(G)` and `B₀(H)`**: for nonempty `V` and `W` the
interpolation map is a quotient map (Proposition 7.3 of arXiv:2307.00299). -/
theorem isQuotientMap_joinPoint [Nonempty V] [Nonempty W] : IsQuotientMap (joinPoint G H) :=
  (joinPoint G H).continuous.isClosedMap.isQuotientMap (joinPoint G H).continuous
    (joinPoint_surjective G H)

/-- **The join relation**: two parameters have the same join point exactly when they agree up to
the identifications of the topological join. -/
theorem joinPoint_eq_iff
    (z z' : FlagComplex.points (graph G) × FlagComplex.points (graph H) × Interval) :
    joinPoint G H z = joinPoint G H z' ↔
      (z.2.2 : ℝ) = z'.2.2 ∧ ((z.2.2 : ℝ) < 1 → z.1 = z'.1) ∧
        (0 < (z.2.2 : ℝ) → z.2.1 = z'.2.1) := by
  refine ⟨joinPoint_fibers G H z z', fun ⟨ht, hx, hy⟩ => ?_⟩
  obtain ⟨x, y, t⟩ := z
  obtain ⟨x', y', t'⟩ := z'
  simp only at ht hx hy
  obtain rfl : t = t' := Subtype.ext ht
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [hx (by rw [← h0]; norm_num)]
    exact joinPoint_zero G H x' y y' t h0.symm
  rcases lt_or_eq_of_le t.2.2 with h1 | h1
  · rw [hx h1, hy h0]
  · rw [hy h0]
    exact joinPoint_one G H x x' y' t h1

/-- **The index of the box complex of a join**: odd maps `B₀(G) → S^d` and `B₀(H) → S^e` give an
odd map `B₀(G * H) → S^{d+e+1}`, for nonempty `V` and `W`. -/
theorem indexLE_completeJoin [Nonempty V] [Nonempty W] {d e : ℕ}
    (hG : IndexLE (involution G) d) (hH : IndexLE (involution H) e) :
    IndexLE (involution (G.completeJoin H)) (d + e + 1) :=
  indexLE_of_joinQuotient (joinPoint G H) (isQuotientMap_joinPoint G H) (joinPoint_flip G H)
    (joinPoint_fibers G H) hG hH

/-- **The coindex of the box complex of a join**: odd maps `S^d → B₀(G)` and `S^e → B₀(H)` give
an odd map `S^{d+e+1} → B₀(G * H)`. -/
theorem coindexGE_completeJoin {d e : ℕ}
    (hG : CoindexGE (involution G) d) (hH : CoindexGE (involution H) e) :
    CoindexGE (involution (G.completeJoin H)) (d + e + 1) :=
  coindexGE_of_joinMap (joinPoint G H) (joinPoint_flip G H) (joinPoint_zero G H)
    (joinPoint_one G H) hG hH

/-! ### The numerical forms -/

/-- Natural upper bounds for `a` and `b` that give `c ≤ m + n + 1` give `c ≤ a + b + 1`, when
neither `a` nor `b` is `⊥`. -/
theorem le_add_add_one_of_nat_bounds {a b c : WithBot ℕ∞} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : ∀ m n : ℕ, a ≤ m → b ≤ n → c ≤ (m + n + 1 : ℕ)) : c ≤ a + b + 1 := by
  cases a using WithBot.recBotCoe with
  | bot => exact absurd rfl ha
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => exact absurd rfl hb
    | coe b =>
      induction a using ENat.recTopCoe with
      | top =>
        rw [← WithBot.coe_add, ← WithBot.coe_one, ← WithBot.coe_add, top_add, top_add]
        exact le_top
      | coe m =>
        induction b using ENat.recTopCoe with
        | top =>
          rw [← WithBot.coe_add, ← WithBot.coe_one, ← WithBot.coe_add, add_top, top_add]
          exact le_top
        | coe n => simpa using h m n le_rfl le_rfl

/-- Natural lower bounds `m ≤ a`, `n ≤ b` that give `m + n + 1 ≤ c` give `a + b + 1 ≤ c`, when
neither `a` nor `b` is `⊥`. -/
theorem add_add_one_le_of_nat_bounds {a b c : WithBot ℕ∞} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : ∀ m n : ℕ, (m : WithBot ℕ∞) ≤ a → (n : WithBot ℕ∞) ≤ b →
      ((m + n + 1 : ℕ) : WithBot ℕ∞) ≤ c) :
    a + b + 1 ≤ c := by
  cases a using WithBot.recBotCoe with
  | bot => exact absurd rfl ha
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => exact absurd rfl hb
    | coe b =>
      refine Z2.le_of_forall_natCast_le fun N hN => ?_
      induction a using ENat.recTopCoe with
      | top =>
        refine le_trans ?_ (h N 0 (by simp) (by exact_mod_cast (zero_le : 0 ≤ b)))
        exact_mod_cast Nat.le_add_right N 1
      | coe m =>
        induction b using ENat.recTopCoe with
        | top =>
          refine le_trans ?_ (h 0 N (by exact_mod_cast (zero_le : 0 ≤ m)) (by simp))
          exact_mod_cast (by omega : N ≤ 0 + N + 1)
        | coe n =>
          refine le_trans ?_ (h m n le_rfl le_rfl)
          have : (N : WithBot ℕ∞) ≤ ((m + n + 1 : ℕ) : WithBot ℕ∞) := by simpa using hN
          exact this

/-- **`ind B₀(G * H) ≤ ind B₀(G) + ind B₀(H) + 1`** for nonempty `V` and `W`. -/
theorem ind_completeJoin_le [Nonempty V] [Nonempty W] :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    letI := Z2.ofInvolution (involution H) (involution_involutive H)
    letI := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
    Z2.ind (FlagComplex.points (graph (G.completeJoin H))) ≤
      Z2.ind (FlagComplex.points (graph G)) + Z2.ind (FlagComplex.points (graph H)) + 1 := by
  classical
  let _ := Z2.ofInvolution (involution G) (involution_involutive G)
  let _ := Z2.ofInvolution (involution H) (involution_involutive H)
  let _ := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
  refine le_add_add_one_of_nat_bounds
    (fun h => (Z2.ind_eq_bot_iff.mp h).false (vertexPoint G (Classical.arbitrary V)))
    (fun h => (Z2.ind_eq_bot_iff.mp h).false (vertexPoint H (Classical.arbitrary W)))
    fun m n hm hn => ?_
  have hG := (Z2.indexLE_ofInvolution_iff (involution_involutive _)).mp (Z2.ind_le_iff.mp hm)
  have hH := (Z2.indexLE_ofInvolution_iff (involution_involutive _)).mp (Z2.ind_le_iff.mp hn)
  exact Z2.ind_le_iff.mpr ((Z2.indexLE_ofInvolution_iff (involution_involutive _)).mpr
    (indexLE_completeJoin G H hG hH))

/-- **`coind B₀(G) + coind B₀(H) + 1 ≤ coind B₀(G * H)`** for nonempty `V` and `W`. -/
theorem le_coind_completeJoin [Nonempty V] [Nonempty W] :
    letI := Z2.ofInvolution (involution G) (involution_involutive G)
    letI := Z2.ofInvolution (involution H) (involution_involutive H)
    letI := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
    Z2.coind (FlagComplex.points (graph G)) + Z2.coind (FlagComplex.points (graph H)) + 1 ≤
      Z2.coind (FlagComplex.points (graph (G.completeJoin H))) := by
  classical
  let _ := Z2.ofInvolution (involution G) (involution_involutive G)
  let _ := Z2.ofInvolution (involution H) (involution_involutive H)
  let _ := Z2.ofInvolution (involution (G.completeJoin H)) (involution_involutive _)
  have : ContinuousConstSMul ℤˣ (FlagComplex.points (graph G)) :=
    Z2.continuousConstSMul_ofInvolution (involution_involutive G) (continuous_involution G)
  have : ContinuousConstSMul ℤˣ (FlagComplex.points (graph H)) :=
    Z2.continuousConstSMul_ofInvolution (involution_involutive H) (continuous_involution H)
  have : ContinuousConstSMul ℤˣ (FlagComplex.points (graph (G.completeJoin H))) :=
    Z2.continuousConstSMul_ofInvolution (involution_involutive _) (continuous_involution _)
  refine add_add_one_le_of_nat_bounds
    (fun h => (Z2.coind_eq_bot_iff.mp h).false (vertexPoint G (Classical.arbitrary V)))
    (fun h => (Z2.coind_eq_bot_iff.mp h).false (vertexPoint H (Classical.arbitrary W)))
    fun m n hm hn => ?_
  have hG := (Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mp
    (Z2.le_coind_iff.mp hm)
  have hH := (Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mp
    (Z2.le_coind_iff.mp hn)
  exact Z2.le_coind_iff.mpr ((Z2.coindexGE_ofInvolution_iff (involution_involutive _)).mpr
    (coindexGE_completeJoin G H hG hH))

end BoxComplex

end TopComb
