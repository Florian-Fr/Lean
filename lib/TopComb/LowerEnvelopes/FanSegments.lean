module

public import TopComb.DavenportSchinzel.FanWordOperations
public import TopComb.LowerEnvelopes.Segments

/-!
# Segments that are arranged in fans

A fan word describes the lower envelope of segments that are arranged in fans: the segments of a
fan have the same left end, and the token `start F` of the word stands for the left end of the fan
`F`. Here it is made precise that a family of segments realizes a fan word. The segment `(F, i)` is
given by its left end, its slope and the first coordinate of its right end. To every token of the
word belongs a point, and these points increase. At the point of a token the segments that contain
the point of the token according to the word have the same value, and all other segments that are
defined there have larger values. The slopes are positive, and they increase in each fan at least
by a given factor `r`.

The words that are realized by segments are read along the lower envelope of these segments. In
order to see this, the points of the left ends of the fans are moved to the right by a small amount.

For the operations on fan words, segments that depend on a small number `δ > 0` are used. If a
condition is satisfied for `δ → 0` in the strict sense, then it holds for all sufficiently small
`δ`. Since the conditions are finitely many, it suffices to check them one by one.

## Main definitions

* `TopComb.LowerEnvelopes.FanSegment`: a segment, given by the left end, the slope and the first
  coordinate of the right end.
* `TopComb.LowerEnvelopes.IsFanWitness`: the condition for the point of a token.
* `TopComb.LowerEnvelopes.IsFanRealization r f m S L`: the segments `S (F, i)` with `F < f` and
  `i < m` realize the word that is given with its points by the list `L`.
* `TopComb.LowerEnvelopes.IsRealizable f m W`: for every `r` there is a realization of the word `W`.

## Main results

* `TopComb.LowerEnvelopes.IsFanRealization.length_le_maxSegmentPieces`: a fan word with a
  realization by `f` fans of `m` segments has length at most `σ(f m)`.
* `TopComb.LowerEnvelopes.exists_isFanRealization_of_eventually`: realizations by segments that
  depend on a small number.
* `TopComb.LowerEnvelopes.isRealizable_singleFan`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.2.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel TopComb.DavenportSchinzel.FanToken

namespace TopComb.LowerEnvelopes

/-! ### Segments and realizations -/

/-- A segment that is not vertical, given by the first coordinates of its ends, the slope and the
second coordinate of the left end. -/
structure FanSegment where
  /-- The first coordinate of the left end. -/
  left : ℝ
  /-- The first coordinate of the right end. -/
  right : ℝ
  /-- The slope. -/
  slope : ℝ
  /-- The second coordinate of the left end. -/
  height : ℝ

/-- The affine function whose graph contains the segment. -/
def FanSegment.eval (S : FanSegment) (x : ℝ) : ℝ := S.height + S.slope * (x - S.left)

/-- The segment as an element of `PlaneSegment`. -/
def FanSegment.toPlaneSegment (S : FanSegment) (h : S.left < S.right) : PlaneSegment where
  left := S.left
  right := S.right
  slope := S.slope
  intercept := S.height - S.slope * S.left
  left_lt_right := h

theorem FanSegment.eval_toPlaneSegment (S : FanSegment) (h : S.left < S.right) (x : ℝ) :
    (S.toPlaneSegment h).eval x = S.eval x := by
  simp only [toPlaneSegment, PlaneSegment.eval, eval]
  ring

/-- **The condition for the point `x` of a token `t`**: the segments that contain the point of the
token have the value `y` at `x`, and the other segments that are defined at `x` have larger values
there. -/
def IsFanWitness (f m : ℕ) (S : ℕ × ℕ → FanSegment) (t : FanToken) (x y : ℝ) : Prop :=
  ∀ z : ℕ × ℕ, z.1 < f → z.2 < m →
    (Hits z t → (S z).left ≤ x ∧ x ≤ (S z).right ∧ (S z).eval x = y) ∧
    (¬ Hits z t → (S z).left ≤ x → x ≤ (S z).right → y < (S z).eval x)

/-- **The realization of a fan word by segments.** The list `L` contains the tokens of the word with
their points. The slopes are positive and increase in every fan at least by the factor `r`. -/
structure IsFanRealization (r : ℝ) (f m : ℕ) (S : ℕ × ℕ → FanSegment) (L : List (FanToken × ℝ)) :
    Prop where
  /-- The segments are not points. -/
  left_lt_right : ∀ z : ℕ × ℕ, z.1 < f → z.2 < m → (S z).left < (S z).right
  /-- The slopes are positive. -/
  slope_pos : ∀ z : ℕ × ℕ, z.1 < f → z.2 < m → 0 < (S z).slope
  /-- The slopes increase in every fan at least by the factor `r`. -/
  mul_slope_le : ∀ F i j, F < f → i < j → j < m → r * (S (F, i)).slope ≤ (S (F, j)).slope
  /-- The points increase. -/
  pairwise : L.Pairwise fun p q => p.2 < q.2
  /-- The condition for the points. -/
  exists_isFanWitness : ∀ q ∈ L, ∃ y, IsFanWitness f m S q.1 q.2 y
  /-- The point of the token `start F` is the left end of the segments of the fan. -/
  left_eq : ∀ q ∈ L, ∀ F i, i < m → q.1 = start F → (S (F, i)).left = q.2

/-- The word `W` is realized by `f` fans of `m` segments for every factor `r`. -/
def IsRealizable (f m : ℕ) (W : List FanToken) : Prop :=
  ∀ r : ℝ, ∃ S L, L.map Prod.fst = W ∧ IsFanRealization r f m S L

variable {r : ℝ} {f m F i : ℕ} {S : ℕ × ℕ → FanSegment} {L : List (FanToken × ℝ)}
  {p q : FanToken × ℝ}

namespace IsFanRealization

theorem eq_of_snd_eq (h : IsFanRealization r f m S L) (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p.2 = q.2) : p = q := by
  by_contra hne
  have h1 : L.Pairwise fun p q => p.2 ≠ q.2 := h.pairwise.imp fun h => ne_of_lt h
  have : Std.Symm fun p q : FanToken × ℝ => p.2 ≠ q.2 := ⟨fun _ _ h => h.symm⟩
  exact h1.forall hp hq hne hpq

theorem exists_start (h : IsFanWord f m (L.map Prod.fst)) (hF : F < f) : ∃ x, (start F, x) ∈ L := by
  obtain ⟨⟨t, x⟩, hq, rfl⟩ := mem_map.1 ((h.start_mem_iff F).2 hF)
  exact ⟨x, hq⟩

theorem left_eq_left (h : IsFanRealization r f m S L) (hL : IsFanWord f m (L.map Prod.fst))
    (hF : F < f) (hi : i < m) : (S (F, i)).left = (S (F, 0)).left := by
  obtain ⟨x, hx⟩ := exists_start hL hF
  rw [h.left_eq _ hx F i hi rfl, h.left_eq _ hx F 0 (by omega) rfl]

theorem height_eq_height (h : IsFanRealization r f m S L) (hL : IsFanWord f m (L.map Prod.fst))
    (hF : F < f) (hi : i < m) : (S (F, i)).height = (S (F, 0)).height := by
  obtain ⟨x, hx⟩ := exists_start hL hF
  obtain ⟨y, hy⟩ := h.exists_isFanWitness _ hx
  have h1 := ((hy (F, i) hF hi).1 rfl).2.2
  have h2 := ((hy (F, 0) hF (by omega)).1 rfl).2.2
  rw [FanSegment.eval, h.left_eq _ hx F i hi rfl, sub_self, mul_zero, add_zero] at h1
  rw [FanSegment.eval, h.left_eq _ hx F 0 (by omega) rfl, sub_self, mul_zero, add_zero] at h2
  rw [h1, h2]

/-- Different fans have left ends with different first coordinates. -/
theorem left_injective (h : IsFanRealization r f m S L) (hL : IsFanWord f m (L.map Prod.fst))
    (hm : 1 ≤ m) {G : ℕ} (hF : F < f) (hG : G < f) (hFG : (S (F, 0)).left = (S (G, 0)).left) :
    F = G := by
  obtain ⟨x, hx⟩ := exists_start hL hF
  obtain ⟨y, hy⟩ := exists_start hL hG
  rw [h.left_eq _ hx F 0 hm rfl, h.left_eq _ hy G 0 hm rfl] at hFG
  have := h.eq_of_snd_eq hx hy hFG
  exact start.inj (congrArg Prod.fst this)

/-- The left ends of the fans are numbered from left to right. -/
theorem left_lt_left (h : IsFanRealization r f m S L) (hL : IsFanWord f m (L.map Prod.fst))
    (hm : 1 ≤ m) {G : ℕ} (hFG : F < G) (hG : G < f) : (S (F, 0)).left < (S (G, 0)).left := by
  obtain ⟨x, hx⟩ := exists_start hL (hFG.trans hG)
  obtain ⟨y, hy⟩ := exists_start hL hG
  have h1 : L.Pairwise fun p q =>
      (p.2 < q.2 → Precedes p.1 q.1) ∧ (q.2 < p.2 → Precedes q.1 p.1) :=
    (h.pairwise.and (pairwise_map.1 hL.pairwise)).imp fun h =>
      ⟨fun _ => h.2, fun h1 => absurd h.1 h1.not_gt⟩
  have : Std.Symm fun p q : FanToken × ℝ =>
      (p.2 < q.2 → Precedes p.1 q.1) ∧ (q.2 < p.2 → Precedes q.1 p.1) := ⟨fun _ _ h => h.symm⟩
  have h2 := h1.forall hx hy fun h3 => hFG.ne (start.inj (congrArg Prod.fst h3))
  refine lt_of_le_of_ne (not_lt.1 fun h3 => ?_) fun h3 => hFG.ne
    (h.left_injective hL hm (hFG.trans hG) hG h3)
  rw [h.left_eq _ hx F 0 hm rfl, h.left_eq _ hy G 0 hm rfl] at h3
  exact hFG.not_gt (h2.2 h3)

/-- The point of a letter is not the left end of a fan. -/
theorem ne_left (h : IsFanRealization r f m S L) (hL : IsFanWord f m (L.map Prod.fst))
    (hm : 1 ≤ m) (hq : q ∈ L) (hF : F < f) (hqF : q.1 ≠ start F) : q.2 ≠ (S (F, 0)).left := by
  obtain ⟨x, hx⟩ := exists_start hL hF
  rw [h.left_eq _ hx F 0 hm rfl]
  exact fun h1 => hqF (congrArg Prod.fst (h.eq_of_snd_eq hq hx h1))

end IsFanRealization

/-! ### Conditions for small numbers -/

theorem eventually_lt_of_continuous {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (h0 : g 0 < h 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g δ < h δ :=
  ((hg.tendsto 0).eventually_lt (hh.tendsto 0) h0).filter_mono nhdsWithin_le_nhds

/-- If a segment depends continuously on `δ`, and a point is below the segment or not in its
domain for `δ = 0`, then this holds for all small `δ > 0`. -/
theorem eventually_lt_eval {T : ℝ → FanSegment} {x y : ℝ → ℝ}
    (h1 : Continuous fun δ => (T δ).left) (h2 : Continuous fun δ => (T δ).right)
    (h3 : Continuous fun δ => (T δ).slope) (h4 : Continuous fun δ => (T δ).height)
    (hx : Continuous x) (hy : Continuous y)
    (h : (T 0).left ≤ x 0 → x 0 ≤ (T 0).right → y 0 < (T 0).eval (x 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (T δ).left ≤ x δ → x δ ≤ (T δ).right → y δ < (T δ).eval (x δ) := by
  by_cases h5 : (T 0).left ≤ x 0
  · by_cases h6 : x 0 ≤ (T 0).right
    · refine (eventually_lt_of_continuous (h := fun δ => (T δ).eval (x δ)) hy ?_ (h h5 h6)).mono
        fun _ h _ _ => h
      exact h4.add (h3.mul (hx.sub h1))
    · exact (eventually_lt_of_continuous h2 hx (not_le.1 h6)).mono
        fun _ h _ h' => absurd h' (not_le.2 h)
  · exact (eventually_lt_of_continuous hx h1 (not_le.1 h5)).mono
      fun _ h h' => absurd h' (not_le.2 h)

private theorem eventually_forall_lt {l : Filter ℝ} {n : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ i < n, ∀ᶠ δ in l, P i δ) : ∀ᶠ δ in l, ∀ i < n, P i δ :=
  (eventually_all_finite (Set.finite_Iio n)).2 h

private theorem eventually_forall_mem {α : Type*} {l : Filter ℝ} {L : List α} {P : α → ℝ → Prop}
    (h : ∀ q ∈ L, ∀ᶠ δ in l, P q δ) : ∀ᶠ δ in l, ∀ q ∈ L, P q δ :=
  (eventually_all_finite (List.finite_toSet L)).2 h

/-- **Realizations by segments that depend on a small number `δ`.** Let the points of the list `L`
increase, and replace every element `q` of `L` by the tokens of the list `B q`, where the number `w`
in the element `(t, w)` of `B q` stands for the point `q.2 + δ w`. If the conditions for a
realization by the segments `T δ` hold one by one for all small `δ > 0`, then there is a
realization. -/
theorem exists_isFanRealization_of_eventually (hL : L.Pairwise fun p q => p.2 < q.2)
    (T : ℝ → ℕ × ℕ → FanSegment) (B : FanToken × ℝ → List (FanToken × ℝ))
    (hB : ∀ q ∈ L, (B q).Pairwise fun p q => p.2 < q.2)
    (h1 : ∀ F i, F < f → i < m → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (T δ (F, i)).left < (T δ (F, i)).right ∧ 0 < (T δ (F, i)).slope)
    (h2 : ∀ F i j, F < f → i < j → j < m → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      r * (T δ (F, i)).slope ≤ (T δ (F, j)).slope)
    (h3 : ∀ q ∈ L, ∀ e ∈ B q, ∃ y : ℝ → ℝ, ∀ F i, F < f → i < m → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (Hits (F, i) e.1 → (T δ (F, i)).left ≤ q.2 + δ * e.2 ∧
        q.2 + δ * e.2 ≤ (T δ (F, i)).right ∧ (T δ (F, i)).eval (q.2 + δ * e.2) = y δ) ∧
      (¬ Hits (F, i) e.1 → (T δ (F, i)).left ≤ q.2 + δ * e.2 →
        q.2 + δ * e.2 ≤ (T δ (F, i)).right → y δ < (T δ (F, i)).eval (q.2 + δ * e.2)))
    (h4 : ∀ q ∈ L, ∀ e ∈ B q, ∀ F i, F < f → i < m → e.1 = start F → ∀ δ,
      (T δ (F, i)).left = q.2 + δ * e.2)
    (h5 : ∀ q ∈ L, ∀ e ∈ B q, ∀ F, e.1 = start F → F < f) :
    ∃ S L', L'.map Prod.fst = L.flatMap (fun q => (B q).map Prod.fst) ∧
      IsFanRealization r f m S L' := by
  choose! y hy using h3
  have e1 := eventually_forall_lt fun F hF => eventually_forall_lt fun i hi => h1 F i hF hi
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ F < f, ∀ j < m, ∀ i < j,
      r * (T δ (F, i)).slope ≤ (T δ (F, j)).slope :=
    eventually_forall_lt fun F hF => eventually_forall_lt fun j hj => eventually_forall_lt
      fun i hi => h2 F i j hF hi hj
  have e3 := eventually_forall_mem fun q hq => eventually_forall_mem fun e he =>
    eventually_forall_lt fun F hF => eventually_forall_lt fun i hi => hy q hq e he F i hF hi
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ L, ∀ q ∈ L, p.2 < q.2 → ∀ d ∈ B p, ∀ e ∈ B q,
      p.2 + δ * d.2 < q.2 + δ * e.2 := by
    refine eventually_forall_mem fun p hp => eventually_forall_mem fun q hq => ?_
    by_cases hpq : p.2 < q.2
    · refine (eventually_forall_mem fun d hd => eventually_forall_mem fun e he => ?_).mono
        fun _ h _ => h
      exact eventually_lt_of_continuous (g := fun δ => p.2 + δ * d.2)
        (h := fun δ => q.2 + δ * e.2) (by fun_prop) (by fun_prop) (by simpa using hpq)
    · exact Eventually.of_forall fun _ h => absurd h hpq
  obtain ⟨δ, h1, h2, h3, h6, hδ⟩ :=
    (e1.and (e2.and (e3.and (e4.and self_mem_nhdsWithin)))).exists
  have hδ : 0 < δ := hδ
  refine ⟨T δ, L.flatMap fun q => (B q).map fun e => (e.1, q.2 + δ * e.2), ?_, ?_⟩
  · rw [map_flatMap]
    exact flatMap_congr fun q _ => by simp [Function.comp_def]
  · refine ⟨fun z hz hz' => (h1 _ hz _ hz').1, fun z hz hz' => (h1 _ hz _ hz').2,
      fun F i j hF hi hj => h2 F hF j hj i hi, ?_, ?_, ?_⟩
    · refine pairwise_flatMap.2 ⟨fun q hq => pairwise_map.2 ((hB q hq).imp fun h => ?_),
        hL.imp_of_mem fun {p q} hp hq hpq a ha b hb => ?_⟩
      · exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left h hδ)
      · obtain ⟨d, hd, rfl⟩ := mem_map.1 ha
        obtain ⟨e, he, rfl⟩ := mem_map.1 hb
        exact h6 p hp q hq hpq d hd e he
    · intro a ha
      obtain ⟨q, hq, ha⟩ := mem_flatMap.1 ha
      obtain ⟨e, he, rfl⟩ := mem_map.1 ha
      exact ⟨y q e δ, fun z hz hz' => h3 q hq e he z.1 hz z.2 hz'⟩
    · intro a ha F i hi haF
      obtain ⟨q, hq, ha⟩ := mem_flatMap.1 ha
      obtain ⟨e, he, rfl⟩ := mem_map.1 ha
      exact h4 q hq e he F i (h5 q hq e he F haF) hi haF δ

/-! ### The lower envelope -/

/-- **The word of a realization is read along the lower envelope of the segments.** Here the slopes
increase strictly in every fan. -/
theorem IsFanRealization.exists_isSegmentEnvelopeWord (h : IsFanRealization r f m S L) (hr : 1 < r)
    (hL : IsFanWord f m (L.map Prod.fst)) (hm : 1 ≤ m) :
    ∃ w : List (Fin f × Fin m), w.map (fun x => ((x.1 : ℕ), (x.2 : ℕ))) =
      (L.map Prod.fst).map read ∧
      IsSegmentEnvelopeWord (fun x : Fin f × Fin m => (S (x.1, x.2)).toPlaneSegment
        (h.left_lt_right _ x.1.2 x.2.2)) w := by
  have hread : ∀ q ∈ L, q.1.read.1 < f ∧ q.1.read.2 < m := fun q hq =>
    hL.read_lt hm (mem_map_of_mem hq)
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · obtain rfl : L = [] := eq_nil_iff_forall_not_mem.2 fun q hq =>
      absurd (hread q hq).1 (Nat.not_lt_zero _)
    exact ⟨[], rfl, isChain_nil, HasWitnesses.nil⟩
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- the letters as elements of the finite type of indices, and the points of the letters
  let c : FanToken × ℝ → Fin (f + 1) × Fin (m + 1) := fun q =>
    (Fin.ofNat (f + 1) q.1.read.1, Fin.ofNat (m + 1) q.1.read.2)
  have hc : ∀ q ∈ L, (((c q).1 : ℕ), ((c q).2 : ℕ)) = q.1.read := fun q hq =>
    Prod.ext (Nat.mod_eq_of_lt (hread q hq).1) (Nat.mod_eq_of_lt (hread q hq).2)
  let σ : FanToken → ℝ := fun t => FanToken.rec (fun _ => 1) (fun _ _ => 0) t
  have hmap : (L.map c).map (fun x => ((x.1 : ℕ), (x.2 : ℕ))) = (L.map Prod.fst).map read := by
    rw [List.map_map, List.map_map]
    exact map_congr_left hc
  -- the points for small numbers
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ L, ∀ q ∈ L, p.2 < q.2 →
      p.2 + ε * σ p.1 < q.2 + ε * σ q.1 := by
    refine eventually_forall_mem fun p _ => eventually_forall_mem fun q _ => ?_
    by_cases hpq : p.2 < q.2
    · exact (eventually_lt_of_continuous (g := fun ε => p.2 + ε * σ p.1)
        (h := fun ε => q.2 + ε * σ q.1) (by fun_prop) (by fun_prop) (by simpa using hpq)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hpq
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ L, ((S q.1.read).left ≤ q.2 + ε * σ q.1 ∧
      q.2 + ε * σ q.1 ≤ (S q.1.read).right) ∧ ∀ F < f + 1, ∀ i < m + 1, (F, i) ≠ q.1.read →
        (S (F, i)).left ≤ q.2 + ε * σ q.1 → q.2 + ε * σ q.1 ≤ (S (F, i)).right →
          (S q.1.read).eval (q.2 + ε * σ q.1) < (S (F, i)).eval (q.2 + ε * σ q.1) := by
    refine eventually_forall_mem fun q hq => ?_
    obtain ⟨y, hy⟩ := h.exists_isFanWitness q hq
    obtain ⟨h1, h2, h3⟩ := (hy _ (hread q hq).1 (hread q hq).2).1 (hits_read _)
    refine Eventually.and ?_ (eventually_forall_lt fun F hF => eventually_forall_lt fun i hi => ?_)
    · obtain ⟨t, x⟩ := q
      cases t with
      | letter F j => exact Eventually.of_forall fun ε => by simpa [σ] using ⟨h1, h2⟩
      | start F =>
        have h4 : (S (F, 0)).left = x := h.left_eq _ hq F 0 hm rfl
        have h5 := h.left_lt_right (F, 0) (hread _ hq).1 (hread _ hq).2
        filter_upwards [self_mem_nhdsWithin, eventually_lt_of_continuous
          (g := fun ε => x + ε * 1) (h := fun _ => (S (F, 0)).right) (by fun_prop) (by fun_prop)
          (by simpa [← h4] using h5)] with ε hε h6
        have hε : 0 < ε := hε
        simp only [read_start, h4, σ]
        exact ⟨by linarith, h6.le⟩
    · by_cases hz : Hits (F, i) q.1
      · obtain ⟨t, x⟩ := q
        cases t with
        | letter G j => exact Eventually.of_forall fun ε h4 => absurd hz h4
        | start G =>
          obtain rfl : F = G := hz
          filter_upwards [self_mem_nhdsWithin] with ε hε h4 _ _
          have hε : 0 < ε := hε
          have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => h4 (by rw [h]; rfl)
          have h5 := ((hy (F, i) hF hi).1 rfl).2.2
          have h6 := h.mul_slope_le F 0 i hF hi0 hi
          have h7 := h.slope_pos (F, 0) hF hm
          simp only [read_start, FanSegment.eval, σ] at h3 h5 ⊢
          have h8 : (S (F, 0)).slope < (S (F, i)).slope := by nlinarith
          nlinarith [mul_lt_mul_of_pos_right h8 hε]
      · refine (eventually_lt_eval (T := fun _ => S (F, i)) (x := fun ε => q.2 + ε * σ q.1)
          (y := fun ε => (S q.1.read).eval (q.2 + ε * σ q.1)) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop) (by fun_prop) (by unfold FanSegment.eval; fun_prop)
          ?_).mono fun _ h _ => h
        simp only [zero_mul, add_zero]
        rw [h3]
        exact (hy (F, i) hF hi).2 hz
  obtain ⟨ε, h1, h2⟩ := (e1.and e2).exists
  refine ⟨L.map c, hmap, ?_, hasWitnesses_iff_exists_forall₂.2
    ⟨L.map fun q => q.2 + ε * σ q.1, pairwise_map.2 (h.pairwise.imp_of_mem fun hp hq hpq =>
      h1 _ hp _ hq hpq), ?_⟩⟩
  · have h3 := hL.isChain
    rw [← hmap] at h3
    exact ((isChain_map _).1 h3).imp fun a b hab h4 => hab (by rw [h4])
  · rw [forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
    intro q hq
    have h3 := h2 q hq
    simp only [IsLowestAt, FanSegment.eval_toPlaneSegment, hc q hq]
    refine ⟨h3.1, fun x hx hx' => h3.2 x.1 x.1.2 x.2 x.2.2 (fun h4 => hx ?_) hx'.1 hx'.2⟩
    rw [← hc q hq, Prod.mk.injEq] at h4
    exact Prod.ext (Fin.ext h4.1) (Fin.ext h4.2)

/-- **The length of a word with a realization by `f` fans of `m` segments is at most `σ(f m)`.** -/
theorem IsFanRealization.length_le_maxSegmentPieces (h : IsFanRealization r f m S L) (hr : 1 < r)
    (hL : IsFanWord f m (L.map Prod.fst)) (hm : 1 ≤ m) : L.length ≤ maxSegmentPieces (f * m) := by
  obtain ⟨w, h1, h2⟩ := h.exists_isSegmentEnvelopeWord hr hL hm
  have h3 := congrArg length h1
  simp only [length_map] at h3
  rw [← h3]
  exact h2.length_le_maxSegmentPieces (by simp)

/-! ### A single fan -/

/-- **A single fan.** The segment `i` begins at `0`, ends above `i + 1` and has the slope `R ^ i`
for a large number `R`. -/
theorem isRealizable_singleFan (m : ℕ) : IsRealizable 1 m (singleFan m) := by
  intro r
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, 1 < R ∧ r ≤ R := ⟨max r 2, by simp, le_max_left _ _⟩
  have hR0 : 0 < R := by linarith
  refine ⟨fun z => ⟨0, z.2 + 1, R ^ z.2, 0⟩,
    (start 0, 0) :: (range' 1 (m - 1)).map fun i => (letter 0 i, (i : ℝ) + 1), ?_, ?_⟩
  · simp [singleFan, Function.comp_def]
  refine ⟨fun z _ _ => by positivity, fun z _ _ => by positivity, fun F i j _ hij _ => ?_, ?_, ?_,
    ?_⟩
  · calc r * R ^ i ≤ R * R ^ i := by gcongr
      _ = R ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ R ^ j := pow_le_pow_right₀ hR1.le hij
  · refine pairwise_cons.2 ⟨fun q hq => ?_, pairwise_map.2 ((pairwise_lt_range' (s := 1)).imp
      fun h => ?_)⟩
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hq
      positivity
    · simpa using h
  · intro q hq
    rcases mem_cons.1 hq with rfl | hq
    · refine ⟨0, fun z hz _ => ⟨fun _ => ⟨le_rfl, by positivity, by simp [FanSegment.eval]⟩,
        fun h => absurd (Nat.lt_one_iff.1 hz) h⟩⟩
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hq
      refine ⟨R ^ i * (i + 1), fun z hz hz' => ⟨fun h => ?_, fun h _ h1 => ?_⟩⟩
      · obtain rfl : z = (0, i) := h
        exact ⟨by positivity, le_rfl, by simp [FanSegment.eval]⟩
      · obtain ⟨F, j⟩ := z
        obtain rfl : F = 0 := Nat.lt_one_iff.1 hz
        have h2 : i ≤ j := by simpa using h1
        have h3 : i < j := lt_of_le_of_ne h2 fun h4 => h (by rw [h4]; rfl)
        simp only [FanSegment.eval, sub_zero, zero_add]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hR1 h3) (by positivity)
  · intro q hq F i _ h
    rcases mem_cons.1 hq with rfl | hq
    · rfl
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hq
      cases h

end TopComb.LowerEnvelopes
