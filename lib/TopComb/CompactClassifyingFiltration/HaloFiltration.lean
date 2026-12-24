module

public import TopComb.CompactClassifyingFiltration.ExhaustionColimit
public import TopComb.EquivariantHomotopy.FamilyHomology.Halo

/-!
# Homology of a filtered space as a direct limit

Let `A_0 ⊆ A_1 ⊆ ⋯` be `G`-subspaces of a `G`-space `X`, each of them a halo retract of `X`, for
example a closed `G`-cofibration, and let `X` have the direct limit topology
(`IsHaloFiltration A`). For every additive equivariant homology theory `h` the group `h_q(X, B)`,
where `B ⊆ A_0`, is the direct limit of the groups `h_q(A_n, B)`:

* `IsHaloFiltration.exists_map_eq`: every element of `h_q(X, B)` comes from some `h_q(A_n, B)`;
* `IsHaloFiltration.exists_map_eq_zero`: an element of `h_q(A_n, B)` which vanishes in `h_q(X, B)`
  vanishes in some `h_q(A_m, B)`, `m ≥ n`.

There is an invariant continuous function `s ≥ 0` on `X`, bounded on each `A_n`, such that
`{s < n}` can be deformed into `A_n` within `X` (`IsHaloFiltration.exists_function`). The statement
follows from that on the sets `{s < n}`, `GHomologyTheory.exists_map_valueSub_eq`. Compare
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 195.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

open GTopPair GHomologyTheory.Hom

universe v u

variable {G : Type u} [Group G]

/-- An increasing sequence `A_0 ⊆ A_1 ⊆ ⋯` of `G`-subspaces of `X` which are halo retracts of `X`
and such that `X` is the union of the `A_n` and real functions which are continuous on each `A_n`
are continuous. -/
structure IsHaloFiltration {X : Type*} [TopologicalSpace X] [MulAction G X]
    (A : ℕ → SubMulAction G X) : Prop where
  /-- `A_n ⊆ A_{n+1}`. -/
  mono : Monotone A
  /-- `A_n` is a halo retract. -/
  halo : ∀ n, IsGHaloRetract (A n)
  /-- `X` is the union of the `A_n`. -/
  exhaust : ∀ x, ∃ n, x ∈ A n
  /-- Continuity of real functions is tested on the `A_n`. -/
  continuous_of : ∀ f : X → ℝ, (∀ n, ContinuousOn f (A n)) → Continuous f

namespace IsHaloFiltration

section Function

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {A : ℕ → SubMulAction G X}

/-- For a halo filtration there is an invariant continuous function `s ≥ 0` which is bounded on
each `A_n`, and such that `{s < n}` can be deformed into `A_n` within `X`, by a deformation which
preserves `A_n`. -/
theorem exists_function (hA : IsHaloFiltration A) :
    ∃ s : X → ℝ, Continuous s ∧ (∀ (g : G) x, s (g • x) = s x) ∧ (∀ x, 0 ≤ s x) ∧
      (∀ n, ∃ N : ℕ, ∀ x ∈ A n, s x < N) ∧
      ∀ n : ℕ, ∃ R : C(I × X, X), (∀ t (g : G) x, R (t, g • x) = g • R (t, x)) ∧
        (∀ x, R (0, x) = x) ∧ (∀ t, ∀ x ∈ A n, R (t, x) ∈ A n) ∧
        ∀ x, s x < n → R (1, x) ∈ A n := by
  choose u R hu hu0 hRG hR0 hRA hR1 using hA.halo
  let w : ℕ → X → ℝ := fun i x => i * min |u i x| 1
  have hw0 : ∀ i x, 0 ≤ w i x := fun i x =>
    mul_nonneg i.cast_nonneg (le_min (abs_nonneg _) zero_le_one)
  have hwc : ∀ i, Continuous (w i) := fun i =>
    continuous_const.mul ((u i).continuous.abs.min continuous_const)
  have hw1 : ∀ {n i x}, x ∈ A n → n ≤ i → w i x = 0 := fun {n i x} hx hi => by
    simp [w, hu0 i x (hA.mono hi hx)]
  have hsup : ∀ {n x}, x ∈ A n → (support fun i => w i x) ⊆ ↑(Finset.range n) := by
    intro n x hx i hi
    refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (hw1 hx h)))
  have hsum : ∀ {n x}, x ∈ A n → ∑ᶠ i, w i x = ∑ i ∈ Finset.range n, w i x := fun hx =>
    finsum_eq_sum_of_support_subset _ (hsup hx)
  refine ⟨fun x => ∑ᶠ i, w i x, hA.continuous_of _ fun n => ?_, fun g x => ?_, fun x => ?_,
    fun n => ?_, fun n => ⟨R n, hRG n, hR0 n, hRA n, fun x hx => hR1 n x ?_⟩⟩
  · exact (continuous_finsetSum _ fun i _ => hwc i).continuousOn.congr fun x hx => hsum hx
  · exact finsum_congr fun i => by simp only [w, hu]
  · exact finsum_nonneg fun i => hw0 i x
  · obtain ⟨N, hN⟩ := exists_nat_gt (∑ i ∈ Finset.range n, (i : ℝ))
    refine ⟨N, fun x hx => lt_of_le_of_lt ((hsum hx).le.trans (Finset.sum_le_sum fun i _ => ?_)) hN⟩
    exact mul_le_of_le_one_right i.cast_nonneg (min_le_right _ _)
  · obtain ⟨m, hm⟩ := hA.exhaust x
    by_contra hx'
    have h1 : (n : ℝ) = w n x := by
      have h2 : 1 ≤ |u n x| := (not_lt.1 hx').trans (le_abs_self _)
      simp [w, min_eq_right h2]
    have h2 := single_le_finsum n ((Finset.finite_toSet _).subset (hsup hm)) fun i => hw0 i x
    linarith

end Function

variable [TopologicalSpace G]

section Space

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {A : ℕ → SubMulAction G X} {h : GHomologyTheory.{v} G}

/-- Every element of `h_q(X)` comes from some `h_q(A_n)`. -/
theorem exists_map_inclMap_eq (hA : IsHaloFiltration A) (hh : h.IsAdditive) (q : ℤ)
    (y : (h.h q).obj (ofSpace X)) : ∃ n, ∃ z, h.map q (ofMap (inclMap (A n))) z = y := by
  obtain ⟨s, hsc, hs, hs0, -, hR⟩ := hA.exists_function
  have he : ∀ x, x ∉ valueSub s hs (Iio ((0 : ℕ) : ℝ)) := fun x hx => by
    have h1 : s x < ((0 : ℕ) : ℝ) := hx
    rw [Nat.cast_zero] at h1
    exact absurd (hs0 x) (not_le.2 h1)
  obtain ⟨M, -, z, hz⟩ := GHomologyTheory.exists_map_valueSub_eq hsc hs hh 0 q
    (h.map q (changeSub bot_le) y)
  let V := valueSub s hs (Iio (M : ℝ))
  let e : (⟨X, valueSub s hs (Iio ((0 : ℕ) : ℝ))⟩ : GTopPair G) ⟶ ofSpace X :=
    ⟨EquivariantMap.id G X, fun x hx => (he x hx).elim⟩
  let e' : within V (valueSub s hs (Iio ((0 : ℕ) : ℝ))) ⟶ ofSpace V :=
    ⟨EquivariantMap.id G V, fun x hx => (he x.1 hx).elim⟩
  obtain ⟨R, hRG, hR0, -, hR1⟩ := hR M
  let r : (ofSpace V : GTopPair G) ⟶ ofSpace (A M) :=
    ofMap ⟨⟨fun x => ⟨R (1, x.1), hR1 x.1 x.2⟩,
      (R.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩,
      fun g x => Subtype.ext (hRG 1 g x.1)⟩
  refine ⟨M, h.map q (e' ≫ r) z, ?_⟩
  have h1 : GHomotopic (ofMap (inclMap V)) (r ≫ ofMap (inclMap (A M))) :=
    ⟨⟨fun p => R (p.1, p.2.1), R.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩, fun x => hR0 x.1, fun _ => rfl,
      fun t g x => hRG t g x.1, fun _ _ hx => hx.elim⟩
  have h2 : h.map q (r ≫ ofMap (inclMap (A M))) (h.map q e' z) = y := by
    rw [← h.map_eq_of_gHomotopic q h1, h.map_map]
    have h3 := congrArg (h.map q e) hz
    rw [h.map_map, h.map_map] at h3
    exact h3.trans (h.map_id q _ y)
  rw [← h2, h.map_map, h.map_map]
  rfl

/-- An element of `h_q(A_n)` which vanishes in `h_q(X)` vanishes in some `h_q(A_m)`, `m ≥ n`. -/
theorem exists_map_subIncl_eq_zero (hA : IsHaloFiltration A) (hh : h.IsAdditive) (q : ℤ) {n : ℕ}
    {z : (h.h q).obj (ofSpace (A n))} (hz : h.map q (ofMap (inclMap (A n))) z = 0) :
    ∃ m, ∃ hm : n ≤ m, h.map q (subIncl (hA.mono hm)) z = 0 := by
  obtain ⟨s, hsc, hs, -, hsb, hR⟩ := hA.exists_function
  obtain ⟨N, hN⟩ := hsb n
  let V : ℕ → SubMulAction G X := fun M => valueSub s hs (Iio (M : ℝ))
  have hAV : A n ≤ V N := hN
  have h1 : h.map q (fromSub ⟨X, V N⟩) (h.map q (subIncl hAV) z) = 0 :=
    (h.map_map q _ _ z).trans hz
  obtain ⟨y, hy⟩ := (h.exact_d_map q ⟨X, V N⟩ _).1 h1
  obtain ⟨M, hM, w, rfl⟩ := GHomologyTheory.exists_map_valueSub_eq hsc hs hh N (q + 1) y
  have hVV : V N ≤ V M := fun x hx => lt_of_lt_of_le (show s x < N from hx) (Nat.cast_le.2 hM)
  have h2 : h.map q (subIncl hVV) (h.map q (subIncl hAV) z) = 0 := by
    rw [← hy, h.d_map, h.map_map]
    exact (h.exact_d_map q (within (V M) (V N)) _).2 ⟨w, rfl⟩
  have hVV' : V M ≤ V (M + n) := fun x hx =>
    lt_of_lt_of_le (show s x < M from hx) (Nat.cast_le.2 (Nat.le_add_right _ _))
  obtain ⟨R, hRG, hR0, hRA, hR1⟩ := hR (M + n)
  let r : (ofSpace (V (M + n)) : GTopPair G) ⟶ ofSpace (A (M + n)) :=
    ofMap ⟨⟨fun x => ⟨R (1, x.1), hR1 x.1 x.2⟩,
      (R.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩,
      fun g x => Subtype.ext (hRG 1 g x.1)⟩
  have hn : n ≤ M + n := Nat.le_add_left _ _
  refine ⟨M + n, hn, ?_⟩
  have h3 : GHomotopic (subIncl (G := G) (hA.mono hn))
      (subIncl hAV ≫ subIncl hVV ≫ subIncl hVV' ≫ r) :=
    ⟨⟨fun p => ⟨R (p.1, p.2.1), hRA _ _ (hA.mono hn p.2.2)⟩, (R.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
      fun x => Subtype.ext (hR0 x.1), fun _ => rfl, fun t g x => Subtype.ext (hRG t g x.1),
      fun _ _ hx => hx.elim⟩
  rw [h.map_eq_of_gHomotopic q h3, ← h.map_map, ← h.map_map, h2, map_zero]

end Space

/-! ### Pairs -/

section Pairs

variable {P : GTopPair G} {A : ℕ → SubMulAction G P.carrier} {h : GHomologyTheory.{v} G}

/-- **Direct limits.** For a halo filtration `(A_n)` of `X` with `B ⊆ A_n` and an additive theory
every element of `h_q(X, B)` comes from some `h_q(A_n, B)`. -/
theorem exists_map_eq (hA : IsHaloFiltration A) (hB : ∀ n, P.sub ≤ A n) (hh : h.IsAdditive)
    (q : ℤ) (y : (h.h q).obj P) : ∃ n, ∃ z, h.map q (withinToPair (A n) P.sub) z = y := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  have h1 : h.map q (ofMap (inclMap (A 0))) (h.map q (subIncl (hB 0)) (h.d q P y)) = 0 :=
    (h.map_map q _ _ _).trans ((h.exact_d_map q P _).2 ⟨y, rfl⟩)
  obtain ⟨m, hm, h2⟩ := hA.exists_map_subIncl_eq_zero hh q h1
  have h3 : h.map q (subIncl (hB m)) (h.d q P y) = 0 := (h.map_map q _ _ _).symm.trans h2
  obtain ⟨w, hw⟩ := (h.exact_withinδ (hB m) q _).1 h3
  have h4 : h.d q P (y - h.map (q + 1) (withinToPair (A m) P.sub) w) = 0 := by
    rw [map_sub, h.d_map, ← hw]
    exact sub_self _
  obtain ⟨x, hx⟩ := (h.exact_map_d q P _).1 h4
  obtain ⟨m', x, rfl⟩ := hA.exists_map_inclMap_eq hh (q + 1) x
  let e : ∀ {i j : ℕ}, i ≤ j → (within (A i) P.sub ⟶ within (A j) P.sub) := fun hij =>
    withinIncl (hA.mono hij) fun _ _ h => h
  refine ⟨m + m', h.map _ (e (Nat.le_add_right m m')) w +
    h.map _ (e (Nat.le_add_left m' m)) (h.map _ (toPair (within (A m') P.sub)) x), ?_⟩
  rw [h.map_map] at hx
  rw [map_add, h.map_map, h.map_map, h.map_map]
  exact (congrArg _ hx).trans (add_sub_cancel _ y)

/-- **Direct limits.** For a halo filtration `(A_n)` of `X` with `B ⊆ A_n` and an additive theory
an element of `h_q(A_n, B)` which vanishes in `h_q(X, B)` vanishes in some `h_q(A_m, B)`. -/
theorem exists_map_eq_zero (hA : IsHaloFiltration A) (hB : ∀ n, P.sub ≤ A n) (hh : h.IsAdditive)
    (q : ℤ) {n : ℕ} {y : (h.h q).obj (within (A n) P.sub)}
    (hy : h.map q (withinToPair (A n) P.sub) y = 0) :
    ∃ m, ∃ hm : n ≤ m, h.map q (withinIncl (hA.mono hm) fun _ _ h => h :
      within (A n) P.sub ⟶ within (A m) P.sub) y = 0 := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  have h1 : h.withinδ P.sub (A n) q y = 0 := by
    have h2 := h.d_map q (withinToPair (A n) P.sub) y
    rw [hy, map_zero] at h2
    exact h2.symm
  obtain ⟨b, rfl⟩ := (h.exact_toPair_withinδ (hB n) q y).1 h1
  have h2 : h.map (q + 1) (toPair P) (h.map (q + 1) (ofMap (inclMap (A n))) b) = 0 := by
    rw [← hy, h.map_map, h.map_map]
    rfl
  obtain ⟨a, ha⟩ := (h.exact_map_map (q + 1) P _).1 h2
  have h3 : h.map (q + 1) (ofMap (inclMap (A n))) (b - h.map (q + 1) (subIncl (hB n)) a) = 0 := by
    rw [map_sub, ← ha, h.map_map]
    exact sub_self _
  obtain ⟨m, hm, h4⟩ := hA.exists_map_subIncl_eq_zero hh (q + 1) h3
  refine ⟨m, hm, ?_⟩
  rw [map_sub, sub_eq_zero, h.map_map] at h4
  refine Eq.trans ?_ ((h.exact_map_subIncl (hB m) (q + 1) _).2 ⟨a, h4.symm⟩)
  rw [h.map_map, h.map_map]
  rfl

end Pairs

end IsHaloFiltration

end TopComb
