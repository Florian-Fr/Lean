module

public import TopComb.Convex.GenericConfigurations
public import TopComb.KSets.Counting

/-!
# Points in general position, extension and perturbation

Finitely many points of `ℝ^d` in general position can be extended by further points in prescribed
nonempty open sets, such that all points together are in general position. If finitely many points
are not in general position, then a small perturbation puts them into general position, and all
`k`-sets are preserved. So the largest number of `k`-sets of `n` points is attained for points in
general position.

## Main results

* `TopComb.KSets.exists_extension`: extension by points in given open sets.
* `TopComb.KSets.exists_perturbation`: **a small perturbation loses no `k`-set**.
* `TopComb.KSets.exists_max_kSets`: the maximal number of `k`-sets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module Finset EuclideanSpace MeasureTheory Topology

namespace TopComb.KSets

variable {ι : Type*} {d k : ℕ}

/-! ### Extension by further points -/

/-- A point outside of all flats that are spanned by at most `d` of the points extends a family in
general position. -/
theorem inGeneralPosition_option {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ t : Finset ι, #t ≤ d → x ∉ affineSpan ℝ (p '' t)) :
    InGeneralPosition fun o : Option ι => o.elim x p := by
  classical
  intro s hs
  by_cases h : none ∈ s
  · have h1 := card_eraseNone_of_mem h
    have h0 := card_pos.2 ⟨_, h⟩
    refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨none, h⟩) ?_ ?_
    · let e : {y : s // y ≠ ⟨none, h⟩} ↪ s.eraseNone :=
        ⟨fun y => ⟨y.1.1.get (Option.isSome_iff_ne_none.2 fun h2 => y.2 (Subtype.ext h2)), by
          rw [mem_eraseNone, Option.some_get]
          exact y.1.2⟩, fun y z hyz => by
            have h2 := congrArg (fun w => some w.1) hyz
            simp only [Option.some_get] at h2
            exact Subtype.ext (Subtype.ext h2)⟩
      convert (hp s.eraseNone (by omega)).comp_embedding e using 1
      funext y
      obtain ⟨⟨_ | y, hy⟩, h2⟩ := y
      · exact absurd rfl h2
      · rfl
    · refine fun h2 => hx s.eraseNone (by omega) (affineSpan_mono ℝ ?_ h2)
      rintro _ ⟨⟨_ | y, hy⟩, h2, rfl⟩
      · exact absurd rfl h2
      · exact ⟨y, by simpa using hy, rfl⟩
  · let e : s ↪ s.eraseNone :=
      ⟨fun y => ⟨y.1.get (Option.isSome_iff_ne_none.2 fun h2 => h (h2 ▸ y.2)), by
        rw [mem_eraseNone, Option.some_get]
        exact y.2⟩, fun y z hyz => by
          have h2 := congrArg (fun w => some w.1) hyz
          simp only [Option.some_get] at h2
          exact Subtype.ext h2⟩
    convert (hp s.eraseNone ((card_eraseNone_le s).trans hs)).comp_embedding e using 1
    funext y
    obtain ⟨_ | y, hy⟩ := y
    · exact absurd hy h
    · rfl

/-- Finitely many points in general position can be extended by a point of a given nonempty open
set. -/
theorem exists_inGeneralPosition_option [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, InGeneralPosition fun o : Option ι => o.elim x p := by
  have h1 : ∀ᵐ x : EuclideanSpace ℝ (Fin d), ∀ t : {t : Finset ι // #t ≤ d},
      x ∉ affineSpan ℝ (p '' t.1) := by
    refine ae_all_iff.2 fun t => ?_
    refine measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_affineSubspace volume _ fun h => ?_)
    have h2 : AffineIndependent ℝ fun i : t.1 => p i := hp t.1 (by have := t.2; omega)
    have h3 : p '' t.1 = Set.range fun i : t.1 => p i := by
      ext x
      simp
    rw [h3, h2.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe,
      finrank_euclideanSpace_fin] at h
    have := t.2
    omega
  obtain ⟨x, hx, hxU⟩ := (Measure.dense_of_ae h1).exists_mem_open hU hne
  exact ⟨x, hxU, inGeneralPosition_option hp fun t ht => hx ⟨t, ht⟩⟩

/-- **Extension of points in general position**: finitely many points in general position can be
extended by points `q j` of given nonempty open sets `U j`. -/
theorem exists_extension [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {κ : Type*} [Finite κ] {U : κ → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty) :
    ∃ q : κ → EuclideanSpace ℝ (Fin d), (∀ j, q j ∈ U j) ∧ InGeneralPosition (Sum.elim p q) := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rename_i α β _ _
    obtain ⟨q, h1, h2⟩ := ih (U := U ∘ e) (fun j => hU _) fun j => hne _
    refine ⟨q ∘ e.symm, fun j => by simpa using h1 (e.symm j), ?_⟩
    convert h2.comp_injective (Equiv.sumCongr (Equiv.refl ι) e.symm).injective using 1
    funext x
    rcases x with x | x <;> rfl
  | h_empty =>
    refine ⟨PEmpty.elim, fun j => j.elim, ?_⟩
    convert hp.comp_injective (Equiv.sumEmpty ι PEmpty).injective using 1
    funext x
    rcases x with x | x
    · rfl
    · exact x.elim
  | h_option ih =>
    rename_i α _
    obtain ⟨q, h1, h2⟩ := ih (U := fun j => U (some j)) (fun j => hU _) fun j => hne _
    obtain ⟨x, hx, h3⟩ := exists_inGeneralPosition_option h2 (hU none) (hne none)
    refine ⟨fun o => o.elim x q, fun o => ?_, ?_⟩
    · cases o
      exacts [hx, h1 _]
    · let e : ι ⊕ Option α → Option (ι ⊕ α) :=
        Sum.elim (fun i => some (.inl i)) fun o => o.elim none fun j => some (.inr j)
      have he : Function.Injective e := by
        rintro (i | _ | i) (j | _ | j) h <;> simp_all [e]
      convert h3.comp_injective he using 1
      funext y
      rcases y with y | _ | y <;> rfl

/-! ### Perturbation -/

/-- **A small perturbation loses no `k`-set**: finitely many points can be moved by less than `ε`
into general position, such that every `k`-set, for every `k`, is preserved. -/
theorem exists_perturbation [Finite ι] (p : ι → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ι → EuclideanSpace ℝ (Fin d), InGeneralPosition q ∧ (∀ i, dist (q i) (p i) < ε) ∧
      ∀ k, kSets p k ⊆ kSets q k := by
  have := Fintype.ofFinite ι
  have key : ∀ S ∈ {S : Finset ι | S ∈ kSets p #S}, ∃ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      g.linear ≠ 0 ∧ ∀ i, (i ∈ S → 0 < g (p i)) ∧ (i ∉ S → g (p i) < 0) := by
    intro S hS
    obtain ⟨-, f, hf, h⟩ := mem_kSets_iff.1 hS
    obtain ⟨v, hv⟩ : ∃ v, f.linear v ≠ 0 := by
      by_contra! h1
      exact hf (LinearMap.ext h1)
    obtain ⟨g, hg, h1⟩ := exists_strict_form p f (v := v) fun h0 => hv (by rw [h0, map_zero])
    exact ⟨g, fun h0 => hg (by rw [h0, LinearMap.zero_apply]), fun i =>
      ⟨fun h2 => (h1 i).1 ((h i).1 h2), fun h2 => (h1 i).2 (not_lt.1 (mt (h i).2 h2))⟩⟩
  choose! g hg1 hg2 using key
  have hopen : ∀ᶠ q : ι → EuclideanSpace ℝ (Fin d) in 𝓝 p, ∀ S : Finset ι, S ∈ kSets p #S →
      ∀ i, (i ∈ S → 0 < g S (q i)) ∧ (i ∉ S → g S (q i) < 0) := by
    refine Filter.eventually_all.2 fun S => ?_
    by_cases hS : S ∈ kSets p #S
    · refine Filter.Eventually.mono (Filter.eventually_all.2 fun i => ?_) fun q hq _ => hq
      have hc : Continuous fun q : ι → EuclideanSpace ℝ (Fin d) => g S (q i) :=
        (g S).continuous_of_finiteDimensional.comp (continuous_apply i)
      by_cases hi : i ∈ S
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((hg2 S hS i).1 hi))] with q hq
        exact ⟨fun _ => hq, fun h => absurd hi h⟩
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ((hg2 S hS i).2 hi))] with q hq
        exact ⟨fun h => absurd h hi, fun _ => hq⟩
    · exact Filter.Eventually.of_forall fun q h => absurd h hS
  obtain ⟨q, h3, h1, h2⟩ := (dense_inGeneralPosition ι d).inter_nhds_nonempty
    (Filter.inter_mem hopen (Metric.ball_mem_nhds p hε))
  refine ⟨q, h3, fun i => (dist_le_pi_dist q p i).trans_lt h2, fun k S hS => ?_⟩
  obtain rfl := hS.1
  refine mem_kSets_iff.2 ⟨rfl, g S, hg1 S hS, fun i => ⟨(h1 S hS i).1, fun h => ?_⟩⟩
  by_contra hi
  exact h.asymm ((h1 S hS i).2 hi)

/-- **The largest number of `k`-sets is attained in general position**: for each `n` and `k` there
are `n` points in general position with at least as many `k`-sets as any other `n` points. -/
theorem exists_max_kSets (d n k : ℕ) : ∃ q : Fin n → EuclideanSpace ℝ (Fin d),
    InGeneralPosition q ∧ ∀ p : Fin n → EuclideanSpace ℝ (Fin d),
      (kSets p k).ncard ≤ (kSets q k).ncard := by
  have h1 : BddAbove (Set.range fun p : Fin n → EuclideanSpace ℝ (Fin d) => (kSets p k).ncard) :=
    ⟨Nat.card (Finset (Fin n)), by
      rintro _ ⟨p, rfl⟩
      exact Set.ncard_le_card _⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem (Set.range_nonempty _) h1
  obtain ⟨q, hq, -, h2⟩ := exists_perturbation p one_pos
  refine ⟨q, hq, fun p' => ?_⟩
  exact ((le_csSup h1 ⟨p', rfl⟩).trans hp.ge).trans (Set.ncard_le_ncard (h2 k))

end TopComb.KSets
