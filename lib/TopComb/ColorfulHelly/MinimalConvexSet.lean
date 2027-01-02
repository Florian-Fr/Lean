module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Minimal convex sets that meet given closed sets

Let `Q₀` be a compact convex set that meets each of finitely many closed sets `W r`.

* `exists_minimal_convex_meeting`: there is an inclusion-minimal compact convex subset `Q` of `Q₀`
  that meets each set `W r`.
* `exists_eq_convexHull_of_minimal`: a minimal set `Q` is the convex hull of finitely many points.
* `exists_inter_subset_singleton_of_minimal`: for every extreme point `v` of a minimal set `Q` some
  set `W r` meets `Q` only in `v`.
* `exists_erase_eq_singleton`: if convex sets `D i`, `i ∈ T`, cut an extreme point `v` out of a
  convex set `Q` of dimension at most `d`, and `T` has `d + 1` elements, then one of the sets can
  be omitted.
* `exists_affineIndependent_extremePoints`: a compact convex set of dimension `d` has `d + 1`
  affinely independent extreme points.
-/

@[expose] public section

open Module Set

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finitely many points different from an extreme point `v` of a convex set can be separated from
`v`: the convex hull of a set that omits an extreme point omits it too. -/
theorem notMem_convexHull_of_mem_extremePoints {Q P : Set E} (hQ : Convex ℝ Q) {v : E}
    (hv : v ∈ Q.extremePoints ℝ) (hP : P ⊆ Q \ {v}) : v ∉ convexHull ℝ P := fun h =>
  (hQ.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1 hv).2 (convexHull_mono hP h)

section Minimal

variable {ρ : Type*} {W : ρ → Set E}

/-- **Minimal convex sets that meet given closed sets.** Let `Q₀` be a compact convex set that meets
each of the closed sets `W r`. Then there is an inclusion-minimal compact convex set `Q ⊆ Q₀` that
meets each set `W r`. -/
theorem exists_minimal_convex_meeting (hW : ∀ r, IsClosed (W r)) {Q₀ : Set E} (hc : IsCompact Q₀)
    (hQ₀ : Convex ℝ Q₀) (h : ∀ r, (Q₀ ∩ W r).Nonempty) :
    ∃ Q ⊆ Q₀, Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ ∀ r, (Q ∩ W r).Nonempty) Q := by
  refine zorn_superset_nonempty
    {Q : Set E | IsCompact Q ∧ Convex ℝ Q ∧ ∀ r, (Q ∩ W r).Nonempty} (fun 𝒞 h𝒞 hch hne => ?_) Q₀
    ⟨hc, hQ₀, h⟩
  obtain ⟨P₀, hP₀⟩ := hne
  refine ⟨⋂₀ 𝒞, ⟨?_, convex_sInter fun P hP => (h𝒞 hP).2.1, fun r => ?_⟩,
    fun P hP => sInter_subset_of_mem hP⟩
  · exact (h𝒞 hP₀).1.of_isClosed_subset (isClosed_sInter fun P hP => (h𝒞 hP).1.isClosed)
      (sInter_subset_of_mem hP₀)
  · have : Nonempty 𝒞 := ⟨⟨P₀, hP₀⟩⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun P : 𝒞 => (P : Set E) ∩ W r) (fun P P' => by
        rcases hch.total P.2 P'.2 with hPP | hPP
        · exact ⟨P, subset_rfl, inter_subset_inter_left _ hPP⟩
        · exact ⟨P', inter_subset_inter_left _ hPP, subset_rfl⟩)
      (fun P => (h𝒞 P.2).2.2 r) (fun P => (h𝒞 P.2).1.inter_right (hW r))
      fun P => (h𝒞 P.2).1.isClosed.inter (hW r)
    rw [mem_iInter] at hx
    exact ⟨x, mem_sInter.2 fun P hP => (hx ⟨P, hP⟩).1, (hx ⟨P₀, hP₀⟩).2⟩

variable [Finite ρ] {Q : Set E}
  (hQ : Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ ∀ r, (Q ∩ W r).Nonempty) Q)

include hQ in
/-- A minimal compact convex set that meets the finitely many sets `W r` is the convex hull of one
point in each set `Q ∩ W r`. -/
theorem eq_convexHull_range_of_minimal {x : ρ → E} (hx : ∀ r, x r ∈ Q ∩ W r) :
    Q = convexHull ℝ (range x) := by
  have hhull : convexHull ℝ (range x) ⊆ Q :=
    convexHull_min (by rintro _ ⟨r, rfl⟩; exact (hx r).1) hQ.prop.2.1
  exact (hQ.le_of_le ⟨(finite_range x).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    fun r => ⟨x r, subset_convexHull ℝ _ ⟨r, rfl⟩, (hx r).2⟩⟩ hhull).antisymm hhull

include hQ in
/-- A minimal compact convex set that meets the finitely many sets `W r` is a polytope, the convex
hull of a finite set. -/
theorem exists_eq_convexHull_of_minimal : ∃ F : Set E, F.Finite ∧ Q = convexHull ℝ F := by
  choose x hx using hQ.prop.2.2
  exact ⟨range x, finite_range x, eq_convexHull_range_of_minimal hQ hx⟩

include hQ in
/-- For every extreme point `v` of a minimal compact convex set `Q` that meets the finitely many
sets `W r` there is an `r` such that `W r` meets `Q` only in `v`. -/
theorem exists_inter_subset_singleton_of_minimal {v : E} (hv : v ∈ Q.extremePoints ℝ) :
    ∃ r, Q ∩ W r ⊆ {v} := by
  -- otherwise `Q` is the convex hull of points different from `v`
  by_contra! hcon
  have hex (r : ρ) : ∃ x ∈ Q ∩ W r, x ≠ v := by
    have := hcon r
    rw [not_subset] at this
    exact this
  choose x hx hxv using hex
  refine notMem_convexHull_of_mem_extremePoints hQ.prop.2.1 hv (P := range x) ?_ ?_
  · rintro _ ⟨r, rfl⟩
    exact ⟨(hx r).1, hxv r⟩
  · rw [← eq_convexHull_range_of_minimal hQ hx]
    exact extremePoints_subset hv

end Minimal

variable [FiniteDimensional ℝ E]

/-- **Omitting a constraint at an extreme point.** Let `v` be an extreme point of a convex set `Q`
of dimension at most `d`, and let `D i`, `i ∈ T`, be `d + 1` convex sets such that
`Q ∩ ⋂ D i = {v}`. Then `d` of these sets have the same property. -/
theorem exists_erase_eq_singleton {ι : Type*} [DecidableEq ι] {Q : Set E} (hQ : Convex ℝ Q) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ Q) ≤ d) {v : E} (hv : v ∈ Q.extremePoints ℝ) {D : ι → Set E}
    (hD : ∀ i, Convex ℝ (D i)) {T : Finset ι} (hT : T.card = d + 1)
    (h : Q ∩ ⋂ i ∈ T, D i = {v}) : ∃ i ∈ T, Q ∩ ⋂ j ∈ T.erase i, D j = {v} := by
  have hvQ : v ∈ Q := extremePoints_subset hv
  have hvD : ∀ i ∈ T, v ∈ D i := by
    have : v ∈ Q ∩ ⋂ i ∈ T, D i := by rw [h]; exact mem_singleton v
    exact mem_iInter₂.1 this.2
  by_contra! hcon
  have hex (i : T) : ∃ x ∈ Q, x ≠ v ∧ ∀ j ∈ T.erase i, x ∈ D j := by
    by_contra! hx
    refine hcon i i.2 (Subset.antisymm (fun x ⟨hxQ, hxD⟩ => ?_) ?_)
    · by_contra hxv
      obtain ⟨j, hj, hxj⟩ := hx x hxQ hxv
      exact hxj (mem_iInter₂.1 hxD j hj)
    · rw [singleton_subset_iff]
      exact ⟨hvQ, mem_iInter₂.2 fun j hj => hvD j (Finset.mem_of_mem_erase hj)⟩
  choose q hqQ hqv hqD using hex
  -- a hyperplane that separates `v` from the points `q i`
  obtain ⟨f, u, hfv, hfq⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (range q))
    ((finite_range q).isCompact_convexHull ℝ).isClosed
    (notMem_convexHull_of_mem_extremePoints hQ hv (by
      rintro _ ⟨i, rfl⟩
      exact ⟨hqQ i, hqv i⟩))
  have hfq' (i : T) : u < f (q i) := hfq _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  -- the points of the segments from `v` to `q i` on this hyperplane
  let t (i : T) : ℝ := (u - f v) / (f (q i) - f v)
  have ht0 (i : T) : 0 ≤ t i := div_nonneg (by linarith) (by linarith [hfq' i])
  have ht1 (i : T) : t i ≤ 1 := (div_le_one (by linarith [hfq' i])).2 (by linarith [hfq' i])
  let p (i : T) : E := (1 - t i) • v + t i • q i
  have hfp (i : T) : f (p i) = u := by
    have h0 : f (q i) - f v ≠ 0 := by linarith [hfq' i]
    have h1 : t i * (f (q i) - f v) = u - f v := div_mul_cancel₀ _ h0
    simp only [p, map_add, map_smul, smul_eq_mul]
    linarith
  have hmem {C : Set E} (hC : Convex ℝ C) (i : T) (h1 : v ∈ C) (h2 : q i ∈ C) : p i ∈ C :=
    hC h1 h2 (by linarith [ht1 i]) (ht0 i) (by ring)
  have hpQ (i : T) : p i ∈ Q := hmem hQ i hvQ (hqQ i)
  have hpD (i : T) (j : ι) (hj : j ∈ T) (hij : j ≠ i) : p i ∈ D j :=
    hmem (hD j) i (hvD j hj) (hqD i j (Finset.mem_erase.2 ⟨hij, hj⟩))
  -- these points are affinely dependent
  have hdep : ¬ AffineIndependent ℝ p := by
    intro hp
    have h1 := hp.finrank_vectorSpan (n := d) (by rw [Fintype.card_coe, hT])
    have hle : vectorSpan ℝ (range p) ≤ vectorSpan ℝ Q ⊓ f.ker := by
      refine le_inf (vectorSpan_mono ℝ ?_) ?_
      · rintro _ ⟨i, rfl⟩; exact hpQ i
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        simp [hfp]
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have hlt : vectorSpan ℝ Q ⊓ f.ker < vectorSpan ℝ Q := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have h2 : q ⟨i, hi⟩ - v ∈ vectorSpan ℝ Q ⊓ f.ker := by
        rw [heq]; exact vsub_mem_vectorSpan ℝ (hqQ _) hvQ
      have h3 : f (q ⟨i, hi⟩ - v) = 0 := h2.2
      rw [map_sub] at h3
      linarith [hfq' ⟨i, hi⟩]
    have h2 := (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
    omega
  obtain ⟨I, x, hx1, hx2⟩ := Convex.radon_partition hdep
  have hxQ : x ∈ Q := convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact hpQ i) hQ hx1
  have hxf : f x = u := by
    have h1 : x ∈ f ⁻¹' {u} := convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact hfp i)
      ((convex_singleton u).linear_preimage f.toLinearMap) hx1
    exact h1
  have hxD : ∀ j ∈ T, x ∈ D j := by
    intro j hj
    by_cases hjI : (⟨j, hj⟩ : T) ∈ I
    · refine convexHull_min ?_ (hD j) hx2
      rintro _ ⟨i, hi, rfl⟩
      exact hpD i j hj fun hij => hi (by subst hij; exact hjI)
    · refine convexHull_min ?_ (hD j) hx1
      rintro _ ⟨i, hi, rfl⟩
      exact hpD i j hj fun hij => hjI (by subst hij; exact hi)
  have hxv : x = v := by
    have : x ∈ Q ∩ ⋂ i ∈ T, D i := ⟨hxQ, mem_iInter₂.2 hxD⟩
    rwa [h] at this
  rw [hxv] at hxf
  linarith

/-- A nonempty compact convex set of dimension `d` has `d + 1` affinely independent extreme
points. -/
theorem exists_affineIndependent_extremePoints {Q : Set E} (hc : IsCompact Q) (hQ : Convex ℝ Q)
    (hne : Q.Nonempty) {d : ℕ} (hd : finrank ℝ (vectorSpan ℝ Q) = d) :
    ∃ T : Finset E, (T : Set E) ⊆ Q.extremePoints ℝ ∧ T.card = d + 1 ∧
      AffineIndependent ℝ ((↑) : T → E) := by
  obtain ⟨t, ht, hspan, hind⟩ := exists_affineIndependent ℝ E (Q.extremePoints ℝ)
  have : Finite t :=
    (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hT : (t.toFinite.toFinset : Set E) = t := t.toFinite.coe_toFinset
  have hspan' : affineSpan ℝ t = affineSpan ℝ Q := by
    refine le_antisymm (affineSpan_mono ℝ (ht.trans extremePoints_subset)) ?_
    rw [hspan, affineSpan_le]
    conv_lhs => rw [← closure_convexHull_extremePoints hc hQ]
    exact closure_minimal (convexHull_subset_affineSpan _)
      (AffineSubspace.isClosed_of_finiteDimensional _)
  have htne : t.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan']
    exact (affineSpan_nonempty ℝ).2 hne
  have hind' : AffineIndependent ℝ ((↑) : t.toFinite.toFinset → E) := by
    have he : ∀ x, x ∈ t.toFinite.toFinset ↔ x ∈ t := fun x => by simp
    exact (affineIndependent_equiv (Equiv.subtypeEquivRight he) (p := ((↑) : t → E))).2 hind
  refine ⟨t.toFinite.toFinset, by rwa [hT], ?_, hind'⟩
  have hpos : 0 < t.toFinite.toFinset.card := by
    rw [Finset.card_pos]; exact (Finite.toFinset_nonempty _).2 htne
  have h1 := hind'.finrank_vectorSpan (n := t.toFinite.toFinset.card - 1)
    (by rw [Fintype.card_coe]; omega)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hT, ← direction_affineSpan, hspan',
    direction_affineSpan, hd] at h1
  omega

end TopComb
