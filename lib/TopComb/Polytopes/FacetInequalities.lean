module

public import TopComb.Polytopes.Facets
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Face
public import TauCeti.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Exposed

/-!
# Polyhedra and the inequalities of their facets

A convex polyhedron is the intersection of its affine hull with one closed half-space for each
facet; this description is irredundant, and the inequalities are unique up to positive multiples on
the affine hull. The polyhedron need not be bounded or full-dimensional.

A system of inequalities is given by continuous affine functionals `g i : E →ᴬ[ℝ] ℝ`, with
`P = {x ∈ A | g i x ≤ 0 for all i}` for an affine subspace `A`.

* `exists_inequality_of_isFace`, `exists_inequality_of_isFacet`: in every finite system for `P`, a
  proper face lies in the zero set of an inequality that is not an equation on `P`, and every facet
  is given by one of the inequalities.
* `isFacet_of_strict`, `facets_eq_of_strict`: **the facet criterion**. If each inequality is the
  only one that is tight at some point of `P`, and all are strict at some point, then
  `i ↦ {x ∈ P | g i x = 0}` is a bijection onto the facets.
* `eq_smul_of_isFacet`: two inequalities that define the same facet are positive multiples of each
  other on the affine hull.
* `eq_setOf_facet_inequalities`: **`P` is the set of the points of `aff P` that satisfy one
  inequality for each facet**, and `exists_violated_facet_inequality`: no inequality can be omitted.
* `exists_irredundant_system`: every nonempty polyhedron has a system as in the facet criterion.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 2.15(7).
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine functional `x ↦ l x - c`. -/
def functionalSub (l : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ :=
  l.toContinuousAffineMap - ContinuousAffineMap.const ℝ E c

@[simp] theorem functionalSub_apply (l : StrongDual ℝ E) (c : ℝ) (x : E) :
    functionalSub l c x = l x - c := rfl

/-- The values of an affine functional on a line. -/
theorem affine_add_smul_sub (g : E →ᴬ[ℝ] ℝ) (x y : E) (t : ℝ) :
    g (x + t • (y - x)) = g x + t * (g y - g x) := by
  have h : x + t • (y - x) = AffineMap.lineMap x y t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [h]
  change g.toAffineMap _ = _
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul,
    add_comm]
  rfl

theorem add_smul_sub_mem {A : AffineSubspace ℝ E} {x y : E} (hx : x ∈ A) (hy : y ∈ A) (t : ℝ) :
    x + t • (y - x) ∈ A := by
  have := AffineMap.lineMap_mem (Q := A) t hx hy
  rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at this

/-- An affine functional that vanishes on a set vanishes on its affine hull. -/
theorem eq_zero_of_mem_affineSpan (g : E →ᴬ[ℝ] ℝ) {S : Set E} (h : ∀ x ∈ S, g x = 0) {x : E}
    (hx : x ∈ affineSpan ℝ S) : g x = 0 :=
  AffineMap.eqOn_affineSpan (f := g.toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) h hx

/-- The points of a set where a valid inequality is tight form a face. -/
theorem isFace_setOf_eq_zero {P : Set E} (g : E →ᴬ[ℝ] ℝ) (h : ∀ x ∈ P, g x ≤ 0) :
    IsFace P {x ∈ P | g x = 0} := by
  rintro ⟨x₀, hx₀, h0⟩
  have hval : ∀ z, g z = g.contLinear z + g 0 := fun z => by
    have := g.contLinear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at this
    linarith
  refine ⟨g.contLinear, ?_⟩
  ext x
  refine and_congr_right fun hx => ⟨fun hgx y hy => ?_, fun hmax => ?_⟩
  · have h1 := h y hy
    rw [hval] at h1 hgx
    linarith
  · have h1 := h x hx
    have h2 := hmax x₀ hx₀
    rw [hval] at h1 h0 ⊢
    linarith

/-- Every nonempty face is given by a valid linear inequality. -/
theorem exists_functional_of_isFace {P F : Set E} (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) ∧ F = {x ∈ P | l x = c} := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨l, rfl⟩ := hF ⟨x₀, hx₀⟩
  refine ⟨l, l x₀, hx₀.2, ?_⟩
  ext x
  exact and_congr_right fun hx => ⟨fun h => (hx₀.2 x hx).antisymm (h x₀ hx₀.1),
    fun h y hy => h ▸ hx₀.2 y hy⟩

variable {ι : Type*} [Finite ι] {g : ι → (E →ᴬ[ℝ] ℝ)} {A : AffineSubspace ℝ E} {P F H : Set E}

/-- If all inequalities are strict at a point of `A`, then the solutions in `A` span `A`. -/
theorem affineSpan_eq_of_strict (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0})
    (h : ∃ p ∈ A, ∀ i, g i p < 0) : affineSpan ℝ P = A := by
  obtain ⟨p, hp, hpg⟩ := h
  have hpP : p ∈ P := hP ▸ ⟨hp, fun i => (hpg i).le⟩
  refine le_antisymm (affineSpan_le.2 fun x hx => (hP ▸ hx).1) fun a ha => ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i (p + t • (a - p)) < 0 := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun t : ℝ => g i (p + t • (a - p))) 0 :=
      ((g i).continuous.comp (by fun_prop)).continuousAt
    exact hc.eventually_lt continuousAt_const (by simpa using hpg i)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hmem : p + t • (a - p) ∈ P := hP ▸ ⟨add_smul_sub_mem hp ha t, fun i => (ht i).le⟩
  have h1 := add_smul_sub_mem (subset_affineSpan ℝ P hpP) (subset_affineSpan ℝ P hmem) t⁻¹
  rwa [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt ht0), add_sub_cancel] at h1

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The facet criterion**: let `P` be the set of solutions of finitely many inequalities
`g j x ≤ 0` in an affine subspace `A`. If all inequalities are strict at some point of `A`, and at
some point of `A` the inequality `i` is an equation and the others are strict, then the inequality
`i` defines a facet of `P`. -/
theorem isFacet_of_strict (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0}) (h : ∃ p ∈ A, ∀ i, g i p < 0)
    {i : ι} (hi : ∃ y ∈ A, g i y = 0 ∧ ∀ j, j ≠ i → g j y < 0) :
    IsFacet P {x ∈ P | g i x = 0} := by
  classical
  have hA := affineSpan_eq_of_strict hP h
  obtain ⟨p, hp, hpg⟩ := h
  obtain ⟨y, hy, hyi, hyg⟩ := hi
  have hpP : p ∈ P := hP ▸ ⟨hp, fun i => (hpg i).le⟩
  have hyP : y ∈ P := hP ▸ ⟨hy, fun j => if hj : j = i then (hj ▸ hyi).le else (hyg j hj).le⟩
  have hle : ∀ x ∈ P, g i x ≤ 0 := fun x hx => (hP ▸ hx).2 i
  let A' : AffineSubspace ℝ E :=
    A ⊓ (AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)).comap (g i).toAffineMap
  have hA' : ∀ x, x ∈ A' ↔ x ∈ A ∧ g i x = 0 := fun x => by
    rw [AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap, AffineSubspace.mem_mk',
      Submodule.mem_bot, vsub_eq_sub, sub_zero]
    rfl
  have hF : affineSpan ℝ {x ∈ P | g i x = 0} = A' := by
    refine affineSpan_eq_of_strict (ι := {j // j ≠ i}) (g := fun j => g j) ?_
      ⟨y, (hA' y).2 ⟨hy, hyi⟩, fun j => hyg j j.2⟩
    ext x
    have hx : x ∈ {x ∈ P | g i x = 0} ↔ (x ∈ A ∧ ∀ j, g j x ≤ 0) ∧ g i x = 0 := by
      rw [hP]
      rfl
    have hx' : x ∈ {x | x ∈ A' ∧ ∀ j : {j // j ≠ i}, g j x ≤ 0} ↔
        (x ∈ A ∧ g i x = 0) ∧ ∀ j : {j // j ≠ i}, g j x ≤ 0 := and_congr_left fun _ => hA' x
    rw [hx, hx']
    constructor
    · exact fun hx => ⟨⟨hx.1.1, hx.2⟩, fun j => hx.1.2 j⟩
    · exact fun hx => ⟨⟨hx.1.1, fun j => if hj : j = i then (hj ▸ hx.1.2).le else hx.2 ⟨j, hj⟩⟩,
        hx.1.2⟩
  refine ⟨isFace_setOf_eq_zero (g i) hle, ⟨y, hyP, hyi⟩, fun h => ?_, ?_⟩
  · have : p ∈ {x ∈ P | g i x = 0} := by rwa [h]
    exact (hpg i).ne this.2
  · let L : A.direction →ₗ[ℝ] ℝ := (g i).contLinear.toLinearMap.domRestrict A.direction
    have hL : L ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun h0 ⟨p - y, AffineSubspace.vsub_mem_direction hp hy⟩
      have h2 : (g i).contLinear (p - y) = g i p - g i y := (g i).contLinear_apply_vsub p y
      have h3 : (g i).contLinear (p - y) = 0 := h1
      have := hpg i
      linarith
    have hdir : A'.direction = (LinearMap.ker L).map A.direction.subtype := by
      ext v
      constructor
      · intro hv
        obtain ⟨a, ha, b, hb, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub ⟨y, (hA' y).2
          ⟨hy, hyi⟩⟩ v).1 hv
        rw [hA'] at ha hb
        refine ⟨⟨a -ᵥ b, AffineSubspace.vsub_mem_direction ha.1 hb.1⟩, ?_, rfl⟩
        change (g i).contLinear (a -ᵥ b) = 0
        rw [(g i).contLinear_apply_vsub, ha.2, hb.2, vsub_self]
      · rintro ⟨⟨v, hv⟩, hv0, rfl⟩
        change (g i).contLinear v = 0 at hv0
        have h1 : v +ᵥ y ∈ A' := by
          refine (hA' _).2 ⟨AffineSubspace.vadd_mem_of_mem_direction hv hy, ?_⟩
          have h2 := (g i).contLinear_apply_vsub (v +ᵥ y) y
          rw [vadd_vsub, hv0, vsub_eq_sub, hyi, sub_zero] at h2
          exact h2.symm
        have h2 := AffineSubspace.vsub_mem_direction h1 ((hA' y).2 ⟨hy, hyi⟩)
        rwa [vadd_vsub] at h2
    rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan, hF,
      hA, hdir, Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hL

/-- In every finite system of inequalities for `P`, a proper nonempty face of `P` lies in the zero
set of an inequality that is not an equation on `P`. -/
theorem exists_inequality_of_isFace (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0}) (hF : IsFace P F)
    (hne : F.Nonempty) (hFP : F ≠ P) :
    ∃ i, (∀ x ∈ F, g i x = 0) ∧ ∃ p ∈ P, g i p < 0 := by
  have hconv : Convex ℝ P := by
    have h1 : P = (A : Set E) ∩ {x | ∀ i, g i x ≤ 0} := hP
    rw [h1]
    exact A.convex.inter (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  obtain ⟨x, hx⟩ := hne.intrinsicInterior (hF.convex hconv)
  have hxF : x ∈ F := intrinsicInterior_subset hx
  have hle : ∀ i, ∀ y ∈ P, g i y ≤ 0 := fun i y hy => (hP ▸ hy).2 i
  obtain ⟨i, hi, hix⟩ : ∃ i, (∃ p ∈ P, g i p < 0) ∧ g i x = 0 := by
    by_contra hcon
    push Not at hcon
    refine hFP (hF.eq_of_mem_intrinsicInterior hxF
      (TauCeti.mem_intrinsicInterior_iff_eventually.2
        ⟨subset_affineSpan ℝ P (hF.subset hxF), ?_⟩))
    have hev : ∀ᶠ y in 𝓝 x, ∀ i, (∃ p ∈ P, g i p < 0) → g i y < 0 := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : ∃ p ∈ P, g i p < 0
      · have := ((g i).continuous.continuousAt (x := x)).eventually_lt continuousAt_const
          (lt_of_le_of_ne (hle i x (hF.subset hxF)) (hcon i hi))
        exact this.mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h => absurd h hi
    refine hev.mono fun y hy hyA => hP ▸ ⟨?_, fun i => ?_⟩
    · exact affineSpan_le.2 (fun z hz => (hP ▸ hz).1) hyA
    · by_cases hi : ∃ p ∈ P, g i p < 0
      · exact (hy i hi).le
      · push Not at hi
        exact (eq_zero_of_mem_affineSpan (g i) (fun z hz => (hle i z hz).antisymm (hi z hz)) hyA).le
  refine ⟨i, fun y hy => ?_, hi⟩
  have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g i).toAffineMap)
    (fun z hz => by simpa using hle i z (hF.subset hz)) hx (by simpa using hix) hy
  simpa using this

/-- **Every description contains the facets**: if `P` is the set of solutions of finitely many
inequalities in an affine subspace, then every facet of `P` is given by one of them. -/
theorem exists_inequality_of_isFacet (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0}) (hH : IsFacet P H) :
    ∃ i, H = {x ∈ P | g i x = 0} := by
  obtain ⟨i, hi, p, hp, hpi⟩ := exists_inequality_of_isFace hP hH.1 hH.2.1 hH.2.2.1
  have hconv : Convex ℝ P := by
    have h1 : P = (A : Set E) ∩ {x | ∀ i, g i x ≤ 0} := hP
    rw [h1]
    exact A.convex.inter (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  have hG : IsFace P {x ∈ P | g i x = 0} := isFace_setOf_eq_zero (g i) fun x hx => (hP ▸ hx).2 i
  have hsub : H ⊆ {x ∈ P | g i x = 0} := fun x hx => ⟨hH.1.subset hx, hi x hx⟩
  refine ⟨i, ?_⟩
  by_contra hne
  have h1 := affineDim_lt_of_isFace_ne (hG.convex hconv) (isFace_of_subset hH.1 hG hsub) hH.2.1 hne
  have h2 := affineDim_lt_of_isFace_ne hconv hG (hH.2.1.mono hsub) fun h => by
    have : p ∈ {x ∈ P | g i x = 0} := by rwa [h]
    exact hpi.ne this.2
  have := hH.2.2.2
  omega

/-- **The facets of an irredundant system**: if all inequalities are strict at some point of `A`,
and each inequality is the only one that is tight at some point, then the facets of `P` are the sets
`{x ∈ P | g i x = 0}`, and they are different for different `i`. -/
theorem facets_eq_of_strict (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0}) (h : ∃ p ∈ A, ∀ i, g i p < 0)
    (hi : ∀ i, ∃ y ∈ A, g i y = 0 ∧ ∀ j, j ≠ i → g j y < 0) :
    (Function.Injective fun i => {x ∈ P | g i x = 0}) ∧
      {H | IsFacet P H} = range fun i => {x ∈ P | g i x = 0} := by
  classical
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_contra hne
    obtain ⟨y, hy, hyi, hyg⟩ := hi i
    have h1 : y ∈ {x ∈ P | g i x = 0} :=
      ⟨hP ▸ ⟨hy, fun k => if hk : k = i then (hk ▸ hyi).le else (hyg k hk).le⟩, hyi⟩
    have h2 : y ∈ {x ∈ P | g j x = 0} := by
      have hij' : {x ∈ P | g i x = 0} = {x ∈ P | g j x = 0} := hij
      rwa [← hij']
    exact (hyg j (Ne.symm hne)).ne h2.2
  · ext H
    constructor
    · intro hH
      obtain ⟨i, rfl⟩ := exists_inequality_of_isFacet hP hH
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact isFacet_of_strict hP h (hi i)

/-- The number of facets of a polyhedron given by an irredundant system is the number of
inequalities. -/
theorem ncard_facets_of_strict (hP : P = {x | x ∈ A ∧ ∀ i, g i x ≤ 0})
    (h : ∃ p ∈ A, ∀ i, g i p < 0) (hi : ∀ i, ∃ y ∈ A, g i y = 0 ∧ ∀ j, j ≠ i → g j y < 0) :
    {H | IsFacet P H}.ncard = Nat.card ι := by
  obtain ⟨hinj, heq⟩ := facets_eq_of_strict hP h hi
  rw [heq, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ]

/-! ### Uniqueness of the inequality of a facet -/

omit [Finite ι] in
/-- A facet and one further point of `P` span the affine hull of `P`. -/
theorem affineSpan_insert_facet (hH : IsFacet P H) {p : E} (hp : p ∈ P) (hpH : p ∉ H) :
    affineSpan ℝ (insert p H) = affineSpan ℝ P := by
  have hle : affineSpan ℝ (insert p H) ≤ affineSpan ℝ P :=
    affineSpan_mono ℝ (insert_subset hp hH.1.subset)
  have hlt : affineSpan ℝ H < affineSpan ℝ (insert p H) := by
    refine lt_of_le_of_ne (affineSpan_mono ℝ (subset_insert p H)) fun h => hpH ?_
    rw [← inter_affineSpan_eq hH.1, h]
    exact ⟨hp, subset_affineSpan ℝ _ (mem_insert p H)⟩
  have hne : (affineSpan ℝ H : Set E).Nonempty := (affineSpan_nonempty ℝ).2 hH.2.1
  have h1 := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hlt hne)
  have h2 := hH.2.2.2
  rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan] at h2
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ((affineSpan_nonempty ℝ).2 ⟨p, mem_insert p H⟩) hle
  exact Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) (by omega)

omit [Finite ι] in
/-- **The inequality of a facet is unique up to a positive factor**: if two valid inequalities
`h x ≤ 0` and `h' x ≤ 0` of `P` define the same facet, then `h'` is a positive multiple of `h` on
the affine hull of `P`. -/
theorem eq_smul_of_isFacet (hH : IsFacet P H) {h h' : E →ᴬ[ℝ] ℝ} (hh : ∀ x ∈ P, h x ≤ 0)
    (hh' : ∀ x ∈ P, h' x ≤ 0) (hH1 : H = {x ∈ P | h x = 0}) (hH2 : H = {x ∈ P | h' x = 0}) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ affineSpan ℝ P, h' x = t * h x := by
  obtain ⟨p, hp, hpH⟩ : ∃ p ∈ P, p ∉ H := by
    by_contra hcon
    push Not at hcon
    exact hH.2.2.1 (hH.1.subset.antisymm hcon)
  have h1 : h p < 0 := lt_of_le_of_ne (hh p hp) fun h0 => hpH (hH1 ▸ ⟨hp, h0⟩)
  have h2 : h' p < 0 := lt_of_le_of_ne (hh' p hp) fun h0 => hpH (hH2 ▸ ⟨hp, h0⟩)
  refine ⟨h' p / h p, div_pos_of_neg_of_neg h2 h1, fun x hx => ?_⟩
  rw [← affineSpan_insert_facet hH hp hpH] at hx
  have h3 := eq_zero_of_mem_affineSpan (h' - (h' p / h p) • h) (fun y hy => ?_) hx
  · have h4 : h' x - h' p / h p * h x = 0 := h3
    linarith
  · change h' y - h' p / h p * h y = 0
    rcases mem_insert_iff.1 hy with rfl | hy
    · rw [div_mul_cancel₀ _ h1.ne, sub_self]
    · rw [(hH1 ▸ hy : y ∈ {x ∈ P | h x = 0}).2, (hH2 ▸ hy : y ∈ {x ∈ P | h' x = 0}).2, mul_zero,
        sub_zero]

/-! ### One inequality for each facet -/

omit [Finite ι] in
/-- **Every nonempty convex polyhedron has an irredundant system of inequalities in its affine
hull**: there is a point where all inequalities are strict, and for each inequality there is a point
of the polyhedron where only this one is tight. By `facets_eq_of_strict` the inequalities correspond
to the facets. -/
theorem exists_irredundant_system (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → (E →ᴬ[ℝ] ℝ)),
      P = {x | x ∈ affineSpan ℝ P ∧ ∀ i, g i x ≤ 0} ∧ (∃ p ∈ affineSpan ℝ P, ∀ i, g i p < 0) ∧
        ∀ i, ∃ y ∈ affineSpan ℝ P, g i y = 0 ∧ ∀ j, j ≠ i → g j y < 0 := by
  classical
  obtain ⟨n, g, hg⟩ := TauCeti.isConvexPolyhedron_iff.1 hP
  have hex : ∃ J : Finset (Fin n), P = {x | x ∈ affineSpan ℝ P ∧ ∀ i ∈ J, g i x ≤ 0} := by
    refine ⟨Finset.univ, Subset.antisymm (fun x hx => ⟨subset_affineSpan ℝ P hx, fun i _ => ?_⟩)
      fun x hx => ?_⟩
    · rw [hg] at hx
      exact hx i
    · rw [hg]
      exact fun i => hx.2 i (Finset.mem_univ i)
  obtain ⟨J, hJ⟩ := exists_minimal_of_wellFoundedLT _ hex
  have hJP := hJ.1
  -- each inequality of a minimal system is violated by a point that satisfies the others
  have hviol : ∀ i ∈ J, ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J, j ≠ i → g j z ≤ 0) ∧ 0 < g i z := by
    intro i hi
    by_contra hcon
    push Not at hcon
    have h1 : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J.erase i, g j x ≤ 0} := by
      refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
      · rw [hJP] at hx
        exact ⟨hx.1, fun j hj => hx.2 j (Finset.mem_of_mem_erase hj)⟩
      · have h2 := hcon x hx.1 fun j hj hji => hx.2 j (Finset.mem_erase.2 ⟨hji, hj⟩)
        rw [hJP]
        exact ⟨hx.1, fun j hj => if hji : j = i then hji ▸ h2 else
          hx.2 j (Finset.mem_erase.2 ⟨hji, hj⟩)⟩
    exact Finset.notMem_erase i J (hJ.2 h1 (Finset.erase_subset i J) hi)
  have hle : ∀ i ∈ J, ∀ x ∈ P, g i x ≤ 0 := fun i hi x hx => (hJP ▸ hx).2 i hi
  obtain ⟨p, hp⟩ := hne.intrinsicInterior hP.convex
  have hpP : p ∈ P := intrinsicInterior_subset hp
  have hpg : ∀ i ∈ J, g i p < 0 := by
    intro i hi
    refine lt_of_le_of_ne (hle i hi p hpP) fun h0 => ?_
    obtain ⟨z, hz, -, hzi⟩ := hviol i hi
    refine hzi.ne' (eq_zero_of_mem_affineSpan (g i) (fun y hy => ?_) hz)
    have := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g i).toAffineMap)
      (fun z hz => by simpa using hle i hi z hz) hp (by simpa using h0) hy
    simpa using this
  have hpA := subset_affineSpan ℝ P hpP
  refine ⟨J, inferInstance, fun i => g i, ?_, ⟨p, hpA, fun i => hpg i i.2⟩, fun i => ?_⟩
  · conv_lhs => rw [hJP]
    ext x
    exact and_congr_right fun _ => ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
  · obtain ⟨z, hz, hzg, hzi⟩ := hviol i i.2
    have hp0 := hpg i i.2
    have hd : 0 < g i z - g i p := by linarith
    refine ⟨p + (-g i p / (g i z - g i p)) • (z - p), add_smul_sub_mem hpA hz _, ?_,
      fun j hj => ?_⟩
    · rw [affine_add_smul_sub, div_mul_cancel₀ _ hd.ne']
      ring
    · have ht0 : 0 < -g i p / (g i z - g i p) := div_pos (by linarith) hd
      have ht1 : -g i p / (g i z - g i p) < 1 := by
        rw [div_lt_one hd]
        linarith
      rw [affine_add_smul_sub]
      have h1 := hpg j j.2
      have h2 := hzg j j.2 fun h => hj (Subtype.ext h)
      nlinarith

omit [Finite ι] in
/-- **A polyhedron is given by its affine hull and one inequality for each facet** (G. M. Ziegler,
*Lectures on Polytopes*, Theorem 2.15(7)): if for every facet `H` of the convex polyhedron `P` an
inequality `h H x ≤ 0` is chosen that is valid for `P` and tight exactly on `H`, then `P` consists
of the points of its affine hull that satisfy all of them. -/
theorem eq_setOf_facet_inequalities (hP : TauCeti.IsConvexPolyhedron P)
    {h : {H // IsFacet P H} → (E →ᴬ[ℝ] ℝ)} (hle : ∀ H, ∀ x ∈ P, h H x ≤ 0)
    (heq : ∀ H, H.1 = {x ∈ P | h H x = 0}) :
    P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, h H x ≤ 0} := by
  refine Subset.antisymm (fun x hx => ⟨subset_affineSpan ℝ P hx, fun H => hle H x hx⟩) ?_
  rintro x ⟨hx, hxh⟩
  have hne : P.Nonempty := (affineSpan_nonempty ℝ).1 ⟨x, hx⟩
  obtain ⟨ι, _, g, hg, hp, hy⟩ := exists_irredundant_system hP hne
  rw [hg]
  refine ⟨hx, fun i => ?_⟩
  have hH := isFacet_of_strict hg hp (hy i)
  obtain ⟨t, ht, h1⟩ := eq_smul_of_isFacet hH (hle ⟨_, hH⟩) (fun x hx => (hg ▸ hx).2 i)
    (heq ⟨_, hH⟩) rfl
  rw [h1 x hx]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (hxh ⟨_, hH⟩)

omit [Finite ι] in
/-- **No facet inequality can be omitted** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
2.15(7)): in the description of `eq_setOf_facet_inequalities` there is for every facet `H₀` a point
of the affine hull of `P` that violates the inequality of `H₀` and satisfies those of all other
facets. -/
theorem exists_violated_facet_inequality (hP : TauCeti.IsConvexPolyhedron P)
    {h : {H // IsFacet P H} → (E →ᴬ[ℝ] ℝ)} (hle : ∀ H, ∀ x ∈ P, h H x ≤ 0)
    (heq : ∀ H, H.1 = {x ∈ P | h H x = 0}) (H₀ : {H // IsFacet P H}) :
    ∃ x ∈ affineSpan ℝ P, 0 < h H₀ x ∧ ∀ H, H ≠ H₀ → h H x < 0 := by
  have hfin' : {H | IsFacet P H}.Finite := hP.finite_setOf_isExposed.subset fun H hH => hH.1
  have hfin : Finite {H // IsFacet P H} := hfin'.to_subtype
  obtain ⟨p, hp, hpH⟩ : ∃ p ∈ P, p ∉ H₀.1 := by
    by_contra hcon
    push Not at hcon
    exact H₀.2.2.2.1 (H₀.2.1.subset.antisymm hcon)
  obtain ⟨y, hy⟩ := H₀.2.2.1.intrinsicInterior (H₀.2.1.convex hP.convex)
  have hyH : y ∈ H₀.1 := intrinsicInterior_subset hy
  have hyP : y ∈ P := H₀.2.1.subset hyH
  have hy0 : h H₀ y = 0 := (heq H₀ ▸ hyH : y ∈ {x ∈ P | h H₀ x = 0}).2
  have hp0 : h H₀ p < 0 := lt_of_le_of_ne (hle H₀ p hp) fun h0 => hpH (by
    rw [heq H₀]
    exact ⟨hp, h0⟩)
  have hyH' : ∀ H, H ≠ H₀ → h H y < 0 := by
    intro H hH
    refine lt_of_le_of_ne (hle H y hyP) fun h0 => hH (Subtype.ext ?_)
    have hyF : y ∈ H.1 := by
      rw [heq H]
      exact ⟨hyP, h0⟩
    -- the facet `H` meets the relative interior of `H₀`, so it contains `H₀`
    have hsub : H₀.1 ⊆ H.1 := by
      have h1 : IsFace H₀.1 (H₀.1 ∩ H.1) :=
        isFace_of_subset (H₀.2.1.inter H.2.1) H₀.2.1 inter_subset_left
      exact inter_eq_left.1 (h1.eq_of_mem_intrinsicInterior ⟨hyH, hyF⟩ hy)
    by_contra hne
    have h1 := affineDim_lt_of_isFace_ne (H.2.1.convex hP.convex)
      (isFace_of_subset H₀.2.1 H.2.1 hsub) H₀.2.2.1 (Ne.symm hne)
    have h2 := H.2.2.2.2
    have h3 := H₀.2.2.2.2
    omega
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ H, H ≠ H₀ → h H (y + (-t) • (p - y)) < 0 := by
    refine eventually_all.2 fun H => ?_
    by_cases hH : H = H₀
    · exact Eventually.of_forall fun t h => absurd hH h
    · have hc : ContinuousAt (fun t : ℝ => h H (y + (-t) • (p - y))) 0 :=
        ((h H).continuous.comp (by fun_prop)).continuousAt
      exact (hc.eventually_lt continuousAt_const (by simpa using hyH' H hH)).mono fun t ht _ => ht
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨y + (-t) • (p - y),
    add_smul_sub_mem (subset_affineSpan ℝ P hyP) (subset_affineSpan ℝ P hp) _, ?_, ht⟩
  rw [affine_add_smul_sub, hy0]
  have : 0 < t := ht0
  nlinarith

omit [Finite ι] in
/-- **The facet description of a convex polyhedron**: linear functionals and right-hand sides, one
for each facet, such that `P` is the set of the points of its affine hull that satisfy the
inequalities, and the facet is where its inequality is tight. -/
theorem exists_facet_inequalities (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ (l : {H // IsFacet P H} → StrongDual ℝ E) (c : {H // IsFacet P H} → ℝ),
      (∀ H, H.1 = {x ∈ P | l H x = c H}) ∧
        P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, l H x ≤ c H} := by
  choose l c hle heq using fun H : {H // IsFacet P H} => exists_functional_of_isFace H.2.1 H.2.2.1
  refine ⟨l, c, heq, ?_⟩
  have := eq_setOf_facet_inequalities hP (h := fun H => functionalSub (l H) (c H))
    (fun H x hx => by simpa using hle H x hx)
    (fun H => (heq H).trans (by
      ext x
      simp [sub_eq_zero]))
  simpa using this

omit [Finite ι] in
/-- The facet description of a convex polyhedron with interior points: one half-space for each
facet. -/
theorem exists_facet_inequalities_of_interior (hP : TauCeti.IsConvexPolyhedron P)
    (hint : (interior P).Nonempty) :
    ∃ (l : {H // IsFacet P H} → StrongDual ℝ E) (c : {H // IsFacet P H} → ℝ),
      (∀ H, H.1 = {x ∈ P | l H x = c H}) ∧ P = {x | ∀ H, l H x ≤ c H} := by
  obtain ⟨l, c, h1, h2⟩ := exists_facet_inequalities hP
  refine ⟨l, c, h1, ?_⟩
  have h3 : affineSpan ℝ P = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hint.mono (interior_mono (subset_convexHull ℝ P)))
  rw [h3] at h2
  simpa using h2

end FiniteDimensional

end TopComb.Polytopes
