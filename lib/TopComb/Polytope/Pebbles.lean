module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import TauCeti.Analysis.Convex.Extreme

/-!
# Pebble families of polytopes

A family `p : ι → E` is a *pebble family* for a set `V` (`IsPebbleFamily V p`) if no simplex
spanned by points of `V` contains two of its points. De Loera, Peterson and Su (*A polytopal
generalization of Sperner's lemma*, J. Combin. Theory Ser. A 100 (2002)) use pebble sets to count
the rainbow facets of a Sperner colored triangulation of a polytope; this count is Theorem 4.1 of
arXiv:1701.04955.

`exists_pebbles`: a polytope `P` of dimension `e` with `n` vertices carries a pebble family of
`n - e` points of `P`, avoiding any prescribed finite family of affine subspaces none of which
contains `P`. The proof is an induction on the dimension. For a facet `H` of `P` the induction
hypothesis gives `m - e + 1` pebbles `Q i` of `H`, where `m` is the number of vertices of `H`,
generic with respect to the affine spans of vertex sets of `H`. Fix one of them, `q₀ = Q i₀`, and
a vertex `w₀` off `H`. The pebbles of `P` are the points `(1 - ε) w + ε q₀` for the vertices `w`
off `H`, and the points `(1 - ε) Q i + ε w₀` for `i ≠ i₀`, with `ε > 0` small. Barycentric
coordinates show that a simplex containing two of these points would contain `q₀` together with
another pebble of `H`, or would have too many vertices.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

namespace TopComb.Polytope

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family of points is a *pebble family* for `V` if no simplex spanned by an affinely
independent finite subset of `V` contains two of its points. -/
def IsPebbleFamily {ι : Type*} (V : Set E) (p : ι → E) : Prop :=
  ∀ S : Finset E, (S : Set E) ⊆ V → AffineIndependent ℝ ((↑) : S → E) →
    ∀ i j, p i ∈ convexHull ℝ (S : Set E) → p j ∈ convexHull ℝ (S : Set E) → i = j

/-! ### Points near a point off a closed set or an affine subspace -/

omit [FiniteDimensional ℝ E] in
/-- Points of a segment close enough to an endpoint off a closed set lie off that set. -/
theorem eventually_lineMap_notMem_of_isClosed {C : Set E} (hC : IsClosed C) {a : E}
    (ha : a ∉ C) (b : E) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AffineMap.lineMap a b ε ∉ C := by
  have hcont : Continuous fun ε : ℝ => AffineMap.lineMap a b ε := AffineMap.lineMap_continuous
  have hmem : Cᶜ ∈ 𝓝 (AffineMap.lineMap a b (0 : ℝ)) := by
    rw [AffineMap.lineMap_apply_zero]; exact hC.isOpen_compl.mem_nhds ha
  exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_mem hmem)

/-- If one endpoint of a segment lies off an affine subspace, the points of the segment close
enough to its first endpoint, other than that endpoint, lie off the subspace. -/
theorem eventually_lineMap_notMem (L : AffineSubspace ℝ E) {a b : E} (h : a ∉ L ∨ b ∉ L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), AffineMap.lineMap a b ε ∉ L := by
  by_cases ha : a ∈ L
  · have hb : b ∉ L := h.resolve_left (not_not_intro ha)
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) hmem => hb ?_
    have hdir : AffineMap.lineMap a b ε -ᵥ a ∈ L.direction := L.vsub_mem_direction hmem ha
    rw [AffineMap.lineMap_vsub_left] at hdir
    have hba : b -ᵥ a ∈ L.direction := by
      have := L.direction.smul_mem ε⁻¹ hdir
      rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this
    simpa using L.vadd_mem_of_mem_direction hba ha
  · exact eventually_lineMap_notMem_of_isClosed L.isClosed_of_finiteDimensional ha b

/-! ### Barycentric coordinates -/

omit [FiniteDimensional ℝ E] in
/-- If `(1 - ε) w + ε q` lies in the convex hull of `S ∋ w`, then `q` has affine coordinates
with respect to `S` that are nonnegative away from `w`. -/
theorem exists_weights_of_lineMap_mem {S : Finset E} {w q : E} (hw : w ∈ S) {ε : ℝ}
    (hε : 0 < ε) (h : AffineMap.lineMap w q ε ∈ convexHull ℝ (S : Set E)) :
    ∃ ν : E → ℝ, (∀ s ∈ S, s ≠ w → 0 ≤ ν s) ∧ ∑ s ∈ S, ν s = 1 ∧ ∑ s ∈ S, ν s • s = q := by
  classical
  obtain ⟨μ, hμ0, hμ1, hμx⟩ := Finset.mem_convexHull'.mp h
  refine ⟨fun s => ε⁻¹ * μ s - ε⁻¹ * (1 - ε) * (if s = w then 1 else 0), ?_, ?_, ?_⟩
  · intro s hs hsw
    simp only [hsw, ite_false, mul_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (hμ0 s hs)
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, Finset.sum_ite_eq' S w,
      ite_eq_left hw]
    field_simp
    ring
  · have hsum : ∑ s ∈ S, (ε⁻¹ * μ s - ε⁻¹ * (1 - ε) * (if s = w then 1 else 0)) • s =
        ε⁻¹ • ∑ s ∈ S, μ s • s - (ε⁻¹ * (1 - ε)) • w := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left hw]
    rw [hsum, hμx, AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul, mul_smul]
    abel

omit [FiniteDimensional ℝ E] in
/-- A point of the affine span of a finite set is an affine combination of its points. -/
theorem exists_weights_of_mem_affineSpan {T : Finset E} {q : E}
    (hq : q ∈ affineSpan ℝ (T : Set E)) :
    ∃ ν : E → ℝ, ∑ s ∈ T, ν s = 1 ∧ ∑ s ∈ T, ν s • s = q := by
  classical
  have hrange : Set.range ((↑) : T → E) = (T : Set E) := by ext x; simp
  rw [← hrange] at hq
  obtain ⟨w, hw1, hwq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hq
  refine ⟨fun x => if hx : x ∈ T then w ⟨x, hx⟩ else 0, ?_, ?_⟩
  · rw [← Finset.sum_attach, ← hw1, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ => dite_eq_left x.2
  · rw [hwq, Finset.affineCombination_eq_linear_combination _ _ _ hw1, ← Finset.sum_attach,
      Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]

/-! ### Dimension counts -/

private theorem range_coe_finset {α : Type*} (T : Finset α) :
    Set.range ((↑) : T → α) = (T : Set α) := by
  ext x; simp

omit [FiniteDimensional ℝ E] in
private theorem vectorSpan_convexHull_eq (s : Set E) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- An affinely independent finite subset of `P` has at most `dim P + 1` points. -/
theorem card_le_affineDim_add_one {P : Set E} {S : Finset E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) (hSP : (S : Set E) ⊆ P) :
    S.card ≤ Convex.affineDim P + 1 := by
  have h := hS.card_le_finrank_succ
  rw [Fintype.card_coe, range_coe_finset] at h
  exact h.trans (Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono ℝ hSP)) 1)

omit [FiniteDimensional ℝ E] in
/-- A nonempty affinely independent finite set spanning the affine span of `H` has
`dim H + 1` points. -/
theorem card_eq_affineDim_add_one {T : Finset E} {H : Set E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hTne : T.Nonempty)
    (hspan : affineSpan ℝ (T : Set E) = affineSpan ℝ H) :
    T.card = Convex.affineDim H + 1 := by
  have : Nonempty T := hTne.to_subtype
  have h := hT.finrank_vectorSpan_add_one
  rw [Fintype.card_coe, range_coe_finset] at h
  rw [← h, Convex.affineDim_def, ← direction_affineSpan ℝ (T : Set E), hspan, direction_affineSpan]

omit [FiniteDimensional ℝ E] in
/-- A nonempty polytope of dimension `e` has more than `e` vertices. -/
theorem affineDim_lt_ncard_extremePoints {P : Set E} (hP : Convex.IsPolytope P)
    (hne : P.Nonempty) : Convex.affineDim P < (P.extremePoints ℝ).ncard := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset E, (F : Set E) = P.extremePoints ℝ :=
    ⟨hP.extremePoints_finite.toFinset, hP.extremePoints_finite.coe_toFinset⟩
  have hPF : P = convexHull ℝ (F : Set E) := by rw [hF]; exact hP.convexHull_extremePoints
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hPF, h, Finset.coe_empty, convexHull_empty] at hne
    exact Set.not_nonempty_empty hne
  have hcard : F.card = (F.card - 1) + 1 := (Nat.sub_add_cancel hFne.card_pos).symm
  have h := finrank_vectorSpan_image_finset_le ℝ (id : E → E) F hcard
  rw [Finset.image_id] at h
  have hdim : Convex.affineDim P ≤ F.card - 1 := by
    rw [Convex.affineDim_def, hPF, vectorSpan_convexHull_eq]; exact h
  rw [← hF, Set.ncard_coe_finset]
  have := hFne.card_pos
  omega

/-- If `H ⊆ P` has codimension one in `P` and an affine subspace `L` contains `H` and a point of
`P` off the affine span of `H`, then `L` contains `P`. -/
theorem affineSpan_le_of_affineDim_add_one {P H : Set E} {L : AffineSubspace ℝ E}
    (hHP : H ⊆ P) (hHne : H.Nonempty)
    (hdim : Convex.affineDim H + 1 = Convex.affineDim P) {w : E} (hwP : w ∈ P)
    (hwH : w ∉ affineSpan ℝ H) (hHL : affineSpan ℝ H ≤ L) (hwL : w ∈ L) :
    affineSpan ℝ P ≤ L := by
  set A := affineSpan ℝ (insert w H)
  have hHA : affineSpan ℝ H < A := by
    refine lt_of_le_of_ne (affineSpan_mono ℝ (subset_insert w H)) fun heq => hwH ?_
    rw [heq]; exact subset_affineSpan ℝ _ (mem_insert w H)
  have hAP : A ≤ affineSpan ℝ P := affineSpan_mono ℝ (insert_subset hwP hHP)
  have h1 := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty hHA (hHne.mono (subset_affineSpan ℝ H)))
  have h2 := Submodule.finrank_mono (AffineSubspace.direction_le hAP)
  rw [direction_affineSpan] at h1
  rw [direction_affineSpan ℝ P] at h2
  rw [Convex.affineDim_def, Convex.affineDim_def] at hdim
  have hdir : A.direction = (affineSpan ℝ P).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAP)
      (by rw [direction_affineSpan ℝ P]; omega)
  have hAeq : A = affineSpan ℝ P := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨w, subset_affineSpan ℝ _ (mem_insert w H)⟩ hAP
  rw [← hAeq]
  exact affineSpan_le.mpr (insert_subset hwL ((subset_affineSpan ℝ H).trans hHL))

/-! ### Existence of pebble families -/

omit [FiniteDimensional ℝ E] in
/-- A vertex of a convex set is not in the convex hull of the other vertices. -/
theorem notMem_convexHull_erase [DecidableEq E] {P : Set E} (hconv : Convex ℝ P) {V : Finset E}
    (hV : (V : Set E) = P.extremePoints ℝ) {w : E} (hw : w ∈ V) :
    w ∉ convexHull ℝ ((V.erase w : Finset E) : Set E) := by
  classical
  intro hmem
  have hsub : convexHull ℝ ((V.erase w : Finset E) : Set E) ⊆ P :=
    convexHull_min (fun x hx => by
      have hxV : x ∈ (V : Set E) := Finset.mem_of_mem_erase hx
      rw [hV] at hxV; exact extremePoints_subset hxV) hconv
  have hext : w ∈ (convexHull ℝ ((V.erase w : Finset E) : Set E)).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset hsub
      ⟨hmem, by rw [← hV]; exact hw⟩
  have := extremePoints_convexHull_subset hext
  simp at this

/-- **Pebble families.** A nonempty polytope `P` of dimension `e` with `n` vertices carries a
pebble family of `n - e` points of `P`, avoiding every affine subspace of a finite family none of
whose members contains `P`. -/
theorem exists_pebbles (e : ℕ) {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty)
    (hdim : Convex.affineDim P = e) {𝓛 : Set (AffineSubspace ℝ E)} (h𝓛 : 𝓛.Finite)
    (hgen : ∀ L ∈ 𝓛, ¬ affineSpan ℝ P ≤ L) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → E),
      Fintype.card ι + e = (P.extremePoints ℝ).ncard ∧ (∀ i, p i ∈ P) ∧
      (∀ i, ∀ L ∈ 𝓛, p i ∉ L) ∧ IsPebbleFamily (P.extremePoints ℝ) p := by
  induction e generalizing P 𝓛 with
  | zero =>
    obtain ⟨v, hv⟩ := hne
    have hPv : P = {v} :=
      (Convex.affineDim_eq_zero_iff_subsingleton.mp hdim).eq_singleton_of_mem hv
    refine ⟨PUnit.{u + 1}, inferInstance, fun _ => v, ?_, fun _ => hv, ?_,
      fun _ _ _ i j _ _ => Subsingleton.elim i j⟩
    · rw [hPv, extremePoints_singleton, Set.ncard_singleton]; rfl
    · intro _ L hL hvL
      exact hgen L hL (by rw [hPv]; exact affineSpan_le.mpr (singleton_subset_iff.mpr hvL))
  | succ e ih =>
    classical
    have hconv : Convex ℝ P := hP.convex
    -- the vertices of `P`
    obtain ⟨Vf, hVf⟩ : ∃ V : Finset E, (V : Set E) = P.extremePoints ℝ :=
      ⟨hP.extremePoints_finite.toFinset, hP.extremePoints_finite.coe_toFinset⟩
    have hPV : P = convexHull ℝ (Vf : Set E) := by rw [hVf]; exact hP.convexHull_extremePoints
    have hVP : (Vf : Set E) ⊆ P := by rw [hVf]; exact extremePoints_subset
    -- a facet `H` of `P`, exposed by `l`
    obtain ⟨v, hv⟩ : Vf.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [hPV, h, Finset.coe_empty, convexHull_empty] at hne
      exact Set.not_nonempty_empty hne
    have hvext : v ∈ P.extremePoints ℝ := by rw [← hVf]; exact hv
    have hvface : Convex.IsFace P {v} := (hP.isFace_iff_convex_and_isExtreme).mpr
      ⟨convex_singleton v, isExtreme_singleton.mpr hvext⟩
    have hvP : ({v} : Set E) ≠ P := by
      intro h; rw [← h, Convex.affineDim_singleton] at hdim; exact Nat.succ_ne_zero e hdim.symm
    obtain ⟨H, ⟨hHface, hHne, hHP, hHdim⟩, -⟩ :=
      Convex.exists_isFacet_superset hP hvface (singleton_nonempty v) hvP
    have hHdim' : Convex.affineDim H = e := by omega
    have hHpoly : Convex.IsPolytope H := hP.of_isFace hHface
    have hHsub : H ⊆ P := hHface.subset
    obtain ⟨l, hl⟩ := hHface hHne
    have hmaxH : ∀ x ∈ H, ∀ y ∈ P, l y ≤ l x := by
      intro x hx; rw [hl] at hx; exact hx.2
    have hltH : ∀ x ∈ H, ∀ w ∈ P, w ∉ H → l w < l x := by
      intro x hx w hwP hwH
      by_contra hle
      push Not at hle
      apply hwH
      rw [hl]
      exact ⟨hwP, fun y hy => (hmaxH x hx y hy).trans hle⟩
    obtain ⟨h₀, hh₀⟩ := hHne
    have hnotspan : ∀ w ∈ P, w ∉ H → w ∉ affineSpan ℝ H := by
      intro w hwP hwH hwspan
      have heqOn : Set.EqOn (l.toLinearMap.toAffineMap : E →ᵃ[ℝ] ℝ)
          (AffineMap.const ℝ E (l h₀)) H := by
        intro x hx
        exact le_antisymm (hmaxH h₀ hh₀ x (hHsub hx)) (hmaxH x hx h₀ (hHsub hh₀))
      have := AffineMap.eqOn_affineSpan heqOn hwspan
      simp only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe,
        AffineMap.const_apply] at this
      exact (hltH h₀ hh₀ w hwP hwH).ne this
    have hVH : H.extremePoints ℝ = P.extremePoints ℝ ∩ H := hHface.extremePoints_eq
    -- the subspaces to avoid in `H`
    set 𝓛H : Set (AffineSubspace ℝ E) := {L ∈ 𝓛 | ¬ affineSpan ℝ H ≤ L} ∪
      (fun T => affineSpan ℝ T) ''
        {T | T ⊆ P.extremePoints ℝ ∩ H ∧ affineSpan ℝ T ≠ affineSpan ℝ H} with h𝓛Hdef
    have h𝓛H : 𝓛H.Finite :=
      (h𝓛.subset (sep_subset _ _)).union
        (((hP.extremePoints_finite.subset inter_subset_left).finite_subsets.subset
          (fun T hT => hT.1 : {T : Set E | T ⊆ P.extremePoints ℝ ∩ H ∧
            affineSpan ℝ T ≠ affineSpan ℝ H} ⊆ {T | T ⊆ P.extremePoints ℝ ∩ H})).image _)
    have hgenH : ∀ L ∈ 𝓛H, ¬ affineSpan ℝ H ≤ L := by
      rintro L (hL | ⟨T, ⟨hTV, hTne⟩, rfl⟩)
      · exact hL.2
      · exact fun hle => hTne (le_antisymm (affineSpan_mono ℝ (hTV.trans inter_subset_right)) hle)
    obtain ⟨ι, _, Q, hcardH, hQH, hQgen, hQpeb⟩ := ih hHpoly ⟨h₀, hh₀⟩ hHdim' h𝓛H hgenH
    have hdimlt := affineDim_lt_ncard_extremePoints hHpoly ⟨h₀, hh₀⟩
    have hcardpos : 0 < Fintype.card ι := by omega
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hcardpos
    set q₀ := Q i₀ with hq₀def
    have hq₀H : q₀ ∈ H := hQH i₀
    -- the vertices off `H`
    set Wf := Vf.filter (· ∉ H) with hWfdef
    have hWf : ∀ {w}, w ∈ Wf ↔ w ∈ Vf ∧ w ∉ H := by intro w; simp [Wf]
    obtain ⟨w₀, hw₀⟩ : Wf.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hHP
      refine Subset.antisymm hHsub ?_
      rw [hPV]
      refine convexHull_min (fun x hx => ?_) (hHface.convex hconv)
      by_contra hxH
      have hxW : x ∈ Wf := hWf.mpr ⟨hx, hxH⟩
      rw [h] at hxW
      simp at hxW
    have hw₀P : w₀ ∈ P := hVP (hWf.mp hw₀).1
    have hw₀H : w₀ ∉ H := (hWf.mp hw₀).2
    -- genericity in `P`
    have hWnotin : ∀ L ∈ 𝓛, affineSpan ℝ H ≤ L → ∀ w ∈ P, w ∉ H → w ∉ L :=
      fun L hL hHL w hwP hwH hwL => hgen L hL (affineSpan_le_of_affineDim_add_one hHsub
        ⟨h₀, hh₀⟩ (by omega) hwP (hnotspan w hwP hwH) hHL hwL)
    have hQnotin : ∀ L ∈ 𝓛, ¬ affineSpan ℝ H ≤ L → ∀ i, Q i ∉ L :=
      fun L hL hHL i => hQgen i L (Or.inl ⟨hL, hHL⟩)
    -- the choice of `ε`
    have hclosed : ∀ S : Finset E, IsClosed (convexHull ℝ (S : Set E)) :=
      fun S => S.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    have hE0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
    have hE1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ Wf,
        AffineMap.lineMap w q₀ ε ∉ convexHull ℝ ((Vf.erase w : Finset E) : Set E) :=
      (Filter.eventually_all_finset Wf).mpr fun w hw =>
        eventually_lineMap_notMem_of_isClosed (hclosed _)
          (notMem_convexHull_erase hconv hVf (hWf.mp hw).1) q₀
    have hE2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ S ∈ Vf.powerset,
        Q i ∉ convexHull ℝ (S : Set E) →
          AffineMap.lineMap (Q i) w₀ ε ∉ convexHull ℝ (S : Set E) := by
      refine Filter.eventually_all.mpr fun i => (Filter.eventually_all_finset _).mpr
        fun S _ => ?_
      by_cases hQ : Q i ∈ convexHull ℝ (S : Set E)
      · exact Filter.Eventually.of_forall fun _ h => absurd hQ h
      · exact (eventually_lineMap_notMem_of_isClosed (hclosed S) hQ w₀).mono fun _ h _ => h
    have hE3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ Wf, ∀ L ∈ 𝓛, AffineMap.lineMap w q₀ ε ∉ L := by
      refine (Filter.eventually_all_finset Wf).mpr fun w hw =>
        (Filter.eventually_all_finite h𝓛).mpr fun L hL => eventually_lineMap_notMem L ?_
      by_cases hHL : affineSpan ℝ H ≤ L
      · exact Or.inl (hWnotin L hL hHL w (hVP (hWf.mp hw).1) (hWf.mp hw).2)
      · exact Or.inr (hQnotin L hL hHL i₀)
    have hE4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ L ∈ 𝓛, AffineMap.lineMap (Q i) w₀ ε ∉ L := by
      refine Filter.eventually_all.mpr fun i =>
        (Filter.eventually_all_finite h𝓛).mpr fun L hL => eventually_lineMap_notMem L ?_
      by_cases hHL : affineSpan ℝ H ≤ L
      · exact Or.inr (hWnotin L hL hHL w₀ hw₀P hw₀H)
      · exact Or.inl (hQnotin L hL hHL i)
    obtain ⟨ε, hε0, hε1, hε1', hε2, hε3, hε4⟩ :=
      (eventually_mem_nhdsWithin.and (hE0.and (hE1.and (hE2.and (hE3.and hE4))))).exists
    have hε0' : (0 : ℝ) < ε := hε0
    have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0'.le, hε1.le⟩
    -- the pebbles
    let p : {w // w ∈ Wf} ⊕ {i : ι // i ≠ i₀} → E :=
      Sum.elim (fun w => AffineMap.lineMap (w : E) q₀ ε) (fun i => AffineMap.lineMap (Q i) w₀ ε)
    refine ⟨{w // w ∈ Wf} ⊕ {i : ι // i ≠ i₀}, inferInstance, p, ?_, ?_, ?_, ?_⟩
    · -- the count
      have hcardne : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hVHf : ((Vf.filter (· ∈ H) : Finset E) : Set E) = P.extremePoints ℝ ∩ H := by
        rw [Finset.coe_filter, ← hVf]; rfl
      have hncardH : (H.extremePoints ℝ).ncard = (Vf.filter (· ∈ H)).card := by
        rw [hVH, ← hVHf, Set.ncard_coe_finset]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Vf) (fun x => x ∈ H)
      rw [Fintype.card_sum, Fintype.card_coe, hcardne, ← hVf, Set.ncard_coe_finset]
      rw [hncardH] at hcardH
      have hWcard : Wf.card = (Vf.filter (fun x => ¬ x ∈ H)).card := rfl
      omega
    · -- the pebbles lie in `P`
      rintro (⟨w, hw⟩ | ⟨i, -⟩)
      · exact hconv.lineMap_mem (hVP (hWf.mp hw).1) (hHsub hq₀H) hεI
      · exact hconv.lineMap_mem (hHsub (hQH i)) hw₀P hεI
    · -- genericity
      rintro (⟨w, hw⟩ | ⟨i, -⟩) L hL
      · exact hε3 w hw L hL
      · exact hε4 i L hL
    · -- the pebble property
      intro S hSV hSind a b ha hb
      rw [← hVf] at hSV
      have hSP : convexHull ℝ (S : Set E) ⊆ P := convexHull_min (hSV.trans hVP) hconv
      set SH := S.filter (· ∈ H) with hSHdef
      have hSHcoe : (SH : Set E) = (S : Set E) ∩ H := by rw [Finset.coe_filter]; rfl
      have hSHV : (SH : Set E) ⊆ H.extremePoints ℝ := by
        rw [hVH, hSHcoe, ← hVf]; exact inter_subset_inter_left H hSV
      have hSHind : AffineIndependent ℝ ((↑) : SH → E) :=
        hSind.mono (s := (SH : Set E)) (t := (S : Set E))
          (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hface : ∀ x ∈ convexHull ℝ (S : Set E), x ∈ H → x ∈ convexHull ℝ (SH : Set E) :=
        fun x hx hxH => by
          rw [hSHcoe]; exact hHface.isExtreme.convexHull_inter_subset hSP ⟨hx, hxH⟩
      have hext : ∀ w ∈ Wf, AffineMap.lineMap w q₀ ε ∈ convexHull ℝ (S : Set E) → w ∈ S := by
        intro w hw hmem
        by_contra hwS
        refine hε1' w hw (convexHull_mono (fun x hx => ?_) hmem)
        exact Finset.mem_erase.mpr ⟨fun h => hwS (h ▸ hx), hSV hx⟩
      have hclo : ∀ i, AffineMap.lineMap (Q i) w₀ ε ∈ convexHull ℝ (S : Set E) →
          Q i ∈ convexHull ℝ (S : Set E) := by
        intro i hmem
        by_contra hQ
        exact hε2 i S (Finset.mem_powerset.mpr fun x hx => hSV hx) hQ hmem
      have hspanSH : ∀ i, Q i ∈ convexHull ℝ (SH : Set E) →
          affineSpan ℝ (SH : Set E) = affineSpan ℝ H := by
        intro i hQ
        by_contra hne'
        refine hQgen i _ (Or.inr ⟨SH, ⟨?_, hne'⟩, rfl⟩) (convexHull_subset_affineSpan _ hQ)
        rw [← hVH]; exact hSHV
      have hmix : ∀ w ∈ Wf, ∀ i, i ≠ i₀ →
          AffineMap.lineMap w q₀ ε ∈ convexHull ℝ (S : Set E) →
          AffineMap.lineMap (Q i) w₀ ε ∈ convexHull ℝ (S : Set E) → False := by
        intro w hw i hi hpw hpi
        have hwS := hext w hw hpw
        have hwH : w ∉ H := (hWf.mp hw).2
        have hQi : Q i ∈ convexHull ℝ (SH : Set E) := hface _ (hclo i hpi) (hQH i)
        have hspan := hspanSH i hQi
        obtain ⟨μ, hμ1, hμq⟩ := exists_weights_of_mem_affineSpan (T := SH)
          (by rw [hspan]; exact subset_affineSpan ℝ H hq₀H)
        obtain ⟨ν, hν0, hν1, hνq⟩ := exists_weights_of_lineMap_mem hwS hε0' hpw
        have hμ'1 : ∑ x ∈ S, (if x ∈ H then μ x else 0) = 1 := by
          rw [← hμ1, hSHdef, Finset.sum_filter]
        have hμ'q : ∑ x ∈ S, (if x ∈ H then μ x else 0) • x = q₀ := by
          rw [← hμq, hSHdef, Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        have heq := hSind.eq_of_sum_eq_sum_subtype (hν1.trans hμ'1.symm) (hνq.trans hμ'q.symm)
        have hν0' : ∀ x ∈ S, 0 ≤ ν x := by
          intro x hx
          by_cases hxw : x = w
          · rw [hxw, heq w hwS]; simp [hwH]
          · exact hν0 x hx hxw
        have hq₀S : q₀ ∈ convexHull ℝ (S : Set E) :=
          Finset.mem_convexHull'.mpr ⟨ν, hν0', hν1, hνq⟩
        exact hi (hQpeb SH hSHV hSHind i i₀ hQi (hface q₀ hq₀S hq₀H))
      rcases a with ⟨w, hw⟩ | ⟨i, hi⟩ <;> rcases b with ⟨w', hw'⟩ | ⟨j, hj⟩
      · -- two pebbles near vertices off `H`
        by_contra hne'
        have hww' : w ≠ w' := fun h => hne' (by subst h; rfl)
        have hwS := hext w hw ha
        have hw'S := hext w' hw' hb
        obtain ⟨ν, hν0, hν1, hνq⟩ := exists_weights_of_lineMap_mem hwS hε0' ha
        obtain ⟨ν', hν'0, hν'1, hν'q⟩ := exists_weights_of_lineMap_mem hw'S hε0' hb
        have heq := hSind.eq_of_sum_eq_sum_subtype (hν1.trans hν'1.symm) (hνq.trans hν'q.symm)
        have hν0' : ∀ x ∈ S, 0 ≤ ν x := by
          intro x hx
          by_cases hxw : x = w
          · rw [heq x hx]; exact hν'0 x hx (by rw [hxw]; exact hww')
          · exact hν0 x hx hxw
        have hq₀S : q₀ ∈ convexHull ℝ (S : Set E) :=
          Finset.mem_convexHull'.mpr ⟨ν, hν0', hν1, hνq⟩
        have hq₀SH := hface q₀ hq₀S hq₀H
        have hspan := hspanSH i₀ hq₀SH
        have hSHne : SH.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          rw [h, Finset.coe_empty, convexHull_empty] at hq₀SH
          exact hq₀SH
        have hSHcard := card_eq_affineDim_add_one hSHind hSHne hspan
        have hScard := card_le_affineDim_add_one hSind (hSV.trans hVP)
        have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ H)
        have h2 : 2 ≤ (S.filter (fun x => x ∉ H)).card := by
          have hsub : ({w, w'} : Finset E) ⊆ S.filter (fun x => x ∉ H) := by
            intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hwS, (hWf.mp hw).2⟩
            · exact Finset.mem_filter.mpr ⟨hw'S, (hWf.mp hw').2⟩
          calc 2 = ({w, w'} : Finset E).card := (Finset.card_pair hww').symm
            _ ≤ _ := Finset.card_le_card hsub
        rw [hHdim'] at hSHcard
        rw [hdim] at hScard
        have hSHc : SH.card = (S.filter (fun x => x ∈ H)).card := rfl
        omega
      · exact (hmix w hw j hj ha hb).elim
      · exact (hmix w' hw' i hi hb ha).elim
      · have hij : i = j := hQpeb SH hSHV hSHind i j (hface _ (hclo i ha) (hQH i))
          (hface _ (hclo j hb) (hQH j))
        subst hij
        rfl

end TopComb.Polytope
