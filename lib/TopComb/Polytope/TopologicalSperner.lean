module

public import TopComb.Basic.Defs
public import TopComb.Polytope.Sperner

/-!
# The polytopal Sperner lemma for topological triangulations

K. T. Atanassov, *On Sperner's lemma*, Studia Sci. Math. Hungar. 32 (1996), 71–74, proves that a
triangulated `n`-gon whose vertices are labeled in Sperner's way has at least `n - 2` triangles with
three different labels. His theorem is for simple `n`-gons, triangulated by topological arcs, and
he conjectures `n - k` simplices with `k + 1` labels for `k`-dimensional polytopes with `n`
vertices, which De Loera, Peterson and Su proved for geometric triangulations
(`TopComb.Polytope.polytopal_sperner`).

Here a triangulation of a polytope `P` is a homeomorphism `h` from the geometric realization of a
finite simplicial complex `K` to `P`. No simplex has to be mapped to a convex set. If each face of
`P` corresponds to a subcomplex of `K`, then a labeling of the vertices of `K` by vertices of `P`,
in which the label of `v` lies in every face of `P` that contains the point of `v`, has the property
of the lemma.

* `card_le_card_rainbow_of_homeomorph`: `P` has at most `d + r` vertices, where `d = dim P` and `r`
  is the number of the faces of `K` with `d + 1` vertices and `d + 1` different labels.
* `atanassov`: the theorem of Atanassov, the case of polygons.

**Proof.** The affine extension of the labeling to the simplices, composed with the inverse of `h`,
is a self-map of `P` which preserves the faces of `P`, so it is surjective
(`surjOn_of_le_supporting`). A pebble family of `n - d` points of `P` (`exists_pebbles`) has
preimages, and as for geometric triangulations each of them gives a simplex with `d + 1` labels,
different ones for different pebbles.
-/

@[expose] public section

noncomputable section

open Set Convex
open scoped BigOperators

namespace TopComb.Polytope

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex `v` of the simplicial complex `K` as a point of the geometric realization. -/
def realizationVertex {K : Set (Finset V)} (v : V) (hv : {v} ∈ K) : Realization K :=
  ⟨Pi.single v 1, (single_mem_simplex v).1, (single_mem_simplex v).2, by
    convert hv; ext u; simp [supp, Pi.single_apply]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The polytopal Sperner lemma for topological triangulations** (conjectured, for triangulations
into simplices, by K. T. Atanassov, *On Sperner's lemma* (1996); De Loera, Peterson and Su, *A
polytopal generalization of Sperner's lemma* (2002)). Let `P` be a polytope with nonempty interior
in a space of dimension `d`, let `K` be a finite simplicial complex and `h` a homeomorphism from its
geometric realization to `P` for which every face `F` of `P` is a union of simplices: if `h k ∈ F`,
then the vertices of the simplex that contains `k` in its interior go to `F`. If `c` maps each
vertex `v` of `K` to a vertex of `P` that lies in all faces of `P` containing `h v`, then at least
`n - d` faces of `K` have `d + 1` vertices with different labels, where `n` is the number of the
vertices of `P`. -/
theorem card_le_card_rainbow_of_homeomorph {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) {K : Set (Finset V)}
    (hdown : ∀ A ∈ K, ∀ B ⊆ A, B.Nonempty → B ∈ K) (h : Realization K ≃ₜ P)
    (hface : ∀ F, IsFace P F → ∀ k : Realization K, (h k : E) ∈ F →
      ∀ v ∈ supp (k : V → ℝ), ∀ hv : {v} ∈ K, (h (realizationVertex v hv) : E) ∈ F)
    (c : V → E) (hcV : ∀ v, {v} ∈ K → c v ∈ P.extremePoints ℝ)
    (hc : ∀ v (hv : {v} ∈ K), ∀ F, IsFace P F → (h (realizationVertex v hv) : E) ∈ F → c v ∈ F) :
    (P.extremePoints ℝ).ncard ≤
      {σ ∈ K | σ.card = Module.finrank ℝ E + 1 ∧ InjOn c (σ : Set V)}.ncard +
        Module.finrank ℝ E := by
  classical
  have hconv : Convex ℝ P := hP.convex
  have hvK {k : Realization K} {v} (hv : v ∈ supp (k : V → ℝ)) : {v} ∈ K :=
    hdown _ k.2.2.2 _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hzero {k : Realization K} {v} (hv : v ∉ supp (k : V → ℝ)) : (k : V → ℝ) v = 0 := by
    simpa [supp] using hv
  -- the affine extension of the labeling
  set g : Realization K → E := fun k => ∑ v, (k : V → ℝ) v • c v with hg
  have hgcont : Continuous g := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hgs (k : Realization K) : ∑ v ∈ supp (k : V → ℝ), (k : V → ℝ) v • c v = g k :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by rw [hzero hv, zero_smul]
  have hones (k : Realization K) : ∑ v ∈ supp (k : V → ℝ), (k : V → ℝ) v = 1 := by
    rw [← k.2.2.1]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero hv
  set F : E → E := fun x => if hx : x ∈ P then g (h.symm ⟨x, hx⟩) else 0 with hF
  have hFx (x : P) : F x = g (h.symm x) := by simp [hF, x.2]
  have hFcont : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : P.domRestrict F = g ∘ h.symm := funext hFx
    rw [this]
    exact hgcont.comp h.symm.continuous
  have hsurj : SurjOn F P P := by
    refine surjOn_of_le_supporting hP.isCompact hconv hint hFcont fun l x hx hmax => ?_
    rw [hFx ⟨x, hx⟩]
    set k := h.symm ⟨x, hx⟩ with hk
    have hxk : (h k : E) = x := by rw [hk, h.apply_symm_apply]
    have hexp : IsFace P (l.toExposed P) := ContinuousLinearMap.toExposed.isExposed
    have hl (v) (hv : v ∈ supp (k : V → ℝ)) : l x ≤ l (c v) :=
      (hc v (hvK hv) _ hexp (hface _ hexp k (hxk ▸ ⟨hx, hmax⟩) v hv (hvK hv))).2 x hx
    calc l x = ∑ v ∈ supp (k : V → ℝ), (k : V → ℝ) v * l x := by
          rw [← Finset.sum_mul, hones k, one_mul]
      _ ≤ ∑ v ∈ supp (k : V → ℝ), (k : V → ℝ) v * l (c v) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hl v hv) (k.2.1 v)
      _ = l (g k) := by rw [← hgs k]; simp only [map_sum, map_smul, smul_eq_mul]
  -- pebbles
  have htop : affineSpan ℝ P = ⊤ := (hconv.interior_nonempty_iff_affineSpan_eq_top).mp hint
  have hdimP : affineDim P = Module.finrank ℝ E := by
    rw [affineDim_eq_finrank_direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top]
  set W := P.extremePoints ℝ with hW
  set 𝓛 : Set (AffineSubspace ℝ E) :=
    (fun T => affineSpan ℝ T) '' {T | T ⊆ W ∧ affineSpan ℝ T ≠ ⊤} with h𝓛def
  have h𝓛 : 𝓛.Finite := (hP.extremePoints_finite.finite_subsets.subset
    (fun T hT => hT.1 : {T : Set E | T ⊆ W ∧ affineSpan ℝ T ≠ ⊤} ⊆ {T | T ⊆ W})).image _
  have hgen : ∀ L ∈ 𝓛, ¬ affineSpan ℝ P ≤ L := by
    rintro L ⟨T, ⟨-, hT⟩, rfl⟩ hle
    rw [htop] at hle
    exact hT (top_le_iff.mp hle)
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨ι, _, p, hcard, hpP, hpgen, hpeb⟩ :=
    exists_pebbles _ hP ⟨y₀, interior_subset hy₀⟩ rfl h𝓛 hgen
  -- each pebble lies in the convex hull of the labels of a simplex
  have hsimplex : ∀ i, ∃ σ ∈ K, σ.card = Module.finrank ℝ E + 1 ∧ InjOn c (σ : Set V) ∧
      ((σ.image c : Finset E) : Set E) ⊆ W ∧ AffineIndependent ℝ ((↑) : σ.image c → E) ∧
      p i ∈ convexHull ℝ ((σ.image c : Finset E) : Set E) := by
    intro i
    obtain ⟨x, hx, hxi⟩ := hsurj (hpP i)
    rw [hFx ⟨x, hx⟩] at hxi
    set k := h.symm ⟨x, hx⟩
    set s := supp (k : V → ℝ) with hs
    have hsW : ((s.image c : Finset E) : Set E) ⊆ W := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hcV v (hvK hv)
    have hpi : p i ∈ convexHull ℝ ((s.image c : Finset E) : Set E) := by
      rw [← hxi, ← hgs k]
      exact (convex_convexHull ℝ _).sum_mem (fun v _ => k.2.1 v) (hones k) fun v hv =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem c hv))
    rw [convexHull_eq_union] at hpi
    simp only [mem_iUnion] at hpi
    obtain ⟨t, hts, htind, hpt⟩ := hpi
    have htspan : affineSpan ℝ (t : Set E) = ⊤ := by
      by_contra hne
      exact hpgen i _ ⟨t, ⟨hts.trans hsW, hne⟩, rfl⟩ (convexHull_subset_affineSpan _ hpt)
    have htne : t.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.coe_empty, convexHull_empty] at hpt
      exact hpt
    have htcard : t.card = Module.finrank ℝ E + 1 := by
      rw [card_eq_affineDim_add_one htind htne (htspan.trans htop.symm), hdimP]
    obtain ⟨σ, hσs, hσt, hσinj⟩ : ∃ σ ⊆ s, σ.image c = t ∧ InjOn c (σ : Set V) := by
      have hst : SurjOn c (s : Set V) (t : Set E) := by rwa [Finset.coe_image] at hts
      obtain ⟨u, hus, hbij⟩ := surjOn_iff_exists_bijOn_subset.1 hst
      have hinj := hbij.injOn
      have him := hbij.image_eq
      refine ⟨s.filter (· ∈ u), Finset.filter_subset _ _, ?_, ?_⟩
      · ext z
        rw [← Finset.mem_coe (s := t), ← him]
        simp only [Finset.mem_image, Finset.mem_filter, Set.mem_image]
        exact ⟨fun ⟨v, hv, hz⟩ => ⟨v, hv.2, hz⟩, fun ⟨v, hv, hz⟩ => ⟨v, ⟨hus hv, hv⟩, hz⟩⟩
      · exact hinj.mono fun v hv => (Finset.mem_filter.1 hv).2
    have hσcard : σ.card = Module.finrank ℝ E + 1 := by
      rw [← htcard, ← hσt, Finset.card_image_of_injOn hσinj]
    subst hσt
    exact ⟨σ, hdown _ k.2.2.2 σ hσs (Finset.card_pos.1 (by omega)), hσcard, hσinj, hts.trans hsW,
      htind, hpt⟩
  choose σ hσK hσcard hσinj hσW hσind hσp using hsimplex
  have hσinj' : InjOn σ (univ : Set ι) := by
    intro i _ j _ hij
    apply hpeb _ (hσW i) (hσind i) i j (hσp i)
    rw [hij]
    exact hσp j
  have hle := ncard_le_ncard_of_injOn
    (t := {σ ∈ K | σ.card = Module.finrank ℝ E + 1 ∧ InjOn c (σ : Set V)}) σ
    (fun i _ => ⟨hσK i, hσcard i, hσinj i⟩) hσinj' (toFinite _)
  rw [ncard_univ, Nat.card_eq_fintype_card] at hle
  rw [hdimP] at hcard
  have hWn : W.ncard = (P.extremePoints ℝ).ncard := rfl
  omega

/-- **Atanassov's theorem** (Lemma 3 and the Theorem of K. T. Atanassov, *On Sperner's lemma*,
Studia Sci. Math. Hungar. 32 (1996)). Let `P` be a convex polygon with `n` vertices, triangulated by
topological arcs: `h` is a homeomorphism from the realization of a finite simplicial complex `K` to
`P` for which the sides of `P` are unions of edges of the triangulation. The vertices are labeled by
the vertices of `P` in Sperner's way: a vertex of `P` has itself as its label, and a vertex on a
side has one of the endpoints of the side as its label. Then at least `n - 2` triangles have three
different labels. A simple `n`-gon is homeomorphic to a convex one, with sides going to sides, so
this contains the statement for simple polygons. -/
theorem atanassov (hE : Module.finrank ℝ E = 2) {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) {K : Set (Finset V)}
    (hdown : ∀ A ∈ K, ∀ B ⊆ A, B.Nonempty → B ∈ K) (h : Realization K ≃ₜ P)
    (hface : ∀ F, IsFace P F → ∀ k : Realization K, (h k : E) ∈ F →
      ∀ v ∈ supp (k : V → ℝ), ∀ hv : {v} ∈ K, (h (realizationVertex v hv) : E) ∈ F)
    (c : V → E) (hcV : ∀ v, {v} ∈ K → c v ∈ P.extremePoints ℝ)
    (hc : ∀ v (hv : {v} ∈ K), ∀ F, IsFace P F → (h (realizationVertex v hv) : E) ∈ F → c v ∈ F) :
    (P.extremePoints ℝ).ncard ≤ {σ ∈ K | σ.card = 3 ∧ InjOn c (σ : Set V)}.ncard + 2 := by
  simpa only [hE] using card_le_card_rainbow_of_homeomorph hP hint hdown h hface c hcV hc

end TopComb.Polytope
