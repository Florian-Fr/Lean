module

public import Mathlib.Data.Sym.Card
public import TopComb.Incidences.WeakCrossingLemma

@[expose] public section

/-!
# Crossing numbers of graphs

* `TopComb.Incidences.CrossingDrawing.crossings`: the **crossings** of a drawing, with
  multiplicity: the pairs of a point and an unordered pair of different edges that have this point
  in their interiors. `TopComb.Incidences.CrossingDrawing.crossingCount` is their number in `ℕ∞`.
  A point in the interiors of exactly `k` edges counts `C(k, 2)` times
  (`TopComb.Incidences.CrossingDrawing.encard_crossings_at`,
  `TopComb.Incidences.CrossingDrawing.crossingCount_eq_sum`).
* `TopComb.Incidences.crossingNumber ends`: the **crossing number** `cr` of the multigraph
  `ends : E → Sym2 V`, the least number of crossings of a drawing in the plane `ℝ²` with arbitrary
  curves as edges; `TopComb.Incidences.graphCrossingNumber G` for a simple graph `G`.
* `TopComb.Incidences.pairCrossingNumber`: the least number of pairs of edges that cross, and
  `TopComb.Incidences.independentCrossingNumber`: the least number of pairs of edges without a
  common end that cross. Each of the three numbers is at least the next one
  (`TopComb.Incidences.pairCrossingNumber_le_crossingNumber`,
  `TopComb.Incidences.independentCrossingNumber_le_pairCrossingNumber`).
* `TopComb.Incidences.crossingNumber_eq_zero_iff`: the crossing number is `0` if and only if the
  multigraph is planar.
* `TopComb.Incidences.crossingNumber_le_of_injective`: subgraphs have at most the crossing number of
  the graph.
* **The crossing lemma** for the least of the three numbers `c`:
  `TopComb.Incidences.card_le_add_independentCrossingNumber`: `e ≤ 3 v + c`,
  `TopComb.Incidences.card_pow_three_le_independentCrossingNumber`: `e³ ≤ 64 v² (c + v)` for simple
  graphs, and `TopComb.Incidences.card_pow_three_le_independentCrossingNumber_of_multiplicity`:
  `e³ ≤ 64 m v² (c + m² v)` for multigraphs without loops and with at most `m` edges between two
  vertices.

The infimum over all drawings is attained if there is a drawing (`exists_crossingCount_eq`).

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.3 and 4.4.
* J. Pach, G. Tóth, *Which crossing number is it anyway?*, J. Combin. Theory Ser. B 80 (2000),
  225–246.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-- A set of pairs with first entries in a finite set `A` and at most `k` pairs for each first entry
has at most `k` times as many elements as `A`. -/
theorem encard_le_mul_encard_of_fibers {α β : Type*} {S : Set (α × β)} {A : Set α}
    (hS : ∀ p ∈ S, p.1 ∈ A) (hA : A.Finite) {k : ℕ} (hk : ∀ a ∈ A, {b | (a, b) ∈ S}.encard ≤ k) :
    S.encard ≤ k * A.encard := by
  classical
  have hfin : S.Finite := by
    refine (hA.biUnion fun a ha => (finite_of_encard_le_coe (hk a ha)).image (Prod.mk a)).subset ?_
    rintro ⟨a, b⟩ h
    exact mem_iUnion₂.2 ⟨a, hS _ h, b, h, rfl⟩
  lift S to Finset (α × β) using hfin
  lift A to Finset α using hA
  rw [encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard]
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := S) (t := A) (f := Prod.fst) hS k
    fun a ha => by
      have h2 := hk a ha
      have h3 : (S.filter fun p => p.1 = a).card = {b | (a, b) ∈ (S : Set (α × β))}.ncard := by
        rw [← ncard_coe_finset,
          ← ncard_image_of_injective {b | (a, b) ∈ (S : Set (α × β))} (Prod.mk_right_injective a)]
        congr 1
        ext ⟨a', b⟩
        simp only [Finset.coe_filter, mem_ofPred_eq, mem_image, Prod.mk.injEq, Finset.mem_coe]
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨b, h, rfl, rfl⟩
        · rintro ⟨b', h, rfl, rfl⟩
          exact ⟨h, rfl⟩
      rw [h3]
      exact ENat.toNat_le_of_le_natCast h2
  exact_mod_cast h1

namespace CrossingDrawing

variable {X : Type w} [TopologicalSpace X]

/-! ### The number of crossings of a drawing -/

/-- **The crossings of a drawing, with multiplicity**: the pairs of an unordered pair of different
edges and a common point of their interiors. -/
def crossings (D : CrossingDrawing ends X) : Set (Sym2 E × X) :=
  {p | ¬ p.1.IsDiag ∧ ∀ e ∈ p.1, p.2 ∈ D.interior e}

/-- **The number of crossings of a drawing**; a point in the interiors of exactly `k` edges counts
`C(k, 2)` times. -/
def crossingCount (D : CrossingDrawing ends X) : ℕ∞ :=
  D.crossings.encard

variable {D : CrossingDrawing ends X}

theorem mk_mem_crossings {e e' : E} {x : X} :
    (s(e, e'), x) ∈ D.crossings ↔ e ≠ e' ∧ x ∈ D.interior e ∧ x ∈ D.interior e' := by
  simp only [crossings, mem_ofPred_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq, ne_eq]

theorem mem_crossingPairs_iff {z : Sym2 E} : z ∈ D.crossingPairs ↔ ∃ x, (z, x) ∈ D.crossings := by
  induction z using Sym2.ind with | _ e e' => ?_
  simp only [mk_mem_crossings, mk_mem_crossingPairs, exists_and_left]
  rfl

/-- The crossing pairs are the pairs of edges that occur in the crossings. -/
theorem image_fst_crossings : Prod.fst '' D.crossings = D.crossingPairs := by
  ext z
  rw [mem_crossingPairs_iff]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p.2, h ▸ hp⟩, fun ⟨x, hx⟩ => ⟨_, hx, rfl⟩⟩

/-- There are at most as many crossing pairs as crossings. -/
theorem encard_crossingPairs_le : D.crossingPairs.encard ≤ D.crossingCount :=
  image_fst_crossings (D := D) ▸ encard_image_le _ _

/-- If the interiors of any two different edges have at most `k` common points, then there are at
most `k` times as many crossings as crossing pairs. -/
theorem crossingCount_le_mul [Finite E] {k : ℕ}
    (h : ∀ e e', e ≠ e' → (D.interior e ∩ D.interior e').encard ≤ k) :
    D.crossingCount ≤ k * D.crossingPairs.encard := by
  refine encard_le_mul_encard_of_fibers (fun p hp => mem_crossingPairs_iff.2 ⟨_, hp⟩)
    (toFinite _) fun z hz => ?_
  induction z using Sym2.ind with | _ e e' => ?_
  exact (encard_le_encard fun x hx => (mk_mem_crossings.1 hx).2).trans (h e e' hz.1)

/-- If the interiors of any two different edges have at most one common point, then the number of
crossings is the number of crossing pairs. -/
theorem crossingCount_eq_encard (h : ∀ e e', e ≠ e' →
    (D.interior e ∩ D.interior e').Subsingleton) : D.crossingCount = D.crossingPairs.encard := by
  rw [← image_fst_crossings, crossingCount, InjOn.encard_image]
  rintro ⟨z, x⟩ hz ⟨z', x'⟩ hz' (rfl : z = z')
  induction z using Sym2.ind with | _ e e' => ?_
  rw [mk_mem_crossings] at hz hz'
  exact congrArg _ (h e e' hz.1 hz.2 hz'.2)

/-- **A point in the interiors of exactly `k` edges counts `C(k, 2)` times.** -/
theorem encard_crossings_at [Finite E] (D : CrossingDrawing ends X) (x : X) :
    {z | (z, x) ∈ D.crossings}.encard = ({e | x ∈ D.interior e}.ncard.choose 2 : ℕ) := by
  classical
  have := Fintype.ofFinite E
  have h1 : {z | (z, x) ∈ D.crossings} =
      ((Finset.univ.filter fun e => x ∈ D.interior e).offDiag.image Sym2.mk.uncurry : Set _) := by
    ext z
    induction z using Sym2.ind with | _ e e' => ?_
    rw [mem_ofPred_eq, mk_mem_crossings, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨(e, e'), by simp [h, h1, h2], rfl⟩
    · rintro ⟨⟨f, f'⟩, hf, h⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hf.2.2, hf.1, hf.2.1⟩
      · exact ⟨hf.2.2.symm, hf.2.1, hf.1⟩
  rw [h1, encard_coe_eq_coe_finsetCard, Sym2.card_image_offDiag, ← ncard_coe_finset]
  congr 3
  ext e
  simp

/-- **The number of crossings as a sum over the crossing points**: a point in the interiors of
exactly `k` edges contributes `C(k, 2)`. The finite set `P` contains all points that lie in the
interiors of two different edges. -/
theorem crossingCount_eq_sum [Finite E] (D : CrossingDrawing ends X) (P : Finset X)
    (hP : ∀ e e', e ≠ e' → D.interior e ∩ D.interior e' ⊆ P) :
    D.crossingCount = ∑ x ∈ P, ({e | x ∈ D.interior e}.ncard.choose 2 : ℕ) := by
  classical
  have hmem {p : Sym2 E × X} (hp : p ∈ D.crossings) : p.2 ∈ P := by
    obtain ⟨z, x⟩ := p
    induction z using Sym2.ind with | _ e e' => ?_
    rw [mk_mem_crossings] at hp
    exact hP e e' hp.1 hp.2
  have hfin : D.crossings.Finite :=
    ((toFinite (univ : Set (Sym2 E))).prod P.finite_toSet).subset fun p hp => ⟨trivial, hmem hp⟩
  have h1 (x : X) : ((hfin.toFinset.filter fun p => p.2 = x).card : ℕ∞) =
      ({e | x ∈ D.interior e}.ncard.choose 2 : ℕ) := by
    rw [← encard_crossings_at, ← encard_coe_eq_coe_finsetCard,
      ← (Prod.mk_left_injective x).encard_image {z | (z, x) ∈ D.crossings}]
    congr 1
    ext ⟨z, y⟩
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨z, h, rfl, rfl⟩
    · rintro ⟨z', h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  rw [crossingCount, hfin.encard_eq_coe_toFinset_card,
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := P) fun p hp =>
      hmem (hfin.mem_toFinset.1 hp)]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by exact_mod_cast h1 x

/-! ### The image of a drawing -/

/-- **The image of a drawing** under a homeomorphism. -/
@[simps]
def map (D : CrossingDrawing ends X) {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y) :
    CrossingDrawing ends Y where
  point v := φ (D.point v)
  arc e := (φ : C(X, Y)).comp (D.arc e)
  point_injective := φ.injective.comp D.point_injective
  arc_ends e := by
    have h := congrArg (Sym2.map φ) (D.arc_ends e)
    rwa [Sym2.map_mk, Sym2.map_map] at h
  arc_injOn e t ht t' ht' h := D.arc_injOn e ht ht' (φ.injective h)
  arc_ne_point e t ht v h := D.arc_ne_point e t ht v (φ.injective h)

section Map

variable {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)

theorem mem_interior_map {e : E} {x : X} : φ x ∈ (D.map φ).interior e ↔ x ∈ D.interior e :=
  ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, φ.injective h⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, congrArg φ h⟩⟩

theorem crossingCount_map : (D.map φ).crossingCount = D.crossingCount := by
  rw [crossingCount, crossingCount, ← (Function.injective_id.prodMap φ.injective).encard_image]
  congr 1
  ext ⟨z, y⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [mem_image, Prod.map, id, Prod.mk.injEq, φ.injective.eq_iff, Prod.exists]
  have h : (z, φ x) ∈ (D.map φ).crossings ↔ (z, x) ∈ D.crossings := by
    simp only [crossings, mem_ofPred_eq, mem_interior_map]
  exact h.trans ⟨fun h => ⟨z, x, h, rfl, rfl⟩, fun ⟨z', x', h, h1, h2⟩ => h1 ▸ h2 ▸ h⟩

theorem crossingPairs_map : (D.map φ).crossingPairs = D.crossingPairs := by
  ext z
  simp only [mem_crossingPairs_iff, φ.surjective.exists, crossings, mem_ofPred_eq, mem_interior_map]

theorem independentPairs_map : (D.map φ).independentPairs = D.independentPairs := by
  rw [independentPairs, crossingPairs_map]
  rfl

end Map

/-! ### Subgraphs -/

section Restrict

variable {V' E' : Type*} {ends' : E' → Sym2 V'} {i : V' → V} {j : E' → E}
  (hi : Function.Injective i) (hj : Function.Injective j) (h : ∀ e, ends (j e) = (ends' e).map i)

include hj in
theorem crossingCount_restrict_le : (D.restrict i j hi h).crossingCount ≤ D.crossingCount := by
  refine encard_le_encard_of_injOn (f := Prod.map (Sym2.map j) id) ?_
    ((Sym2.map.injective hj).prodMap Function.injective_id).injOn
  rintro ⟨z, x⟩ hz
  induction z using Sym2.ind with | _ e e' => ?_
  rw [mk_mem_crossings] at hz
  exact mk_mem_crossings.2 ⟨hj.ne hz.1, hz.2⟩

include hj in
theorem encard_crossingPairs_restrict_le :
    (D.restrict i j hi h).crossingPairs.encard ≤ D.crossingPairs.encard := by
  rw [crossingPairs_restrict hi hj h]
  exact encard_le_encard_of_injOn (fun z hz => hz) (Sym2.map.injective hj).injOn

include hj in
theorem encard_independentPairs_restrict_le :
    (D.restrict i j hi h).independentPairs.encard ≤ D.independentPairs.encard := by
  rw [← meetingPairs_toWeakDrawing, ← meetingPairs_toWeakDrawing]
  change (D.toWeakDrawing.restrict i j h).meetingPairs.encard ≤ _
  rw [WeakDrawing.meetingPairs_restrict hi h]
  exact encard_le_encard_of_injOn (fun z hz => hz) (Sym2.map.injective hj).injOn

end Restrict

end CrossingDrawing

/-! ### Crossing numbers -/

/-- **The crossing number** of the multigraph `ends : E → Sym2 V`: the least number of crossings of
a drawing in the plane `ℝ²`, in `ℕ∞`. The edges are arbitrary curves. -/
def crossingNumber (ends : E → Sym2 V) : ℕ∞ :=
  ⨅ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)), D.crossingCount

/-- **The pairwise crossing number** of a multigraph: the least number of pairs of edges that cross
in a drawing in the plane `ℝ²`. -/
def pairCrossingNumber (ends : E → Sym2 V) : ℕ∞ :=
  ⨅ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)), D.crossingPairs.encard

/-- **The independent crossing number** of a multigraph: the least number of pairs of edges without
a common end that cross in a drawing in the plane `ℝ²`. -/
def independentCrossingNumber (ends : E → Sym2 V) : ℕ∞ :=
  ⨅ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)), D.independentPairs.encard

/-- **The crossing number of a simple graph.** -/
def graphCrossingNumber (G : SimpleGraph V) : ℕ∞ :=
  crossingNumber (Subtype.val : G.edgeSet → Sym2 V)

variable {X : Type w} [TopologicalSpace X]

/-- A drawing in any space homeomorphic to `ℂ` bounds the crossing number. -/
theorem crossingNumber_le (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X) :
    crossingNumber ends ≤ D.crossingCount :=
  (iInf_le _ (D.map (h.trans euclideanPlaneHomeomorph.symm))).trans_eq
    (CrossingDrawing.crossingCount_map _)

theorem pairCrossingNumber_le (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X) :
    pairCrossingNumber ends ≤ D.crossingPairs.encard :=
  (iInf_le _ (D.map (h.trans euclideanPlaneHomeomorph.symm))).trans_eq
    (by rw [CrossingDrawing.crossingPairs_map])

theorem independentCrossingNumber_le (h : X ≃ₜ ℂ) (D : CrossingDrawing ends X) :
    independentCrossingNumber ends ≤ D.independentPairs.encard :=
  (iInf_le _ (D.map (h.trans euclideanPlaneHomeomorph.symm))).trans_eq
    (by rw [CrossingDrawing.independentPairs_map])

theorem pairCrossingNumber_le_crossingNumber (ends : E → Sym2 V) :
    pairCrossingNumber ends ≤ crossingNumber ends :=
  iInf_mono fun _ => CrossingDrawing.encard_crossingPairs_le

theorem independentCrossingNumber_le_pairCrossingNumber (ends : E → Sym2 V) :
    independentCrossingNumber ends ≤ pairCrossingNumber ends :=
  iInf_mono fun _ => encard_le_encard CrossingDrawing.independentPairs_subset

theorem independentCrossingNumber_le_crossingNumber (ends : E → Sym2 V) :
    independentCrossingNumber ends ≤ crossingNumber ends :=
  (independentCrossingNumber_le_pairCrossingNumber ends).trans
    (pairCrossingNumber_le_crossingNumber ends)

/-- If a multigraph has a drawing, then it has one with the least number of crossings. -/
theorem exists_crossingCount_eq
    [Nonempty (CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)))] :
    ∃ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)), D.crossingCount = crossingNumber ends :=
  ENat.exists_eq_iInf _

/-- The least number of crossings is attained if it is finite. -/
theorem exists_crossingCount_eq_of_ne_top (h : crossingNumber ends ≠ ⊤) :
    ∃ D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)),
      D.crossingCount = crossingNumber ends := by
  rcases isEmpty_or_nonempty (CrossingDrawing ends (EuclideanSpace ℝ (Fin 2))) with hD | hD
  · exact absurd (iInf_of_empty _) h
  · exact exists_crossingCount_eq

/-- **The crossing number is `0` if and only if the multigraph is planar.** -/
theorem crossingNumber_eq_zero_iff : crossingNumber ends = 0 ↔ IsPlanar ends := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_crossingCount_eq_of_ne_top (h ▸ ENat.zero_ne_top)
    refine ⟨D.toGraphDrawing ?_⟩
    rw [← encard_eq_zero, ← nonpos_iff_eq_zero, ← h, ← hD]
    exact CrossingDrawing.encard_crossingPairs_le
  · rintro ⟨D⟩
    rw [← nonpos_iff_eq_zero]
    refine (iInf_le _ (ofGraphDrawing D)).trans_eq ?_
    rw [CrossingDrawing.crossingCount, encard_eq_zero]
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have := CrossingDrawing.mem_crossingPairs_iff.2 ⟨p.2, hp⟩
    rwa [CrossingDrawing.crossingPairs_ofGraphDrawing] at this

/-- **The crossing number of a simple graph is `0` if and only if the graph is planar.** -/
theorem graphCrossingNumber_eq_zero_iff {G : SimpleGraph V} :
    graphCrossingNumber G = 0 ↔ IsPlanarGraph G :=
  crossingNumber_eq_zero_iff

section Subgraphs

variable {V' E' : Type*} {ends' : E' → Sym2 V'}

/-- **The crossing number of a subgraph**: a multigraph with injective maps of the vertices and of
the edges to those of `ends`, compatible with the ends, has at most the crossing number of
`ends`. -/
theorem crossingNumber_le_of_injective {i : V' → V} {j : E' → E} (hi : Function.Injective i)
    (hj : Function.Injective j) (h : ∀ e, ends (j e) = (ends' e).map i) :
    crossingNumber ends' ≤ crossingNumber ends :=
  le_iInf fun D => (iInf_le _ (D.restrict i j hi h)).trans
    (CrossingDrawing.crossingCount_restrict_le hi hj h)

theorem pairCrossingNumber_le_of_injective {i : V' → V} {j : E' → E} (hi : Function.Injective i)
    (hj : Function.Injective j) (h : ∀ e, ends (j e) = (ends' e).map i) :
    pairCrossingNumber ends' ≤ pairCrossingNumber ends :=
  le_iInf fun D => (iInf_le _ (D.restrict i j hi h)).trans
    (CrossingDrawing.encard_crossingPairs_restrict_le hi hj h)

theorem independentCrossingNumber_le_of_injective {i : V' → V} {j : E' → E}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ e, ends (j e) = (ends' e).map i) :
    independentCrossingNumber ends' ≤ independentCrossingNumber ends :=
  le_iInf fun D => (iInf_le _ (D.restrict i j hi h)).trans
    (CrossingDrawing.encard_independentPairs_restrict_le hi hj h)

/-- The crossing number of a graph with an injective homomorphism to `G` is at most that of `G`. -/
theorem graphCrossingNumber_le_of_hom {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' →g G)
    (hf : Function.Injective f) : graphCrossingNumber G' ≤ graphCrossingNumber G :=
  crossingNumber_le_of_injective (i := f)
    (j := fun e : G'.edgeSet => (⟨e.1.map f, f.map_mem_edgeSet e.2⟩ : G.edgeSet)) hf
    (fun _ _ h => Subtype.ext (Sym2.map.injective hf (congrArg Subtype.val h))) fun _ => rfl

theorem graphCrossingNumber_mono {G G' : SimpleGraph V} (h : G' ≤ G) :
    graphCrossingNumber G' ≤ graphCrossingNumber G :=
  graphCrossingNumber_le_of_hom (SimpleGraph.Hom.ofLE h) Function.injective_id

/-- Isomorphic graphs have the same crossing number. -/
theorem graphCrossingNumber_congr {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G) :
    graphCrossingNumber G' = graphCrossingNumber G :=
  (graphCrossingNumber_le_of_hom f.toHom f.injective).antisymm
    (graphCrossingNumber_le_of_hom f.symm.toHom f.symm.injective)

end Subgraphs

/-! ### The crossing lemma -/

section CrossingLemma

variable [Finite V] [Finite E]

theorem encard_eq_ncard_of_finite {α : Type*} [Finite α] (S : Set α) : S.encard = S.ncard :=
  (toFinite S).cast_ncard_eq.symm

/-- **The independent crossing number is at least `e - 3 v`** for a simple graph with `v` vertices
and `e` edges. -/
theorem card_le_add_independentCrossingNumber (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) :
    (Nat.card E : ℕ∞) ≤ 3 * Nat.card V + independentCrossingNumber ends := by
  rcases isEmpty_or_nonempty (CrossingDrawing ends (EuclideanSpace ℝ (Fin 2))) with hD | hD
  · rw [independentCrossingNumber, iInf_of_empty, add_top]
    exact le_top
  · obtain ⟨D, hD⟩ := ENat.exists_eq_iInf
      fun D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)) => D.independentPairs.encard
    rw [independentCrossingNumber, ← hD, encard_eq_ncard_of_finite,
      ← CrossingDrawing.meetingPairs_toWeakDrawing]
    exact_mod_cast D.toWeakDrawing.card_le_add_ncard_meetingPairs euclideanPlaneHomeomorph hinj
      hloop

/-- **The independent crossing number is at least `e - (3 v - 6)`** for a simple graph with `v ≥ 3`
vertices and `e` edges. -/
theorem card_add_six_le_add_independentCrossingNumber (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (hV : 3 ≤ Nat.card V) :
    (Nat.card E : ℕ∞) + 6 ≤ 3 * Nat.card V + independentCrossingNumber ends := by
  rcases isEmpty_or_nonempty (CrossingDrawing ends (EuclideanSpace ℝ (Fin 2))) with hD | hD
  · rw [independentCrossingNumber, iInf_of_empty, add_top]
    exact le_top
  · obtain ⟨D, hD⟩ := ENat.exists_eq_iInf
      fun D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)) => D.independentPairs.encard
    rw [independentCrossingNumber, ← hD, encard_eq_ncard_of_finite,
      ← CrossingDrawing.meetingPairs_toWeakDrawing]
    exact_mod_cast D.toWeakDrawing.card_add_six_le_add_ncard_meetingPairs euclideanPlaneHomeomorph
      hinj hloop hV

/-- **The crossing lemma for multigraphs** without loops and with at most `m` edges between two
vertices: `e³ ≤ 64 m v² (c + m² v)` for the independent crossing number `c`, hence also for the
crossing number. -/
theorem card_pow_three_le_independentCrossingNumber_of_multiplicity
    (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ} (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) :
    (Nat.card E : ℕ∞) ^ 3 ≤
      64 * m * Nat.card V ^ 2 * (independentCrossingNumber ends + m ^ 2 * Nat.card V) := by
  rcases isEmpty_or_nonempty (CrossingDrawing ends (EuclideanSpace ℝ (Fin 2))) with hD | hD
  · rw [independentCrossingNumber, iInf_of_empty, top_add]
    rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
    · simp
    · have hm0 : 0 < m := lt_of_lt_of_le ((Set.ncard_pos).2 ⟨e₀, rfl⟩) (hm (ends e₀))
      have : Nonempty V := ⟨(ends e₀).out.1⟩
      have hV : 0 < Nat.card V := Nat.card_pos
      rw [ENat.mul_top]
      · exact le_top
      · exact_mod_cast (by positivity : 64 * m * Nat.card V ^ 2 ≠ 0)
  · obtain ⟨D, hD⟩ := ENat.exists_eq_iInf
      fun D : CrossingDrawing ends (EuclideanSpace ℝ (Fin 2)) => D.independentPairs.encard
    rw [independentCrossingNumber, ← hD, encard_eq_ncard_of_finite,
      ← CrossingDrawing.meetingPairs_toWeakDrawing]
    exact_mod_cast D.toWeakDrawing.card_pow_three_le_add euclideanPlaneHomeomorph hloop hm

/-- **The crossing lemma for simple graphs**: `e³ ≤ 64 v² (c + v)` for the independent crossing
number `c`, hence also for the crossing number. -/
theorem card_pow_three_le_independentCrossingNumber (hinj : Function.Injective ends)
    (hloop : ∀ e, ¬ (ends e).IsDiag) :
    (Nat.card E : ℕ∞) ^ 3 ≤
      64 * Nat.card V ^ 2 * (independentCrossingNumber ends + Nat.card V) := by
  simpa using card_pow_three_le_independentCrossingNumber_of_multiplicity hloop
    (ncard_preimage_ends_le_one hinj)

end CrossingLemma

end TopComb.Incidences
