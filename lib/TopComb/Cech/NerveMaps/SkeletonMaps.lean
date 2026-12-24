module

public import TopComb.TopObstruction.BoundaryClass
public import TopComb.TopObstruction.Difference
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section

/-!
# Maps on skeleta of a simplicial complex with vertices in any universe

Let `K` be a simplicial complex on an ordered set `V`, in any universe, and `Y` a space. A map on
the part of `K` spanned by the faces with at most `k` vertices, the `(k - 1)`-skeleton, is described
without a topology on the realization: it is a function `f` on the finitely supported probability
weights on `V` such that for each face with at most `k` vertices, with its increasing enumeration
`a`, the function `p ↦ f (a_* p)` is continuous on the standard simplex
(`NerveMaps.IsLayerMap`). The restriction to a subcomplex is the same function.

* `NerveMaps.IsLayerMap.restrict`: the map on the skeleton of a standard simplex given by a face;
* `NerveMaps.exists_extension`: extension to the faces with one more vertex;
* `NerveMaps.BoundaryClass`: a class in an abelian group `A` for the maps from the boundary of an
  `(n + 3)`-simplex to `Y`, with the properties of the class in `π_{n+2}(Y)`;
* `NerveMaps.IsLayerMap.sum_obstruction_eq_zero`: the obstruction cochain is a cocycle;
* `NerveMaps.IsLayerMap.exists_step`: if a cochain cancels the obstruction, then the map changed by
  this cochain on the `(n + 2)`-simplices extends to the `(n + 3)`-simplices.
-/

noncomputable section

open Convexity Finset Topology TopComb.TopObstruction

namespace TopComb.NerveMaps

variable {V : Type*} [LinearOrder V] {Y : Type*} [TopologicalSpace Y]

/-- The increasing enumerations of the faces of `K`. -/
def IsTuple (K : AbstractSimplicialComplex V) {k : ℕ} (a : Fin k → V) : Prop :=
  StrictMono a ∧ univ.image a ∈ K

theorem IsTuple.mono {K K' : AbstractSimplicialComplex V} (h : K' ≤ K) {k : ℕ} {a : Fin k → V}
    (ha : IsTuple K' a) : IsTuple K a :=
  ⟨ha.1, h ha.2⟩

/-- Faces of faces. -/
theorem IsTuple.comp {K : AbstractSimplicialComplex V} {k l : ℕ} [NeZero l] {a : Fin k → V}
    (ha : IsTuple K a) {e : Fin l → Fin k} (he : StrictMono e) : IsTuple K (a ∘ e) :=
  ⟨ha.1.comp he, (K.isRelLowerSet_faces ha.2).2 (by
    rw [← image_image]
    exact image_subset_image (subset_univ _)) (univ_nonempty.image _)⟩

theorem IsTuple.succAbove {K : AbstractSimplicialComplex V} {k : ℕ} {a : Fin (k + 2) → V}
    (ha : IsTuple K a) (j : Fin (k + 2)) : IsTuple K (a ∘ j.succAbove) :=
  ha.comp (Fin.strictMono_succAbove j)

/-- **Maps on the faces with at most `k` vertices**: a function `f` on the weights on the vertices,
such that `p ↦ f (a_* p)` is continuous for each face with at most `k` vertices, enumerated by
`a`. -/
def IsLayerMap (K : AbstractSimplicialComplex V) (k : ℕ) (f : StdSimplex ℝ V → Y) : Prop :=
  ∀ l ≤ k, ∀ a : Fin l → V, IsTuple K a → Continuous fun p : ObSimplex l => f (p.map a)

namespace IsLayerMap

variable {K K' : AbstractSimplicialComplex V} {k l : ℕ} {f : StdSimplex ℝ V → Y}

theorem mono (hf : IsLayerMap K k f) (h : K' ≤ K) : IsLayerMap K' k f :=
  fun l hl a ha => hf l hl a (ha.mono h)

theorem mono_left (hf : IsLayerMap K k f) (h : l ≤ k) : IsLayerMap K l f :=
  fun m hm a ha => hf m (hm.trans h) a ha

theorem const (y : Y) : IsLayerMap K k fun _ => y :=
  fun _ _ _ _ => continuous_const

theorem comp_continuousMap {Z : Type*} [TopologicalSpace Z] (hf : IsLayerMap K k f) (g : C(Y, Z)) :
    IsLayerMap K k (g ∘ f) :=
  fun l hl a ha => g.continuous.comp (hf l hl a ha)

/-- Continuity on the skeleton of a face. -/
theorem continuous_layer (hf : IsLayerMap K k f) {a : Fin l → V} (ha : IsTuple K a) :
    Continuous fun p : Layer k l => f (p.1.map a) := by
  let S := {s : Finset (Fin l) // s.card ≤ k ∧ s.Nonempty}
  let e (s : S) : Fin s.1.card → Fin l := s.1.orderEmbOfFin rfl
  let q : (Σ s : S, ObSimplex s.1.card) → Layer k l := fun x =>
    ⟨x.2.map (e x.1), (Layer.card_map _ _).trans
      ((card_le_univ _).trans ((Fintype.card_fin _).le.trans x.1.2.1))⟩
  have hq : Continuous q := continuous_sigma fun s =>
    (StdSimplex.continuous_map ℝ (e s)).subtype_mk _
  have hs : Function.Surjective q := by
    intro p
    let s : S := ⟨p.1.weights.support, p.2, p.1.support_weights_nonempty⟩
    have h : p.1 ∈ Set.range (StdSimplex.map (e s)) := by
      refine (StdSimplex.mem_range_map_iff _ _).2 fun x hx => ?_
      rw [show Set.range (e s) = p.1.weights.support from range_orderEmbOfFin _ rfl] at hx
      simpa using hx
    obtain ⟨p', hp'⟩ := h
    exact ⟨⟨s, p'⟩, Subtype.ext hp'⟩
  have : T2Space (ObSimplex l) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin l)).t2Space
  refine (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.2 (continuous_sigma fun s => ?_)
  have : NeZero s.1.card := ⟨s.2.2.card_ne_zero⟩
  refine (hf _ s.2.1 _ (ha.comp (s.1.orderEmbOfFin rfl).strictMono)).congr fun p => ?_
  exact congrArg f (StdSimplex.map_comp _ _ _)

/-- **Restriction to the skeleton of a face.** -/
def restrict (hf : IsLayerMap K k f) {a : Fin l → V} (ha : IsTuple K a) : C(Layer k l, Y) :=
  ⟨fun p => f (p.1.map a), hf.continuous_layer ha⟩

/-- **Restriction to a face** with at most `k` vertices. -/
def face (hf : IsLayerMap K k f) {a : Fin k → V} (ha : IsTuple K a) : C(ObSimplex k, Y) :=
  ⟨fun p => f (p.map a), hf k le_rfl a ha⟩

theorem restrict_comp (hf : IsLayerMap K k f) {a : Fin l → V} (ha : IsTuple K a) {m : ℕ}
    (e : Fin m → Fin l) (he : IsTuple K (a ∘ e)) :
    hf.restrict he = (hf.restrict ha).comp (Layer.push k e) :=
  ContinuousMap.ext fun p => congrArg f (StdSimplex.map_comp p.1 e a)

theorem restrict_comp_facet (hf : IsLayerMap K k f) {a : Fin (k + 1) → V} (ha : IsTuple K a)
    (j : Fin (k + 1)) (hj : IsTuple K (a ∘ j.succAbove)) :
    (hf.restrict ha).comp (Layer.facet j) = hf.face hj :=
  ContinuousMap.ext fun p => congrArg f (StdSimplex.map_comp p j.succAbove a).symm

end IsLayerMap

/-- A weight determines its face, enumerated increasingly, and the coordinates. -/
theorem eq_of_map_eq {k : ℕ} {a a' : Fin k → V} (ha : StrictMono a) (ha' : StrictMono a')
    {p p' : ObSimplex k} (hp : p.weights.support = univ) (hp' : p'.weights.support = univ)
    (h : p.map a = p'.map a') : a = a' ∧ p = p' := by
  have hs (b : Fin k → V) (q : ObSimplex k) (hq : q.weights.support = univ) :
      (q.map b).weights.support = univ.image b := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => q.nonneg i), hq]
  have h1 : univ.image a = univ.image a' := by rw [← hs a p hp, ← hs a' p' hp', h]
  obtain rfl : a = a' := by
    refine (ha.range_inj_of_wellFoundedLT ha').1 ?_
    simpa only [coe_image, coe_univ, Set.image_univ] using
      congrArg (fun s : Finset V => (s : Set V)) h1
  exact ⟨rfl, StdSimplex.map_injective ha.injective h⟩

/-- **Extension to the faces with one more vertex.** A map `f` on the faces with at most `k`
vertices and, for each face with `k + 1` vertices, a map `v a` of the simplex that agrees with `f`
on the boundary, give a map on the faces with at most `k + 1` vertices. -/
theorem exists_extension {K : AbstractSimplicialComplex V} {k : ℕ} {f : StdSimplex ℝ V → Y}
    (hf : IsLayerMap K k f) (v : (Fin (k + 1) → V) → C(ObSimplex (k + 1), Y))
    (hv : ∀ a, IsTuple K a → ∀ p : ObSimplex (k + 1), p.weights.support.card ≤ k →
      v a p = f (p.map a)) :
    ∃ f' : StdSimplex ℝ V → Y, IsLayerMap K (k + 1) f' ∧
      (∀ w : StdSimplex ℝ V, w.weights.support.card ≤ k → f' w = f w) ∧
      ∀ a, IsTuple K a → ∀ p : ObSimplex (k + 1), f' (p.map a) = v a p := by
  classical
  let P (w : StdSimplex ℝ V) (x : (Fin (k + 1) → V) × ObSimplex (k + 1)) : Prop :=
    IsTuple K x.1 ∧ x.2.weights.support = univ ∧ x.2.map x.1 = w
  let f' : StdSimplex ℝ V → Y := fun w =>
    if h : ∃ x, P w x then v h.choose.1 h.choose.2 else f w
  have card_map {l : ℕ} {a : Fin l → V} (ha : StrictMono a) (p : ObSimplex l) :
      (p.map a).weights.support.card = p.weights.support.card := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i),
      card_image_of_injective _ ha.injective]
  have hlow (w : StdSimplex ℝ V) (hw : w.weights.support.card ≤ k) : f' w = f w := by
    refine dite_eq_right ?_
    rintro ⟨x, hx, hs, rfl⟩
    rw [card_map hx.1, hs, card_univ, Fintype.card_fin] at hw
    omega
  have htop (a : Fin (k + 1) → V) (ha : IsTuple K a) (p : ObSimplex (k + 1)) :
      f' (p.map a) = v a p := by
    by_cases hp : p.weights.support = univ
    · have h : ∃ x, P (p.map a) x := ⟨(a, p), ha, hp, rfl⟩
      obtain ⟨h1, h2, h3⟩ := h.choose_spec
      obtain ⟨h4, h5⟩ := eq_of_map_eq h1.1 ha.1 h2 hp h3
      refine (dite_eq_left h).trans ?_
      rw [h4, h5]
    · have hc : p.weights.support.card ≤ k := by
        have := card_lt_card (ssubset_univ_iff.2 hp)
        rw [card_univ, Fintype.card_fin] at this
        omega
      rw [hlow _ ((card_map ha.1 p).trans_le hc), hv a ha p hc]
  refine ⟨f', fun l hl a ha => ?_, hlow, htop⟩
  rcases Nat.lt_or_ge k l with h | h
  · obtain rfl : l = k + 1 := by omega
    exact (v a).continuous.congr fun p => (htop a ha p).symm
  · refine (hf l h a ha).congr fun p => (hlow _ ?_).symm
    exact (card_map ha.1 p).trans_le ((card_le_univ _).trans ((Fintype.card_fin l).le.trans h))

/-! ### The obstruction step -/

/-- **Classes of maps on the boundary of the `(n + 3)`-simplex** with values in an abelian group
`A`, with the properties of the class in `π_{n+2}(Y)`: every element is a class, the class is zero
if and only if the map is null-homotopic, it is invariant under homotopy, and it satisfies the
alternating relation on the `(n + 2)`-skeleton of an `(n + 4)`-simplex. -/
structure BoundaryClass (Y : Type) [TopologicalSpace Y] (n : ℕ) (A : Type*) [AddCommGroup A] where
  /-- The class of a map. -/
  toFun : C(Rim (n + 3), Y) → A
  surjective : Function.Surjective toFun
  eq_zero_iff : ∀ f, toFun f = 0 ↔ f.Nullhomotopic
  eq_of_homotopic : ∀ f g, f.Homotopic g → toFun f = toFun g
  sum_eq_zero : ∀ F : C(Layer (n + 3) (n + 5), Y), ∑ i : Fin (n + 5), (-1 : ℤ) ^ i.val •
    toFun (F.comp (Layer.push (n + 3) i.succAbove)) = 0

/-- The classes in `π_{n+2}(Y, y)` for a simply connected space `Y`. -/
theorem nonempty_boundaryClass {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (n : ℕ) : Nonempty (BoundaryClass Y n (Additive (HomotopyGroup (Fin (n + 2)) Y y))) :=
  let ⟨c, h1, h2, h3, h4⟩ := exists_boundaryClass y n
  ⟨⟨c, h1, h2, h3, h4⟩⟩

variable {Y : Type} [TopologicalSpace Y] {n : ℕ} {A : Type} [AddCommGroup A]

theorem BoundaryClass.fold_eq_zero (c : BoundaryClass Y n A) (u : C(ObSimplex (n + 3), Y)) :
    c.toFun (u.comp (Layer.fold (n + 2))) = 0 :=
  (c.eq_zero_iff _).2 (((id_nullhomotopic _).comp_right u).comp_left _)

theorem BoundaryClass.const_eq_zero (c : BoundaryClass Y n A) (y : Y) :
    c.toFun (.const _ y) = 0 :=
  (c.eq_zero_iff _).2 ⟨y, .refl _⟩

namespace IsLayerMap

variable {K : AbstractSimplicialComplex V} {f : StdSimplex ℝ V → Y}

/-- **The obstruction cochain is a cocycle.** -/
theorem sum_obstruction_eq_zero (c : BoundaryClass Y n A) (hf : IsLayerMap K (n + 3) f)
    {a : Fin (n + 5) → V} (ha : IsTuple K a) :
    ∑ j : Fin (n + 5), (-1 : ℤ) ^ j.val • c.toFun (hf.restrict (ha.succAbove j)) = 0 := by
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (c.sum_eq_zero (hf.restrict ha))
  rw [hf.restrict_comp ha]

/-- **The obstruction step.** Let `f` be a map on the `(n + 2)`-skeleton of `K` and `z` a cochain on
the `(n + 2)`-simplices with `δz = -o(f)` for the obstruction cocycle `o(f)`. Then `f`, changed by
`z` on the `(n + 2)`-simplices and not changed on the `(n + 1)`-skeleton, extends to the
`(n + 3)`-skeleton. -/
theorem exists_step [PathConnectedSpace Y] (c : BoundaryClass Y n A)
    (hf : IsLayerMap K (n + 3) f) (z : (Fin (n + 3) → V) → A)
    (hz : ∀ a : Fin (n + 4) → V, ∀ ha : IsTuple K a, c.toFun (hf.restrict ha) +
      ∑ j : Fin (n + 4), (-1 : ℤ) ^ j.val • z (a ∘ j.succAbove) = 0) :
    ∃ f' : StdSimplex ℝ V → Y, IsLayerMap K (n + 4) f' ∧
      (∀ w : StdSimplex ℝ V, w.weights.support.card ≤ n + 2 → f' w = f w) ∧
      ∀ a : Fin (n + 3) → V, ∀ ha : IsTuple K a, ∃ v : C(ObSimplex (n + 3), Y),
        (∀ p, v p = f' (p.map a)) ∧ Layer.Change c.toFun (hf.face ha) v (z a) := by
  classical
  -- change the map on the `(n + 2)`-simplices
  have h1 (a : Fin (n + 3) → V) (ha : IsTuple K a) :=
    Layer.exists_change c.toFun c.surjective c.eq_of_homotopic (hf.face ha) (z a)
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  let v (a : Fin (n + 3) → V) : C(ObSimplex (n + 3), Y) :=
    if ha : IsTuple K a then (h1 a ha).choose else .const _ y
  have hv (a) (ha : IsTuple K a) : v a = (h1 a ha).choose := dite_eq_left ha
  obtain ⟨g, hg, hgl, hgt⟩ := exists_extension (hf.mono_left (Nat.le_succ (n + 2))) v
    fun a ha p hp => by rw [hv a ha]; exact (h1 a ha).choose_spec.2 p hp
  have hch (a) (ha : IsTuple K a) : Layer.Change c.toFun (hf.face ha) (hg.face ha) (z a) := by
    have : hg.face ha = v a := ContinuousMap.ext fun p => hgt a ha p
    rw [this, hv a ha]
    exact (h1 a ha).choose_spec.1
  -- the boundary maps are null-homotopic
  have hnull (a : Fin (n + 4) → V) (ha : IsTuple K a) : (hg.restrict ha).Nullhomotopic := by
    refine (c.eq_zero_iff _).1 ?_
    have hd := Layer.difference (c := c.toFun) c.sum_eq_zero c.fold_eq_zero (hf.restrict ha)
      (hg.restrict ha) (fun p hp => hgl _ ?_) (fun j => z (a ∘ j.succAbove)) fun j => by
        rw [hf.restrict_comp_facet ha j (ha.succAbove j),
          hg.restrict_comp_facet ha j (ha.succAbove j)]
        exact hch _ _
    · rw [← hz a ha, ← hd]
      abel
    · rw [StdSimplex.weights_map,
        Finsupp.support_mapDomain_of_nonneg (fun i => p.1.nonneg i)]
      exact card_image_le.trans (Nat.le_of_lt_succ hp)
  have h2 (a : Fin (n + 4) → V) (ha : IsTuple K a) := extend_rim (hnull a ha)
  let w (a : Fin (n + 4) → V) : C(ObSimplex (n + 4), Y) :=
    if ha : IsTuple K a then (h2 a ha).choose else .const _ y
  obtain ⟨g', hg', hgl', -⟩ := exists_extension hg w fun a ha p hp => by
    rw [show w a = (h2 a ha).choose from dite_eq_left ha]
    exact (h2 a ha).choose_spec ⟨p, hp⟩
  refine ⟨g', hg', fun x hx => (hgl' x (by omega)).trans (hgl x hx), fun a ha =>
    ⟨hg.face ha, fun p => (hgl' _ ?_).symm, hch a ha⟩⟩
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]
  exact card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin _).le)

end IsLayerMap

end TopComb.NerveMaps
