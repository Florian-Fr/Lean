module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Order.Extension.Linear
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
public import TopComb.Trisp.Cells

/-!
# The trisp of an ordered simplicial complex

An *ordered* abstract simplicial complex is a complex `K` on a partially ordered vertex set in
which every simplex is a chain (`TopComb.IsOrderedComplex`), for example any complex on a linearly
ordered vertex set. Its trisp is the subcomplex `TopComb.orderedSSet K` of the nerve of the vertex
set formed by the increasing sequences whose members lie in a simplex of `K`. It is a regular
trisp.

## Main statements

* `TopComb.orderedSimplexEquiv`: the `n`-simplices of the trisp are the simplices of `K` with
  `n + 1` vertices, and `TopComb.orderedSimplexEquiv_face`: `B_f` is given by the vertices with
  numbers in the image of `f`;
* `TopComb.orderedRealizationHomeomorph`: the realization of the trisp is homeomorphic to the
  geometric realization of `K`, and the homeomorphism preserves barycentric coordinates
  (`TopComb.orderedRealizationHomeomorph_point`);
* `TopComb.posetNerveRealizationHomeomorph`: for a partially ordered set `P`, the realization of the
  nerve of `P` is homeomorphic to the realization of the order complex of `P`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology

open scoped Simplicial

namespace TopComb

open GluingData

variable {V : Type u} [PartialOrder V]

/-- An abstract simplicial complex on a partially ordered vertex set is **ordered** if the order is
total on every simplex. -/
def IsOrderedComplex (K : AbstractSimplicialComplex V) : Prop :=
  ∀ s ∈ K, IsChain (· ≤ ·) (s : Set V)

/-- A complex on a linearly ordered vertex set is ordered. -/
theorem isOrderedComplex_of_linearOrder {V : Type u} [LinearOrder V]
    (K : AbstractSimplicialComplex V) : IsOrderedComplex K :=
  fun _ _ _ _ _ _ _ => le_total _ _

/-- **The trisp of an ordered simplicial complex**: the increasing sequences of vertices that lie in
a simplex. -/
def orderedSSet (K : AbstractSimplicialComplex V) : (nerve V).Subcomplex where
  obj n := {x | ∃ s ∈ K, ∀ i, x.obj i ∈ s}
  map f x := by
    rintro ⟨s, hs, h⟩
    exact ⟨s, hs, fun i => h (f.unop.toOrderHom i)⟩

variable (K : AbstractSimplicialComplex V)

/-- The gluing data of the trisp of an ordered complex. -/
abbrev orderedGluing : GluingData.{u} := gluingData (orderedSSet K : SSet.{u})

theorem orderedGluing_isRegular : (orderedGluing K).IsRegular :=
  (gluingData_isRegular_iff _).mpr inferInstance

variable {K} {n : ℕ}

/-- The vertices of a simplex of the trisp, as elements of the vertex set of `K`. -/
def orderedVertex (x : (orderedGluing K).Simplex n) : Fin (n + 1) → V := (val x).1.obj

theorem strictMono_orderedVertex (x : (orderedGluing K).Simplex n) : StrictMono (orderedVertex x) :=
  (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp
    ((SSet.Subcomplex.mem_nonDegenerate_iff _ _).mp (val_mem_nonDegenerate x))

theorem orderedVertex_face {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (x : (orderedGluing K).Simplex n) :
    orderedVertex (face f x) = orderedVertex x ∘ f.toOrderHom := by
  have h := val_face f x
  exact congrArg (fun y : (orderedSSet K : SSet.{u}) _⦋m⦌ => y.1.obj) h

/-- The set of vertices of a simplex of the trisp. -/
def orderedVertices (x : (orderedGluing K).Simplex n) : Finset V :=
  Finset.univ.map ⟨orderedVertex x, (strictMono_orderedVertex x).injective⟩

@[simp]
theorem coe_orderedVertices (x : (orderedGluing K).Simplex n) :
    (orderedVertices x : Set V) = Set.range (orderedVertex x) := by simp [orderedVertices]

@[simp]
theorem card_orderedVertices (x : (orderedGluing K).Simplex n) :
    (orderedVertices x).card = n + 1 := by
  simp [orderedVertices]

theorem orderedVertices_mem (x : (orderedGluing K).Simplex n) : orderedVertices x ∈ K := by
  obtain ⟨s, hs, h⟩ := (val x).2
  refine K.isRelLowerSet_faces.mem_of_le hs (fun v hv => ?_)
    (Finset.card_pos.mp (by rw [card_orderedVertices]; omega))
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
  exact h i

/-- The simplex of the trisp with given vertices. -/
def orderedOfVertices (v : Fin (n + 1) → V) (hv : StrictMono v) {s : Finset V} (hs : s ∈ K)
    (h : ∀ i, v i ∈ s) : (orderedGluing K).Simplex n :=
  ofNonDegenerate (X := (orderedSSet K : SSet.{u})) (n := n) ⟨hv.monotone.functor, s, hs, h⟩
    ((SSet.Subcomplex.mem_nonDegenerate_iff _ _).mpr
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr hv))

@[simp]
theorem orderedVertex_ofVertices (v : Fin (n + 1) → V) (hv : StrictMono v) {s : Finset V}
    (hs : s ∈ K) (h : ∀ i, v i ∈ s) : orderedVertex (orderedOfVertices v hv hs h) = v := rfl

theorem orderedVertex_injective :
    Function.Injective (orderedVertex (K := K) (n := n)) := fun x y h => by
  apply val_injective
  apply Subtype.ext
  exact CategoryTheory.Functor.ext (fun i => congrFun h i) fun _ _ _ => Subsingleton.elim _ _

/-- Two increasing enumerations of the same finite set agree. -/
theorem strictMono_eq_of_range_eq {v w : Fin n → V} (hv : StrictMono v) (hw : StrictMono w)
    (h : Set.range v = Set.range w) : v = w := by
  exact (hv.range_inj_of_wellFoundedLT hw).mp h

/-- A finite chain has an increasing enumeration. -/
theorem exists_strictMono_range_eq {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V))
    (hc : s.card = n) : ∃ v : Fin n → V, StrictMono v ∧ Set.range v = s := by
  let e : Fin n ↪o LinearExtension V := Finset.orderEmbOfFin (α := LinearExtension V) s hc
  have he : Set.range e = (s : Set V) := Finset.range_orderEmbOfFin (α := LinearExtension V) s hc
  refine ⟨e, fun i j hij => ?_, he⟩
  have hi : (e i : V) ∈ (s : Set V) := he ▸ Set.mem_range_self i
  have hj : (e j : V) ∈ (s : Set V) := he ▸ Set.mem_range_self j
  have hne : (e i : V) ≠ e j := fun h => hij.ne (e.injective h)
  refine lt_of_le_of_ne ((hs hi hj hne).resolve_right fun h => ?_) hne
  have hL : toLinearExtension (α := V) (e j) ≤ toLinearExtension (α := V) (e i) :=
    (toLinearExtension (α := V)).monotone h
  exact not_lt_of_ge hL (e.strictMono hij)

/-- **The simplices of the trisp of an ordered complex** `K` are the simplices of `K`. -/
def orderedSimplexEquiv (hK : IsOrderedComplex K) (n : ℕ) :
    (orderedGluing K).Simplex n ≃ {s : Finset V // s ∈ K ∧ s.card = n + 1} :=
  Equiv.ofBijective (fun x => ⟨orderedVertices x, orderedVertices_mem x, card_orderedVertices x⟩)
    (by
    constructor
    · intro x y h
      refine orderedVertex_injective (strictMono_eq_of_range_eq (strictMono_orderedVertex x)
        (strictMono_orderedVertex y) ?_)
      rw [← coe_orderedVertices, ← coe_orderedVertices]
      exact congrArg (fun s => ((Subtype.val s : Finset V) : Set V)) h
    · rintro ⟨s, hs, hc⟩
      obtain ⟨v, hv, hr⟩ := exists_strictMono_range_eq (hK s hs) hc
      refine ⟨orderedOfVertices v hv hs fun i => ?_, Subtype.ext (Finset.coe_injective ?_)⟩
      · exact Finset.mem_coe.mp (hr ▸ Set.mem_range_self i)
      · exact (coe_orderedVertices _).trans hr)

@[simp]
theorem orderedSimplexEquiv_apply_coe (hK : IsOrderedComplex K) (x : (orderedGluing K).Simplex n) :
    (orderedSimplexEquiv hK n x : Finset V) = orderedVertices x := rfl

/-- The gluing map `B_f` takes the vertices with numbers in the image of `f`. -/
theorem orderedSimplexEquiv_face (hK : IsOrderedComplex K) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f]
    (x : (orderedGluing K).Simplex n) :
    ((orderedSimplexEquiv hK m (face f x) : Finset V) : Set V) =
      orderedVertex x '' Set.range f.toOrderHom := by
  rw [orderedSimplexEquiv_apply_coe, coe_orderedVertices, orderedVertex_face, Set.range_comp]

/-! ### The realization -/

section Realization

open _root_.AbstractSimplicialComplex TauCeti.SetLike

/-- The point of the closed simplex of `K` with given barycentric coordinates. -/
def orderedPoint (x : (orderedGluing K).Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    StandardSimplex (orderedVertices x) :=
  ⟨(t.map (orderedVertex x)).weights, by
    classical
    rw [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨StdSimplex.weights_nonneg, StdSimplex.total _, fun v hv => ?_⟩
    rw [← Finset.mem_coe, coe_orderedVertices]
    by_contra h
    exact Finsupp.mem_support_iff.mp hv (Finsupp.mapDomain_of_notMem_range _ _ h)⟩

theorem continuous_orderedPoint (x : (orderedGluing K).Simplex n) :
    Continuous (orderedPoint x) := by
  classical
  rw [continuous_induced_rng, continuous_pi_iff]
  intro v
  change Continuous fun t : StdSimplex ℝ (Fin (n + 1)) => (t.map (orderedVertex x)).weights v
  simp only [StdSimplex.weights_map_apply]
  fun_prop

theorem surjective_orderedPoint (x : (orderedGluing K).Simplex n) :
    Function.Surjective (orderedPoint x) := fun z => by
  let w : StdSimplex ℝ V := ⟨z.1, StandardSimplex.nonneg z, StandardSimplex.sum_eq_one z⟩
  have hw : (w.weights.support : Set V) ⊆ Set.range (orderedVertex x) := by
    rw [← coe_orderedVertices]
    exact_mod_cast StandardSimplex.support_subset z
  refine ⟨StdSimplex.comap (strictMono_orderedVertex x).injective w hw, Subtype.ext ?_⟩
  exact congrArg StdSimplex.weights
    (StdSimplex.map_comap (strictMono_orderedVertex x).injective w hw)

/-- The map from the glued space to the realization of `K`. -/
def orderedSpaceMap (K : AbstractSimplicialComplex V) :
    (orderedGluing K).Space ⟶ TopCat.of K.Realization :=
  spaceDesc (fun _ x => ⟨fun t => faceInclusion K ⟨orderedVertices x, orderedVertices_mem x⟩
      (orderedPoint x t), (continuous_faceInclusion K _).comp (continuous_orderedPoint x)⟩)
    fun m n f _ x t => by
      apply Subtype.ext
      refine (faceInclusion_val K _ _).trans (Eq.trans ?_ (faceInclusion_val K _ _).symm)
      change (t.map (orderedVertex (face f x))).weights =
        ((t.map f.toOrderHom).map (orderedVertex x)).weights
      rw [orderedVertex_face, StdSimplex.map_comp]

theorem orderedSpaceMap_point (x : (orderedGluing K).Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    orderedSpaceMap K (point x t) =
      faceInclusion K ⟨orderedVertices x, orderedVertices_mem x⟩ (orderedPoint x t) :=
  spaceDesc_point _ _ x t

theorem coe_orderedSpaceMap_point (x : (orderedGluing K).Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    (orderedSpaceMap K (point x t) : K.Realization).1 = (t.map (orderedVertex x)).weights := by
  rw [orderedSpaceMap_point]
  exact faceInclusion_val K _ _

theorem injective_orderedSpaceMap : Function.Injective (orderedSpaceMap K) := by
  intro z z' h
  obtain ⟨m, x, t, ht, rfl⟩ := exists_isInterior_point z
  obtain ⟨n, y, u, hu, rfl⟩ := exists_isInterior_point z'
  have hw : t.map (orderedVertex x) = u.map (orderedVertex y) := by
    rw [← StdSimplex.weights_inj, ← coe_orderedSpaceMap_point, h, coe_orderedSpaceMap_point]
  have key : ∀ {k : ℕ} (x : (orderedGluing K).Simplex k) {t : StdSimplex ℝ (Fin (k + 1))},
      IsInterior t → ((t.map (orderedVertex x)).weights.support : Set V) =
        Set.range (orderedVertex x) := by
    intro k x t ht
    ext v
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    constructor
    · intro hv
      by_contra h
      exact hv (Finsupp.mapDomain_of_notMem_range _ _ h)
    · rintro ⟨i, rfl⟩
      rw [StdSimplex.weights_map_apply_of_injective (strictMono_orderedVertex x).injective]
      exact (ht i).ne'
  have hr : Set.range (orderedVertex x) = Set.range (orderedVertex y) := by
    rw [← key x ht, hw, key y hu]
  obtain rfl : m = n := by
    have h1 := card_orderedVertices x
    have h2 := card_orderedVertices y
    have h3 : orderedVertices x = orderedVertices y := Finset.coe_injective (by simpa using hr)
    rw [h3] at h1
    omega
  obtain rfl : x = y :=
    orderedVertex_injective (strictMono_eq_of_range_eq (strictMono_orderedVertex x)
      (strictMono_orderedVertex y) hr)
  rw [StdSimplex.map_injective (strictMono_orderedVertex x).injective hw]

theorem exists_orderedSimplex (hK : IsOrderedComplex K) (s : Face K) :
    ∃ (n : ℕ) (x : (orderedGluing K).Simplex n), orderedVertices x = s.1 := by
  obtain ⟨n, hn⟩ : ∃ n, s.1.card = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (K.isRelLowerSet_faces.prop_of_mem s.2))
  exact ⟨n, (orderedSimplexEquiv hK n).symm ⟨s.1, s.2, hn⟩,
    congrArg Subtype.val ((orderedSimplexEquiv hK n).apply_symm_apply ⟨s.1, s.2, hn⟩)⟩

theorem isHomeomorph_orderedSpaceMap (hK : IsOrderedComplex K) :
    IsHomeomorph (orderedSpaceMap K) := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨(orderedSpaceMap K).hom.continuous, fun A hA => ?_, injective_orderedSpaceMap, ?_⟩
  · refine isClosed_iff_faceInclusion.mpr ?_
    rintro ⟨s, hs⟩
    obtain ⟨n, x, hx⟩ := exists_orderedSimplex hK ⟨s, hs⟩
    obtain rfl : orderedVertices x = s := hx
    have h := (continuous_orderedPoint x).isClosedMap _ (hA.preimage (continuous_point x))
    convert h using 1
    ext z
    constructor
    · rintro ⟨a, ha, haz⟩
      obtain ⟨t, rfl⟩ := surjective_orderedPoint x z
      rw [← orderedSpaceMap_point] at haz
      obtain rfl := injective_orderedSpaceMap haz
      exact ⟨t, ha, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨point x t, ht, orderedSpaceMap_point x t⟩
  · intro z
    obtain ⟨n, x, hx⟩ := exists_orderedSimplex hK (carrier K z)
    have hz := mem_convexHull_carrier K z
    rw [← hx] at hz
    obtain ⟨t, ht⟩ := surjective_orderedPoint x ⟨z.1, hz⟩
    refine ⟨point x t, Subtype.ext ?_⟩
    rw [coe_orderedSpaceMap_point]
    exact congrArg Subtype.val ht

/-- The space glued from the simplices of an ordered complex is homeomorphic to the geometric
realization of the complex. -/
def orderedSpaceHomeomorph (hK : IsOrderedComplex K) : (orderedGluing K).Space ≃ₜ K.Realization :=
  (isHomeomorph_orderedSpaceMap hK).homeomorph _

/-- **The realization of the trisp of an ordered simplicial complex** is homeomorphic to the
geometric realization of the complex. -/
def orderedRealizationHomeomorph (hK : IsOrderedComplex K) :
    |(orderedSSet K : SSet.{u})| ≃ₜ K.Realization :=
  (trispRealizationHomeomorph _).symm.trans (orderedSpaceHomeomorph hK)

/-- The homeomorphism preserves barycentric coordinates. -/
theorem orderedRealizationHomeomorph_point (hK : IsOrderedComplex K)
    (x : (orderedGluing K).Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (orderedRealizationHomeomorph hK (SSet.toTopObjMk (val x) t)).1 =
      (t.map (orderedVertex x)).weights := by
  rw [← trispRealizationHomeomorph_point]
  refine (congrArg (fun z => (orderedSpaceHomeomorph hK z).1)
    ((trispRealizationHomeomorph _).symm_apply_apply (point x t))).trans ?_
  exact coe_orderedSpaceMap_point x t

end Realization

/-! ### Partially ordered sets -/

section Poset

open TauCeti.AbstractSimplicialComplex

variable (P : Type u) [PartialOrder P]

theorem isOrderedComplex_orderComplex : IsOrderedComplex (orderComplex P) :=
  fun _ hs => (mem_orderComplex_iff.mp hs).2

/-- The trisp of the order complex of `P` is the nerve of `P`. -/
theorem orderedSSet_orderComplex : orderedSSet (orderComplex P) = ⊤ := by
  classical
  ext n x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine ⟨Finset.univ.image x.obj, mem_orderComplex_iff.mpr ⟨Finset.univ_nonempty.image _, ?_⟩,
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact x.monotone.isChain_range

/-- For a partially ordered set, the realization of the nerve is homeomorphic to the realization of
the order complex. -/
def posetNerveRealizationHomeomorph : |nerve P| ≃ₜ (orderComplex P).Realization :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso ((SSet.Subcomplex.topIso (nerve P)).symm ≪≫
    eqToIso (congrArg (fun A : (nerve P).Subcomplex => (A : SSet.{u}))
      (orderedSSet_orderComplex P).symm)))).trans
    (orderedRealizationHomeomorph (isOrderedComplex_orderComplex P))

end Poset

end TopComb
