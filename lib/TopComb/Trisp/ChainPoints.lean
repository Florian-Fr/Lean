module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TopComb.Nerve.PosetProduct
public import TopComb.Trisp.OfComplex
public import TopComb.Trisp.Separation

/-!
# Points of a simplicial set that are given by weights on a chain

Let `P` be a poset and let `A` be a simplicial set. A family of simplices of `A`, one for every
monotone sequence in `P`, that is compatible with the simplicial operators
(`TopComb.PosetSimplices P A`) is the same as a map from the nerve of `P` to `A`, but `P` and `A`
may live in different universes. Such a family defines a map from the points with nonnegative
weights of sum `1` on a chain of `P` (`TopComb.ChainPoint P`) to the realization `|A|`
(`TopComb.PosetSimplices.toRealization`). If `P` is finite, this map is continuous.

These maps are used to compare the realizations of two simplicial sets by means of explicit
subdivisions of simplices.

## Main definitions and results

* `TopComb.ChainPoint P`: the points of the order complex of `P`, for a finite poset `P` with the
  topology given by the barycentric coordinates; this is a compact Hausdorff space;
* `TopComb.PosetSimplices.toRealization_map`: the image of the point `θ_* t` is the point `t` of the
  simplex given by the sequence `θ`;
* `TopComb.PosetSimplices.continuous_toRealization`.
-/

@[expose] public noncomputable section

universe u w

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

namespace TopComb

/-- The points of the order complex of a poset: weights with sum `1` on a chain. -/
def ChainPoint (P : Type w) [PartialOrder P] : Type w :=
  {x : StdSimplex ℝ P // IsChain (· ≤ ·) (x.weights.support : Set P)}

namespace ChainPoint

variable {P : Type w} [PartialOrder P]

instance : TopologicalSpace (ChainPoint P) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (ChainPoint P) := inferInstanceAs (T2Space (Subtype _))

theorem continuous_val : Continuous (Subtype.val : ChainPoint P → StdSimplex ℝ P) :=
  continuous_subtype_val

/-- The support of the image of a point of a simplex under a monotone sequence is a chain. -/
theorem isChain_support_map {K : Type*} [LinearOrder K] (θ : K →o P) (t : StdSimplex ℝ K) :
    IsChain (· ≤ ·) ((t.map θ).weights.support : Set P) := by
  classical
  refine θ.monotone.isChain_range.mono fun p hp => ?_
  by_contra h
  exact Finsupp.mem_support_iff.mp hp (Finsupp.mapDomain_of_notMem_range _ _ h)

/-- The point with the weights `t` on the members of a monotone sequence `θ`. -/
def map {K : Type*} [LinearOrder K] (θ : K →o P) (t : StdSimplex ℝ K) : ChainPoint P :=
  ⟨t.map θ, isChain_support_map θ t⟩

@[simp]
theorem map_val {K : Type*} [LinearOrder K] (θ : K →o P) (t : StdSimplex ℝ K) :
    (map θ t).1 = t.map θ := rfl

/-- A chain that contains the support of a point has an increasing enumeration, and the point is
given by weights on its members. -/
theorem exists_map_eq_of_subset (x : ChainPoint P) {s : Finset P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hx : x.1.weights.support ⊆ s) :
    ∃ (n : ℕ) (v : Fin (n + 1) →o P) (_ : StrictMono v) (t : StdSimplex ℝ (Fin (n + 1))),
      Set.range v = s ∧ map v t = x := by
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (x.1.support_weights_nonempty.mono hx)).ne'
  obtain ⟨v, hv, hr⟩ := exists_strictMono_range_eq hs hn
  have h : (x.1.weights.support : Set P) ⊆ Set.range v := hr ▸ Finset.coe_subset.mpr hx
  exact ⟨n, ⟨v, hv.monotone⟩, hv, StdSimplex.comap hv.injective x.1 h, hr,
    Subtype.ext (StdSimplex.map_comap hv.injective x.1 h)⟩

/-- Every point is an interior point of a simplex with distinct vertices. -/
theorem exists_map_eq (x : ChainPoint P) :
    ∃ (n : ℕ) (v : Fin (n + 1) →o P) (_ : StrictMono v) (t : StdSimplex ℝ (Fin (n + 1))),
      IsInterior t ∧ map v t = x := by
  obtain ⟨n, v, hv, t, hr, rfl⟩ := exists_map_eq_of_subset x x.2 subset_rfl
  refine ⟨n, v, hv, t, fun i => ?_, rfl⟩
  have hi : v i ∈ ((map v t).1.weights.support : Set P) := hr ▸ Set.mem_range_self i
  rw [Finset.mem_coe, Finsupp.mem_support_iff, map_val,
    StdSimplex.weights_map_apply_of_injective hv.injective] at hi
  exact lt_of_le_of_ne (StdSimplex.weights_nonneg _) hi.symm

/-- The points with support in a given set form a closed set. -/
theorem isClosed_support_subset (s : Set P) :
    IsClosed (Set.ofPred fun x : ChainPoint P => (x.1.weights.support : Set P) ⊆ s) := by
  have : (Set.ofPred fun x : ChainPoint P => (x.1.weights.support : Set P) ⊆ s) =
      ⋂ p ∈ sᶜ, {x | x.1.weights p = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h p hp => by_contra fun h' => hp (h (Finsupp.mem_support_iff.mpr h')),
      fun h p hp => by_contra fun h' => Finsupp.mem_support_iff.mp hp (h p h')⟩
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_eq
    ((StdSimplex.continuous_weights_apply ℝ p).comp continuous_val) continuous_const

instance [Finite P] : CompactSpace (ChainPoint P) := by
  classical
  have h : IsClosed (Set.ofPred fun x : StdSimplex ℝ P =>
      IsChain (· ≤ ·) (x.weights.support : Set P)) := by
    have : (Set.ofPred fun x : StdSimplex ℝ P => IsChain (· ≤ ·) (x.weights.support : Set P)) =
        ⋂ (p : P) (q : P) (_ : ¬ (p ≤ q ∨ q ≤ p)),
          {x | x.weights p * x.weights q = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mul_eq_zero]
      constructor
      · intro h p q hpq
        by_contra! h'
        exact hpq (h.total (Finsupp.mem_support_iff.mpr h'.1) (Finsupp.mem_support_iff.mpr h'.2))
      · intro h p hp q hq _
        by_contra h'
        exact (h p q h').elim (Finsupp.mem_support_iff.mp hp) (Finsupp.mem_support_iff.mp hq)
    rw [this]
    exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

variable (P) in
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex in
/-- The points given by weights on chains are the points of the realization of the order complex. -/
def equivRealization : ChainPoint P ≃ (orderComplex P).Realization where
  toFun x := ⟨x.1.weights, TauCeti.mem_standardGeometricComplex_space_iff.2
    ⟨x.1.nonneg, x.1.total, mem_orderComplex_iff.2 ⟨x.1.support_weights_nonempty, x.2⟩⟩⟩
  invFun z := ⟨⟨z.1, Realization.nonneg _ z, Realization.sum_eq_one _ z⟩,
    (mem_orderComplex_iff.1 (support_mem _ z)).2⟩

@[simp]
theorem equivRealization_val (x : ChainPoint P) : (equivRealization P x).1 = x.1.weights := rfl

@[simp]
theorem equivRealization_symm_val
    (z : (TauCeti.AbstractSimplicialComplex.orderComplex P).Realization) :
    ((equivRealization P).symm z).1.weights = z.1 := rfl

end ChainPoint

/-- A family of simplices of the simplicial set `A`, one for every monotone sequence in the poset
`P`, compatible with the simplicial operators. -/
structure PosetSimplices (P : Type w) [PartialOrder P] (A : SSet.{u}) where
  /-- The simplex of a monotone sequence. -/
  app (k : ℕ) (θ : Fin (k + 1) →o P) : A _⦋k⦌
  /-- Compatibility with the simplicial operators. -/
  app_comp {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) (θ : Fin (k + 1) →o P) :
    app m (θ.comp f.toOrderHom) = A.map f.op (app k θ)

namespace PosetSimplices

variable {P : Type w} [PartialOrder P] {A : SSet.{u}} (α : PosetSimplices P A)

/-- The images of a point in two simplices agree if the first one is an interior point of a simplex
with distinct vertices. -/
theorem toTopObjMk_app_eq {m n : ℕ} {v : Fin (n + 1) →o P} (hv : Function.Injective v)
    {s : StdSimplex ℝ (Fin (n + 1))} (θ : Fin (m + 1) →o P) (t : StdSimplex ℝ (Fin (m + 1)))
    (h : ((t.map θ).weights.support : Set P) ⊆ Set.range v) (hst : s.map v = t.map θ) :
    (SSet.toTopObjMk (α.app m θ) t : |A|) = SSet.toTopObjMk (α.app n v) s := by
  classical
  obtain ⟨k, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  have hf : ∀ i, θ (f.toOrderHom i) ∈ Set.range v := fun i => by
    refine h (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (ne_of_gt ?_)))
    rw [StdSimplex.map_map, StdSimplex.weights_map_apply]
    exact Finset.sum_pos (fun j _ => hu j) ⟨i, by simp⟩
  choose q hq using hf
  have hvle : ∀ {i j : Fin (n + 1)}, v i ≤ v j → i ≤ j := fun {i j} hij => by
    by_contra h'
    exact h' (hv (le_antisymm hij (v.monotone (not_le.mp h').le))).le
  let g : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨q, fun i j hij => hvle (by
    rw [hq, hq]
    exact θ.monotone (f.toOrderHom.monotone hij))⟩
  have hg : θ.comp f.toOrderHom = v.comp g.toOrderHom :=
    OrderHom.ext _ _ (funext fun i => (hq i).symm)
  have h1 : u.map g.toOrderHom = s := by
    refine StdSimplex.map_injective hv ?_
    rw [hst, StdSimplex.map_map, StdSimplex.map_map]
    exact congrArg (u.map ·) (funext fun i => hq i)
  refine (SSet.toTopObjMk_map f _ u).symm.trans ?_
  rw [← α.app_comp, hg, α.app_comp]
  exact (SSet.toTopObjMk_map g _ u).trans (congrArg _ h1)

/-- **The map to the realization.** The point with the weights `t` on a sequence `θ` is sent to the
point `t` of the simplex given by `θ`. -/
def toRealization (x : ChainPoint P) : |A| :=
  SSet.toTopObjMk (α.app _ x.exists_map_eq.choose_spec.choose)
    x.exists_map_eq.choose_spec.choose_spec.choose_spec.choose

theorem toRealization_map {k : ℕ} (θ : Fin (k + 1) →o P) (t : StdSimplex ℝ (Fin (k + 1))) :
    α.toRealization (.map θ t) = SSet.toTopObjMk (α.app k θ) t := by
  have h := (ChainPoint.map θ t).exists_map_eq.choose_spec.choose_spec.choose_spec.choose_spec
  have h2 := congrArg Subtype.val h.2
  refine (α.toTopObjMk_app_eq
    (ChainPoint.map θ t).exists_map_eq.choose_spec.choose_spec.choose.injective θ t ?_ h2).symm
  rw [← ChainPoint.map_val, ← h2, ChainPoint.map_val]
  intro p hp
  by_contra h'
  exact Finsupp.mem_support_iff.mp hp (Finsupp.mapDomain_of_notMem_range _ _ h')

/-- For a finite poset the map to the realization is continuous. -/
theorem continuous_toRealization [Finite P] : Continuous α.toRealization := by
  classical
  have := Fintype.ofFinite P
  let S : Finset P → Set (ChainPoint P) := fun s =>
    {x | IsChain (· ≤ ·) (s : Set P) ∧ (x.1.weights.support : Set P) ⊆ s}
  refine (locallyFinite_of_finite S).continuous ?_ (fun s => ?_) fun s => ?_
  · exact Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion.mpr ⟨x.1.weights.support, x.2, subset_rfl⟩
  · by_cases hs : IsChain (· ≤ ·) (s : Set P)
    · simpa only [S, hs, true_and] using ChainPoint.isClosed_support_subset (s : Set P)
    · simp [S, hs]
  · rw [continuousOn_iff_continuous_domRestrict]
    by_cases hs : IsChain (· ≤ ·) (s : Set P)
    swap
    · exact continuous_of_const fun x => (hs x.2.1).elim
    by_cases hne : s.Nonempty
    swap
    · refine continuous_of_const fun x => ?_
      obtain ⟨p, hp⟩ := x.1.1.support_weights_nonempty
      exact (hne ⟨p, x.2.2 hp⟩).elim
    obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
    obtain ⟨v, hv, hr⟩ := exists_strictMono_range_eq hs hn
    have hsub (x : S s) : (x.1.1.weights.support : Set P) ⊆ Set.range v := hr ▸ x.2.2
    have hc : Continuous fun x : S s => StdSimplex.comap hv.injective x.1.1 (hsub x) := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff,
        continuous_pi_iff]
      intro i
      exact (((StdSimplex.continuous_weights_apply ℝ (v i)).comp ChainPoint.continuous_val).comp
        continuous_subtype_val).congr fun x => (StdSimplex.weights_comap_apply _ _ _ _).symm
    refine ((SSet.continuous_toTopObjMk (α.app n ⟨v, hv.monotone⟩)).comp hc).congr fun x => ?_
    refine (α.toRealization_map _ _).symm.trans (congrArg α.toRealization (Subtype.ext ?_))
    exact StdSimplex.map_comap hv.injective _ _

/-- The composition of a family of simplices with a simplicial map. -/
@[simps]
def postcomp {B : SSet.{u}} (φ : A ⟶ B) : PosetSimplices P B where
  app k θ := φ.app _ (α.app k θ)
  app_comp f θ := by
    rw [α.app_comp]
    exact ConcreteCategory.congr_hom (φ.naturality f.op) _

theorem toTop_map_toRealization {B : SSet.{u}} (φ : A ⟶ B) (x : ChainPoint P) :
    SSet.toTop.map φ (α.toRealization x) = (α.postcomp φ).toRealization x := by
  obtain ⟨n, v, -, t, -, rfl⟩ := x.exists_map_eq
  rw [toRealization_map, toRealization_map, SSet.toTop_map_toTopObjMk]
  rfl

end PosetSimplices

end TopComb
