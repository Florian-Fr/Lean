module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
public import TopComb.Trisp.SubdivisionMap

/-!
# The realization of a product of simplicial sets

For simplicial sets `X` and `Y` the two projections define a map `|X × Y| → |X| × |Y|`
(`TopComb.prodRealizationMap`). This map is a continuous bijection
(`TopComb.prodRealizationMap_bijective`). The space `|X × Y|` carries the topology that is coherent
with the products of closed simplices of `X` and `Y` (`TopComb.isOpen_preimage_prodRealizationMap`).
So the map is a homeomorphism for the product topology if one of the two spaces `|X|` and `|Y|` is
locally compact (`TopComb.prodRealizationHomeomorph`), for example if `X` or `Y` has only finitely
many nondegenerate simplices.

On the closed simplex of a pair `(x, y)` of `n`-simplices the map is the diagonal map to the product
of the closed simplices of `x` and `y`, so it is linear on every closed simplex. The preimage of the
product of two closed simplices of dimensions `m` and `n` is the image of the order complex of
`[0, m] × [0, n]`, see `TopComb.prodSimplices`.

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. 65 (1957),
  357–362.
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.21.
-/

@[expose] public noncomputable section

universe u u'

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

namespace TopComb

/-- The product of two simplicial sets, whose simplices may live in different universes. For
simplicial sets in the same universe it is the product `X ⊗ Y`, see `simplexProdIso`. -/
def simplexProd (X : SSet.{u}) (Y : SSet.{u'}) : SSet.{max u u'} where
  obj n := X.obj n × Y.obj n
  map f := ↾fun p => (X.map f p.1, Y.map f p.2)
  map_id n := by ext p <;> simp
  map_comp f g := by ext p <;> simp

open MonoidalCategory in
/-- The product of two simplicial sets in the same universe is their categorical product. -/
def simplexProdIso (X Y : SSet.{u}) : simplexProd X Y ≅ X ⊗ Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

variable (X : SSet.{u}) (Y : SSet.{u'})

/-- The map from the realization of the product of two simplicial sets to the product of the
realizations that is given by the two projections. -/
def prodRealizationMap : |simplexProd X Y| → |X| × |Y| :=
  realizationDesc (X := simplexProd X Y) fun _ p t =>
    (SSet.toTopObjMk p.1 t, SSet.toTopObjMk p.2 t)

variable {X Y}

theorem prodRealizationMap_compatible (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (p : (simplexProd X Y) _⦋n⦌)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    ((SSet.toTopObjMk (X.map θ.op p.1) t, SSet.toTopObjMk (Y.map θ.op p.2) t) : |X| × |Y|) =
      (SSet.toTopObjMk p.1 (t.map θ.toOrderHom), SSet.toTopObjMk p.2 (t.map θ.toOrderHom)) :=
  Prod.ext (SSet.toTopObjMk_map θ p.1 t) (SSet.toTopObjMk_map θ p.2 t)

/-- The values of the map on a closed simplex. -/
theorem prodRealizationMap_mk {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (t : StdSimplex ℝ (Fin (n + 1))) :
    prodRealizationMap X Y (SSet.toTopObjMk (X := simplexProd X Y) (n := n) (x, y) t) =
      (SSet.toTopObjMk x t, SSet.toTopObjMk y t) :=
  realizationDesc_mk (X := simplexProd X Y) prodRealizationMap_compatible (x, y) t

theorem continuous_prodRealizationMap : Continuous (prodRealizationMap X Y) :=
  continuous_realizationDesc (X := simplexProd X Y) prodRealizationMap_compatible fun _ p =>
    (SSet.continuous_toTopObjMk p.1).prodMk (SSet.continuous_toTopObjMk p.2)

/-- The simplices of the product of `X` and `Y` that lie over the product of two simplices `x` and
`y`: they are given by the monotone sequences in `[0, m] × [0, n]`. -/
def prodSimplices {m n : ℕ} (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    PosetSimplices (Fin (m + 1) × Fin (n + 1)) (simplexProd X Y) where
  app _ θ := (X.map (SimplexCategory.mkHom (OrderHom.fst.comp θ)).op x,
    Y.map (SimplexCategory.mkHom (OrderHom.snd.comp θ)).op y)
  app_comp f θ := Prod.ext
    (ConcreteCategory.congr_hom
      (X.map_comp (SimplexCategory.mkHom (OrderHom.fst.comp θ)).op f.op) x)
    (ConcreteCategory.congr_hom
      (Y.map_comp (SimplexCategory.mkHom (OrderHom.snd.comp θ)).op f.op) y)

/-- The projections of a point of the order complex of `[0, m] × [0, n]`. -/
def chainPointProj (P Q : Type*) [PartialOrder P] [PartialOrder Q] (w : ChainPoint (P × Q)) :
    StdSimplex ℝ P × StdSimplex ℝ Q := (w.1.map Prod.fst, w.1.map Prod.snd)

theorem chainPointProj_injective (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    Function.Injective (chainPointProj P Q) := fun w w' h => by
  refine Subtype.ext (StdSimplex.ext ?_)
  exact Finsupp.eq_of_mapDomain_eq_of_isChain_support _ _ w.1.nonneg w'.1.nonneg w.2 w'.2
    (congrArg (fun p => p.1.weights) h) (congrArg (fun p => p.2.weights) h)

/-- For all posets `P` and `Q` every pair of points of the order complexes of `P` and `Q` comes from
a point of the order complex of `P × Q`. -/
theorem exists_chainPointProj_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q] (s : ChainPoint P)
    (t : ChainPoint Q) : ∃ w, chainPointProj P Q w = (s.1, t.1) := by
  classical
  obtain ⟨z, hz⟩ := Nerve.orderComplexProdMap_bijective_of_poset.2
    ((ChainPoint.equivRealization P) s, (ChainPoint.equivRealization Q) t)
  refine ⟨(ChainPoint.equivRealization _).symm z,
    Prod.ext (StdSimplex.ext ?_) (StdSimplex.ext ?_)⟩
  · exact (Nerve.orderComplexProdMap_fst z).symm.trans (congrArg (fun p => p.1.1) hz)
  · exact (Nerve.orderComplexProdMap_snd z).symm.trans (congrArg (fun p => p.2.1) hz)

/-- **The product of two simplices** is the order complex of the product of the two linear
orders. -/
theorem chainPointProj_bijective (P Q : Type*) [LinearOrder P] [LinearOrder Q] :
    Function.Bijective (chainPointProj P Q) :=
  ⟨chainPointProj_injective P Q, fun ⟨s, t⟩ => exists_chainPointProj_eq
    ⟨s, fun _ _ _ _ _ => le_total _ _⟩ ⟨t, fun _ _ _ _ _ => le_total _ _⟩⟩

theorem continuous_chainPointProj (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    Continuous (chainPointProj P Q) :=
  ((StdSimplex.continuous_map ℝ _).comp ChainPoint.continuous_val).prodMk
    ((StdSimplex.continuous_map ℝ _).comp ChainPoint.continuous_val)

/-- The product of two closed simplices is homeomorphic to the order complex of the product of the
two linear orders. -/
def chainPointProdHomeomorph (P Q : Type*) [LinearOrder P] [LinearOrder Q] [Finite P] [Finite Q] :
    ChainPoint (P × Q) ≃ₜ StdSimplex ℝ P × StdSimplex ℝ Q :=
  (Equiv.ofBijective _ (chainPointProj_bijective P Q)).toHomeomorphOfContinuousClosed
    (continuous_chainPointProj P Q) (continuous_chainPointProj P Q).isClosedMap

/-- The map to the product of the realizations, over the product of two closed simplices. -/
theorem prodRealizationMap_toRealization {m n : ℕ} (x : X _⦋m⦌) (y : Y _⦋n⦌)
    (w : ChainPoint (Fin (m + 1) × Fin (n + 1))) :
    prodRealizationMap X Y ((prodSimplices x y).toRealization w) =
      (SSet.toTopObjMk x (w.1.map Prod.fst), SSet.toTopObjMk y (w.1.map Prod.snd)) := by
  obtain ⟨k, θ, -, t, -, rfl⟩ := w.exists_map_eq
  rw [PosetSimplices.toRealization_map]
  refine (prodRealizationMap_mk _ _ t).trans (Prod.ext ?_ ?_)
  · refine (SSet.toTopObjMk_map _ x t).trans ?_
    dsimp only
    rw [ChainPoint.map_val, StdSimplex.map_map]
    rfl
  · refine (SSet.toTopObjMk_map _ y t).trans ?_
    dsimp only
    rw [ChainPoint.map_val, StdSimplex.map_map]
    rfl

/-- Every point of `|X|` that is an interior point of a simplex comes from the interior point of a
nondegenerate simplex by means of a degeneracy map. -/
theorem exists_nonDegenerate_of_isInterior {k : ℕ} (x : X _⦋k⦌) {t : StdSimplex ℝ (Fin (k + 1))}
    (ht : IsInterior t) : ∃ (m : ℕ) (σ : ⦋k⦌ ⟶ ⦋m⦌) (x₀ : X.nonDegenerate m),
      X.map σ.op x₀.1 = x ∧ IsInterior (t.map σ.toOrderHom) ∧
      (SSet.toTopObjMk x t : |X|) = SSet.toTopObjMk x₀.1 (t.map σ.toOrderHom) := by
  obtain ⟨m, σ, _, x₀, h⟩ := X.exists_nonDegenerate x
  refine ⟨m, σ, x₀, h.symm,
    isInterior_map_of_surjective ht (SimplexCategory.epi_iff_surjective.mp ‹Epi σ›), ?_⟩
  rw [h, SSet.toTopObjMk_map]
  rfl

/-- Every point of `|X × Y|` lies over the product of two nondegenerate simplices, whose interiors
contain its images. -/
theorem exists_prodSimplices_eq (z : |simplexProd X Y|) :
    ∃ (m n : ℕ) (x : X.nonDegenerate m) (y : Y.nonDegenerate n)
      (w : ChainPoint (Fin (m + 1) × Fin (n + 1))), IsInterior (w.1.map Prod.fst) ∧
        IsInterior (w.1.map Prod.snd) ∧ (prodSimplices x.1 y.1).toRealization w = z := by
  obtain ⟨k, ⟨⟨x, y⟩, -⟩, t, ht, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  obtain ⟨m, σ, x₀, rfl, hσ, -⟩ := exists_nonDegenerate_of_isInterior x ht
  obtain ⟨n, τ, y₀, rfl, hτ, -⟩ := exists_nonDegenerate_of_isInterior y ht
  refine ⟨m, n, x₀, y₀, .map (σ.toOrderHom.prod τ.toOrderHom) t, ?_, ?_, ?_⟩
  · rw [ChainPoint.map_val, StdSimplex.map_map]
    exact hσ
  · rw [ChainPoint.map_val, StdSimplex.map_map]
    exact hτ
  · rw [PosetSimplices.toRealization_map]
    refine congrArg (SSet.toTopObjMk (X := simplexProd X Y) (n := k) · t) (Prod.ext ?_ ?_)
    · exact congrArg (fun f => X.map (Quiver.Hom.op f) x₀.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
    · exact congrArg (fun f => Y.map (Quiver.Hom.op f) y₀.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

variable (X Y) in
/-- **The realization of a product.** For all simplicial sets `X` and `Y` the map from `|X × Y|` to
`|X| × |Y|` is bijective. -/
theorem prodRealizationMap_bijective : Function.Bijective (prodRealizationMap X Y) := by
  constructor
  · intro z z' h
    obtain ⟨m, n, x, y, w, h1, h2, rfl⟩ := exists_prodSimplices_eq z
    obtain ⟨m', n', x', y', w', h1', h2', rfl⟩ := exists_prodSimplices_eq z'
    rw [prodRealizationMap_toRealization, prodRealizationMap_toRealization, Prod.mk.injEq] at h
    have hx := toTopObjMk_injective_of_isInterior h1 h1' h.1
    have hy := toTopObjMk_injective_of_isInterior h2 h2' h.2
    obtain rfl : m = m' := congrArg Sigma.fst hx
    obtain rfl : n = n' := congrArg Sigma.fst hy
    have hx' := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hx).2)
    have hy' := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hy).2)
    obtain rfl := hx'.1
    obtain rfl := hy'.1
    have h' : chainPointProj _ _ w = chainPointProj _ _ w' := Prod.ext hx'.2 hy'.2
    rw [chainPointProj_injective _ _ h']
  · rintro ⟨a, b⟩
    obtain ⟨m, x, s, -, rfl⟩ := exists_toTopObjMk_nonDegenerate a
    obtain ⟨n, y, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate b
    obtain ⟨w, hw⟩ := (chainPointProj_bijective _ _).2 (s, t)
    refine ⟨(prodSimplices x.1 y.1).toRealization w, ?_⟩
    rw [prodRealizationMap_toRealization]
    exact congrArg (fun p : _ × _ => ((SSet.toTopObjMk x.1 p.1, SSet.toTopObjMk y.1 p.2) :
      |X| × |Y|)) hw

/-- **The product of two closed simplices** is the image of the order complex of
`[0, m] × [0, n]`, a union of closed simplices of `|X × Y|`. -/
theorem image_range_prodSimplices {m n : ℕ} (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    prodRealizationMap X Y '' Set.range (prodSimplices x y).toRealization =
      Set.range (SSet.toTopObjMk x) ×ˢ Set.range (SSet.toTopObjMk y) := by
  ext p
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [prodRealizationMap_toRealization]
    exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  · rintro ⟨⟨s, hs⟩, t, ht⟩
    obtain ⟨w, hw⟩ := (chainPointProj_bijective _ _).2 (s, t)
    refine ⟨_, ⟨w, rfl⟩, ?_⟩
    rw [prodRealizationMap_toRealization]
    exact Prod.ext ((congrArg (fun p => SSet.toTopObjMk x p.1) hw).trans hs)
      ((congrArg (fun p => SSet.toTopObjMk y p.2) hw).trans ht)

/-- **The topology of `|X × Y|`** is coherent with the products of the closed simplices of `X` and
`Y`: the preimage of a subset `S` of `|X| × |Y|` is open if and only if the preimages of `S` under
all products of characteristic maps are open. -/
theorem isOpen_preimage_prodRealizationMap (S : Set (|X| × |Y|)) :
    IsOpen (prodRealizationMap X Y ⁻¹' S) ↔ ∀ (m n : ℕ) (x : X _⦋m⦌) (y : Y _⦋n⦌),
      IsOpen (Prod.map (SSet.toTopObjMk x) (SSet.toTopObjMk y) ⁻¹' S) := by
  constructor
  · intro h m n x y
    have h1 := (h.preimage (prodSimplices x y).continuous_toRealization).preimage
      (chainPointProdHomeomorph (Fin (m + 1)) (Fin (n + 1))).symm.continuous
    convert h1 using 1
    ext p
    obtain ⟨w, rfl⟩ := (chainPointProdHomeomorph (Fin (m + 1)) (Fin (n + 1))).surjective p
    rw [Set.mem_preimage, Set.mem_preimage, Homeomorph.symm_apply_apply, Set.mem_preimage,
      Set.mem_preimage, prodRealizationMap_toRealization]
    rfl
  · refine fun h => realization_isOpen_iff.mpr fun n p => ?_
    have h1 := (h n n p.1 p.2).preimage (continuous_id.prodMk continuous_id)
    convert h1 using 1
    ext t
    exact (congrArg (· ∈ S) (prodRealizationMap_mk p.1 p.2 t)).to_iff

/-- A map on the product of a locally compact space `A` and the realization of a simplicial set is
continuous if it is continuous on the products of `A` with the closed simplices. -/
theorem continuous_of_forall_prod_simplex {A Z : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace Z] {g : A × |Y| → Z}
    (h : ∀ (n : ℕ) (y : Y _⦋n⦌),
      Continuous fun p : A × StdSimplex ℝ (Fin (n + 1)) => g (p.1, SSet.toTopObjMk y p.2)) :
    Continuous g := by
  have h1 (b : |Y|) : Continuous fun a => g (a, b) := by
    obtain ⟨n, y, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate b
    exact (h n y.1).comp (continuous_id.prodMk continuous_const)
  let G : |Y| → C(A, Z) := fun b => ⟨fun a => g (a, b), h1 b⟩
  have hG : Continuous G := realization_continuous_iff.mpr fun n y =>
    (ContinuousMap.curry ⟨fun p : StdSimplex ℝ (Fin (n + 1)) × A => g (p.2, SSet.toTopObjMk y p.1),
      (h n y).comp continuous_swap⟩).continuous
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

variable (X Y) in
/-- The bijection from `|X × Y|` to `|X| × |Y|`. -/
def prodRealizationEquiv : |simplexProd X Y| ≃ |X| × |Y| :=
  Equiv.ofBijective _ (prodRealizationMap_bijective X Y)

/-- The inverse map is continuous on the products of closed simplices. -/
theorem continuous_prodRealizationEquiv_symm_simplex {m n : ℕ} (x : X _⦋m⦌) (y : Y _⦋n⦌) :
    Continuous fun p : StdSimplex ℝ (Fin (m + 1)) × StdSimplex ℝ (Fin (n + 1)) =>
      (prodRealizationEquiv X Y).symm (SSet.toTopObjMk x p.1, SSet.toTopObjMk y p.2) := by
  refine ((prodSimplices x y).continuous_toRealization.comp
    (chainPointProdHomeomorph (Fin (m + 1)) (Fin (n + 1))).symm.continuous).congr fun p => ?_
  obtain ⟨w, rfl⟩ := (chainPointProdHomeomorph (Fin (m + 1)) (Fin (n + 1))).surjective p
  rw [Function.comp_apply, Homeomorph.symm_apply_apply, eq_comm, Equiv.symm_apply_eq]
  exact (prodRealizationMap_toRealization x y w).symm

/-- The inverse map is continuous if one of the two factors is locally compact. -/
theorem continuous_prodRealizationEquiv_symm
    (h : LocallyCompactSpace |X| ∨ LocallyCompactSpace |Y|) :
    Continuous (prodRealizationEquiv X Y).symm := by
  rcases h with h | h
  · refine continuous_of_forall_prod_simplex (A := |X|) fun n y => ?_
    refine (continuous_of_forall_prod_simplex (A := StdSimplex ℝ (Fin (n + 1))) (Y := X)
      (g := fun p => (prodRealizationEquiv X Y).symm (p.2, SSet.toTopObjMk y p.1))
      fun m x => ?_).comp continuous_swap
    exact (continuous_prodRealizationEquiv_symm_simplex x y).comp continuous_swap
  · refine (continuous_of_forall_prod_simplex (A := |Y|) (Y := X)
      (g := fun p => (prodRealizationEquiv X Y).symm (p.2, p.1)) fun m x => ?_).comp continuous_swap
    refine (continuous_of_forall_prod_simplex (A := StdSimplex ℝ (Fin (m + 1))) (Y := Y)
      (g := fun p => (prodRealizationEquiv X Y).symm (SSet.toTopObjMk x p.1, p.2))
      fun n y => ?_).comp continuous_swap
    exact continuous_prodRealizationEquiv_symm_simplex x y

variable (X Y) in
/-- **The realization of a product** `X × Y` is homeomorphic to the product `|X| × |Y|` if one of
the two factors is locally compact. -/
def prodRealizationHomeomorph (h : LocallyCompactSpace |X| ∨ LocallyCompactSpace |Y|) :
    |simplexProd X Y| ≃ₜ |X| × |Y| where
  toEquiv := prodRealizationEquiv X Y
  continuous_toFun := continuous_prodRealizationMap
  continuous_invFun := continuous_prodRealizationEquiv_symm h

@[simp]
theorem prodRealizationHomeomorph_apply (h : LocallyCompactSpace |X| ∨ LocallyCompactSpace |Y|)
    (z : |simplexProd X Y|) : prodRealizationHomeomorph X Y h z = prodRealizationMap X Y z := rfl

/-- The realization of a simplicial set with finitely many nondegenerate simplices is compact. -/
theorem compactSpace_realization [X.Finite] : CompactSpace |X| := by
  have h : (⋃ s : X.N, Set.range (SSet.toTopObjMk (X := X) s.simplex)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨n, x, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate z
    exact Set.mem_iUnion.mpr ⟨N.mk x.1 x.2, t, rfl⟩
  exact ⟨h ▸ isCompact_iUnion fun s => isCompact_range (SSet.continuous_toTopObjMk _)⟩

end TopComb
