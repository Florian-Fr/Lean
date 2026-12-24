module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.AcyclicCat.NervePoint
public import TopComb.Trisp.ProductRealization

/-!
# The nerve of the product of two categories

The two projections of `C × D` define a map `|N(C × D)| → |N C| × |N D|`
(`TopComb.AcyclicCat.nerveProdMap`). For all categories it is a continuous bijection, which is a
homeomorphism for the topology of the product that is coherent with the products of closed
simplices. It is a homeomorphism for the product topology if `|N C|` or `|N D|` is locally compact
(`TopComb.AcyclicCat.nerveProdHomeomorph`), for example if `C` or `D` is a finite acyclic category.

The map is linear on every closed simplex, and the products of closed simplices of `|N C|` and
`|N D|` are unions of images of closed simplices of `|N(C × D)|`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.21.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

universe v u v' u'

namespace TopComb.AcyclicCat

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]

/-- The nerve of a product of categories is the product of the nerves. -/
def nerveProdIso : nerve (C × D) ≅ simplexProd (nerve C) (nerve D) :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun F => (F ⋙ CategoryTheory.Prod.fst C D, F ⋙ CategoryTheory.Prod.snd C D)
        invFun := fun p => Functor.prod' p.1 p.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun _ => rfl

/-- The map `|N(C × D)| → |N C| × |N D|` that is given by the two projections. -/
def nerveProdMap (z : |nerve (C × D)|) : |nerve C| × |nerve D| :=
  prodRealizationMap _ _ (SSet.toTop.map (nerveProdIso C D).hom z)

variable {C D}

/-- The values of the map on the closed simplex given by a chain `F` in `C × D`: both coordinates
have the same weights. -/
theorem nerveProdMap_mk {n : ℕ} (F : Fin (n + 1) ⥤ C × D) (t : StdSimplex ℝ (Fin (n + 1))) :
    nerveProdMap C D (SSet.toTopObjMk (X := nerve (C × D)) (n := n) F t) =
      (SSet.toTopObjMk (X := nerve C) (n := n) (F ⋙ CategoryTheory.Prod.fst C D) t,
        SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ CategoryTheory.Prod.snd C D) t) := by
  refine (congrArg (prodRealizationMap (nerve C) (nerve D))
    (SSet.toTop_map_toTopObjMk (X := nerve (C × D)) (nerveProdIso C D).hom F t)).trans ?_
  exact prodRealizationMap_mk (X := nerve C) (Y := nerve D) _ _ t

variable (C D)

theorem continuous_nerveProdMap : Continuous (nerveProdMap C D) :=
  continuous_prodRealizationMap.comp (SSet.toTop.map (nerveProdIso C D).hom).hom.continuous

/-- The map from `|N(C × D)|` to `|N C| × |N D|` is a bijection for all categories. -/
theorem nerveProdMap_bijective : Function.Bijective (nerveProdMap C D) :=
  (prodRealizationMap_bijective _ _).comp
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveProdIso C D))).bijective

/-- The space `|N(C × D)|` carries the topology that is coherent with the products of the closed
simplices of `|N C|` and `|N D|`. -/
theorem isOpen_preimage_nerveProdMap (S : Set (|nerve C| × |nerve D|)) :
    IsOpen (nerveProdMap C D ⁻¹' S) ↔
      ∀ (m n : ℕ) (x : (nerve C) _⦋m⦌) (y : (nerve D) _⦋n⦌),
        IsOpen (Prod.map (SSet.toTopObjMk x) (SSet.toTopObjMk y) ⁻¹' S) :=
  ((TopCat.homeoOfIso (SSet.toTop.mapIso (nerveProdIso C D))).isOpen_preimage).trans
    (isOpen_preimage_prodRealizationMap S)

/-- **The realization of the nerve of a product.** The space `|N(C × D)|` is homeomorphic to
`|N C| × |N D|` if one of the two factors is locally compact. -/
def nerveProdHomeomorph (h : LocallyCompactSpace |nerve C| ∨ LocallyCompactSpace |nerve D|) :
    |nerve (C × D)| ≃ₜ |nerve C| × |nerve D| :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveProdIso C D))).trans (prodRealizationHomeomorph _ _ h)

@[simp]
theorem nerveProdHomeomorph_apply
    (h : LocallyCompactSpace |nerve C| ∨ LocallyCompactSpace |nerve D|) (z : |nerve (C × D)|) :
    nerveProdHomeomorph C D h z = nerveProdMap C D z := rfl

/-- The realization of the nerve of a finite acyclic category is compact. -/
theorem compactSpace_nerve [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] :
    CompactSpace |nerve C| := by
  have : (nerve C).HasDimensionLT (Nat.card C) := ⟨fun n hn => by
    refine Set.eq_univ_of_forall fun s => ?_
    by_contra hs
    have := lt_card_of_nonDegenerate ⟨s, (mem_nonDegenerate_iff_notMem_degenerate _ _).2 hs⟩
    lia⟩
  have := finite_of_hasDimensionLT (nerve C) (Nat.card C) fun _ _ => inferInstance
  exact compactSpace_realization

/-- The realization of the nerve of a finite acyclic category is locally compact. -/
theorem locallyCompactSpace_nerve [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] :
    LocallyCompactSpace |nerve C| := by
  have := compactSpace_nerve C
  infer_instance

/-- The preimage of the product of two closed simplices is a union of closed simplices: it consists
of the points that are given by weights on a chain in the product of the two linear orders. -/
theorem nerveProdMap_mem_prod_iff {m n : ℕ} (x : Fin (m + 1) ⥤ C) (y : Fin (n + 1) ⥤ D)
    (z : |nerve (C × D)|) :
    nerveProdMap C D z ∈ Set.range (SSet.toTopObjMk (X := nerve C) (n := m) x) ×ˢ
        Set.range (SSet.toTopObjMk (X := nerve D) (n := n) y) ↔
      ∃ (k : ℕ) (θ : Fin (k + 1) →o Fin (m + 1)) (τ : Fin (k + 1) →o Fin (n + 1)),
        z ∈ Set.range (SSet.toTopObjMk (X := nerve (C × D)) (n := k)
          (Functor.prod' (θ.monotone.functor ⋙ x) (τ.monotone.functor ⋙ y))) := by
  constructor
  · intro h
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
      (image_range_prodSimplices (X := nerve C) (Y := nerve D) (m := m) (n := n) x y).ge h
    obtain ⟨k, θ, -, t, -, rfl⟩ := w.exists_map_eq
    refine ⟨k, OrderHom.fst.comp θ, OrderHom.snd.comp θ, t, (nerveProdMap_bijective C D).1 ?_⟩
    rw [← hw, PosetSimplices.toRealization_map]
    exact (nerveProdMap_mk _ t).trans (prodRealizationMap_mk _ _ t).symm
  · rintro ⟨k, θ, τ, t, rfl⟩
    rw [nerveProdMap_mk]
    exact ⟨⟨t.map θ, (SSet.toTopObjMk_map (X := nerve C) (SimplexCategory.mkHom θ) x t).symm⟩,
      ⟨t.map τ, (SSet.toTopObjMk_map (X := nerve D) (SimplexCategory.mkHom τ) y t).symm⟩⟩

end TopComb.AcyclicCat
