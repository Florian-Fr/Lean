module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.TopCat.Basic
public import TopComb.Graph.LoopGraphCat
public import TopComb.Hom.Coproduct

/-!
# Hom complexes as functors, and Hom complexes of subgraphs

* `HomCell.bifunctor`: the posets of cells of `Hom(T, G)` as a functor of two graphs with loops,
  contravariant in `T` and covariant in `G`.
* `FinLoopGraphCat`, `HomSp.bifunctor`: the category of finite graphs with loops, and the spaces
  `Hom(T, G)` as a functor of the graph `T` and the finite graph `G`.
* `HomSp.isClosedEmbedding_map`, `HomSp.range_map`: an embedding of the second relation as an
  induced subrelation induces a closed embedding of Hom complexes, whose image consists of the
  points without weight outside the subrelation.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 18.3, pp. 315–319.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory Opposite

namespace TopComb

open ProductComplex

universe u

/-! ### Functors -/

open scoped Classical in
/-- The poset of cells of `Hom(T, G)` as a functor, contravariant in `T` and covariant in `G`. -/
def HomCell.bifunctor : LoopGraphCat.{u}ᵒᵖ ⥤ LoopGraphCat.{u} ⥤ PartOrd.{u} where
  obj T :=
    { obj := fun G => PartOrd.of (HomCell T.unop.graph.Adj G.graph.Adj)
      map := fun φ => PartOrd.ofHom (HomCell.map (LoopGraphCat.hom φ))
      map_id := fun _ => PartOrd.hom_ext <| OrderHom.ext _ _ <| funext fun _ =>
        Subtype.ext <| funext fun _ => Subtype.ext image_id
      map_comp := fun φ ψ => PartOrd.hom_ext <| OrderHom.ext _ _ <| funext fun _ =>
        Subtype.ext <| funext fun _ => Subtype.ext
          (image_image (f := LoopGraphCat.hom φ) (g := LoopGraphCat.hom ψ)).symm }
  map ψ := { app := fun _ => PartOrd.ofHom (HomCell.comap (LoopGraphCat.hom ψ.unop)) }

/-- The category of finite graphs with loops. -/
abbrev FinLoopGraphCat : Type 1 :=
  ObjectProperty.FullSubcategory fun G : LoopGraphCat.{0} => Finite G.carrier

namespace FinLoopGraphCat

instance (G : FinLoopGraphCat) : Fintype G.obj.carrier := @Fintype.ofFinite _ G.property

/-- A finite graph as an object of the category. -/
def of {W : Type} [Finite W] (G : LoopGraph W) : FinLoopGraphCat := ⟨.of W G, ‹Finite W›⟩

end FinLoopGraphCat

open scoped Classical in
/-- The space `Hom(T, G)` as a functor, contravariant in the graph `T` and covariant in the finite
graph `G`. -/
def HomComplex.HomSp.bifunctor : LoopGraphCat.{0}ᵒᵖ ⥤ FinLoopGraphCat ⥤ TopCat.{0} where
  obj T :=
    { obj := fun G => TopCat.of (HomSp T.unop.graph.Adj G.obj.graph.Adj)
      map := fun φ => TopCat.ofHom (HomSp.map (LoopGraphCat.hom φ.hom))
      map_id := fun _ => TopCat.hom_ext HomSp.map_id
      map_comp := fun φ ψ => TopCat.hom_ext
        (HomSp.map_comp (LoopGraphCat.hom ψ.hom) (LoopGraphCat.hom φ.hom)) }
  map ψ := { app := fun _ => TopCat.ofHom (HomSp.comap (LoopGraphCat.hom ψ.unop)) }

/-! ### Subgraphs -/

namespace HomComplex.HomSp

variable {V W W' : Type} [Fintype W] [Fintype W'] {r : V → V → Prop} {s : W → W → Prop}
  {s' : W' → W' → Prop} [DecidableEq W']

theorem pt_map_apply {f : s →r s'} (hf : Function.Injective f) (x : HomSp r s) (v : V) (w : W) :
    (map f x).pt v (f w) = x.pt v w := by
  change HomK.push f (x.pt v) (f w) = _
  classical
  rw [HomK.push, show univ.filter (fun u => f u = f w) = {w} by ext u; simp [hf.eq_iff],
    sum_singleton]

/-- An injective homomorphism of the second relation induces an injective map. -/
theorem map_injective {f : s →r s'} (hf : Function.Injective f) :
    Function.Injective (map (r := r) f) := fun x y h =>
  ext <| funext fun v => funext fun w => by rw [← pt_map_apply hf x, h, pt_map_apply hf y]

/-- For an induced subrelation the image of `Hom(r, s) → Hom(r, s')` consists of the points without
weight outside the subrelation. -/
theorem range_map (f : s ↪r s') : Set.range (map (r := r) f.toRelHom) =
    {x | ∀ v, ∀ w ∉ Set.range f, x.pt v w = 0} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ v w hw
    refine (sum_congr (filter_false_of_mem fun u _ h => hw ⟨u, h⟩) fun _ _ => rfl).trans sum_empty
  · intro hy
    classical
    have hsum (v : V) : ∑ w, y.pt v (f w) = 1 := by
      rw [← y.sum_pt v]
      refine (sum_map univ f.toEmbedding (y.pt v)).symm.trans ?_
      refine sum_subset (subset_univ _) fun w _ hw => hy v w ?_
      rintro ⟨u, rfl⟩
      exact hw (mem_map_of_mem _ (mem_univ u))
    let x : HomSp r s := mk (fun v w => y.pt v (f w))
      ⟨fun v w => y.pt_nonneg v _, hsum, fun a b hab u w hu hw =>
        f.map_rel_iff.1 (y.rel hab hu hw)⟩
    refine ⟨x, ext <| funext fun v => funext fun w => ?_⟩
    by_cases hw : w ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hw
      exact pt_map_apply f.injective x v u
    · rw [hy v w hw]
      exact (sum_congr (filter_false_of_mem fun u _ h => hw ⟨u, h⟩) fun _ _ => rfl).trans sum_empty

/-- An injective homomorphism of the second relation induces a closed embedding. -/
theorem isClosedEmbedding_map {f : s →r s'}
    (hf : Function.Injective f) : Topology.IsClosedEmbedding (map (r := r) f) :=
  (map f).continuous.isClosedEmbedding (map_injective hf)

end HomComplex.HomSp

end TopComb
