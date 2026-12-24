module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular

/-!
# Trisps

A *trisp* (triangulated space, Δ-complex) is modelled as a simplicial set in which every face of a
nondegenerate simplex is nondegenerate (`TopComb.IsTrisp`). The simplices of the trisp in the
sense of its gluing data are the nondegenerate simplices; the degenerate ones are added so that
maps of trisps, which may collapse simplices, are the maps of simplicial sets. The equivalence
with gluing data is in `TopComb.Trisp.Gluing`.

A *regular* trisp, one in which the vertices of every simplex are distinct, is a nonsingular
simplicial set in the sense of Mathlib (`SSet.Nonsingular`):
`TopComb.nonsingular_iff_injective_vertexAt`.

## Main statements

* `TopComb.isTrisp_iff_δ`: it is enough to look at the faces of codimension one;
* `TopComb.IsTrisp.map_mem_nonDegenerate_iff`: in a trisp, a simplicial operator sends a
  nondegenerate simplex to a nondegenerate simplex exactly when it is injective;
* `TopComb.nonsingular_iff_injective_vertexAt`: a simplicial set is nonsingular exactly when the
  vertices of every nondegenerate simplex are distinct;
* instances: nonsingular simplicial sets, in particular nerves of partial orders, are trisps.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb

/-- A simplicial set is a **trisp** if every face of a nondegenerate simplex is nondegenerate. -/
class IsTrisp (X : SSet.{u}) : Prop where
  /-- Faces of nondegenerate simplices are nondegenerate. -/
  map_mem_nonDegenerate (X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] {x : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate n) : X.map f.op x ∈ X.nonDegenerate m

variable {X Y : SSet.{u}}

/-- It is enough that the faces of codimension one of nondegenerate simplices are nondegenerate. -/
theorem isTrisp_iff_δ : IsTrisp X ↔ ∀ (n : ℕ) (x : X _⦋n + 1⦌), x ∈ X.nonDegenerate (n + 1) →
    ∀ i : Fin (n + 2), X.δ i x ∈ X.nonDegenerate n := by
  constructor
  · intro h n x hx i
    exact h.map_mem_nonDegenerate (SimplexCategory.δ i) hx
  · intro h
    refine ⟨fun {m n} f _ x hx => ?_⟩
    induction n generalizing m with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp (SimplexCategory.le_of_mono f)
      simp
    | succ n ih =>
      by_cases hf : Function.Surjective f.toOrderHom
      · have : Epi f := SimplexCategory.epi_iff_surjective.mpr hf
        have : IsIso f := isIso_of_mono_of_epi f
        obtain rfl : m = n + 1 := SimplexCategory.eq_of_isIso f
        rw [SimplexCategory.eq_id_of_isIso f]
        simpa using hx
      · obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hf
        have : Mono θ := mono_of_mono θ (SimplexCategory.δ i)
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        exact ih θ ‹_› _ (h n x hx i)

/-- In a trisp, a simplicial operator sends a nondegenerate simplex to a nondegenerate simplex
exactly when it is injective. -/
theorem IsTrisp.map_mem_nonDegenerate_iff [IsTrisp X] {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {x : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate n) : X.map f.op x ∈ X.nonDegenerate m ↔ Mono f :=
  ⟨fun h => X.mono_of_nonDegenerate ⟨_, h⟩ f x rfl, fun _ => map_mem_nonDegenerate X f hx⟩

/-- Nonsingular simplicial sets (regular trisps) are trisps. -/
instance (priority := 100) IsTrisp.of_nonsingular [X.Nonsingular] : IsTrisp X :=
  isTrisp_iff_δ.mpr fun _ _ hx i => SSet.nonDegenerate_δ hx i

/-- A simplicial set that embeds into a trisp is a trisp. -/
theorem IsTrisp.of_mono (f : X ⟶ Y) [Mono f] [IsTrisp Y] : IsTrisp X where
  map_mem_nonDegenerate g _ x hx := by
    rw [← SSet.nonDegenerate_iff_of_mono f] at hx ⊢
    rw [NatTrans.naturality_apply]
    exact map_mem_nonDegenerate Y g hx

/-- Being a trisp is invariant under isomorphism. -/
theorem IsTrisp.of_iso (e : X ≅ Y) [IsTrisp X] : IsTrisp Y := .of_mono e.inv

/-- Subcomplexes of trisps are trisps. -/
instance (A : X.Subcomplex) [IsTrisp X] : IsTrisp (A : SSet) := .of_mono A.ι

/-- The `i`-th vertex of an `n`-simplex. -/
def vertexAt {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x

/-- The vertices of a face (or degeneracy) are the vertices with the corresponding numbers. -/
theorem vertexAt_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (i : Fin (m + 1)) :
    vertexAt (X.map f.op x) i = vertexAt x (f.toOrderHom i) := by
  rw [vertexAt, vertexAt, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp]

/-- Maps of simplicial sets commute with vertices. -/
theorem vertexAt_app (F : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    vertexAt (F.app _ x) i = F.app _ (vertexAt x i) :=
  (NatTrans.naturality_apply F _ x).symm

/-- If the vertices of a simplex are distinct, its faces along different operators are
different. -/
theorem map_injective_of_vertexAt {n : ℕ} {x : X _⦋n⦌} (hx : Function.Injective (vertexAt x))
    {m : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌} (h : X.map f.op x = X.map g.op x) : f = g := by
  ext i : 3
  apply hx
  rw [← vertexAt_map, ← vertexAt_map, h]

/-- A simplex with distinct vertices is nondegenerate. -/
theorem mem_nonDegenerate_of_injective_vertexAt {n : ℕ} {x : X _⦋n⦌}
    (hx : Function.Injective (vertexAt x)) : x ∈ X.nonDegenerate n := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  rintro ⟨m, hm, f, y, rfl⟩
  have hf : Function.Injective f.toOrderHom := fun i j hij => hx (by
    rw [vertexAt_map, vertexAt_map, hij])
  have : Mono f := SimplexCategory.mono_iff_injective.mpr hf
  have := SimplexCategory.le_of_mono f
  omega

/-- The vertices of a nondegenerate simplex of a nonsingular simplicial set are distinct. -/
theorem injective_vertexAt [X.Nonsingular] {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) :
    Function.Injective (vertexAt x) := fun i j hij => by
  have h := SSet.Nonsingular.injective_map x hx hij
  simpa using SimplexCategory.congr_toOrderHom_apply h 0

/-- **Regular trisps.** A simplicial set is nonsingular exactly when the vertices of every
nondegenerate simplex are distinct. -/
theorem nonsingular_iff_injective_vertexAt : X.Nonsingular ↔
    ∀ (n : ℕ) (x : X _⦋n⦌), x ∈ X.nonDegenerate n → Function.Injective (vertexAt x) := by
  refine ⟨fun _ n x hx => injective_vertexAt hx, fun h => ⟨fun {n} x => ?_⟩⟩
  simp only [NatTrans.mono_iff_mono_app, mono_iff_injective]
  intro ⟨⟨k⟩⟩ a b hab
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective a
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  exact congrArg _ (map_injective_of_vertexAt (h n x.1 x.2) hab)

end TopComb
