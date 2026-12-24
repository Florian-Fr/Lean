module

public import TopComb.AcyclicCat.QuotientConditions
public import TopComb.Trisp.NerveLink

/-!
# The nerve of a quotient category as a trisp

Let a group `G` act on an acyclic category `C` such that the quotient `C/G` is acyclic. Then `G`
acts on the trisp `Δ(C)`, described by gluing data, and the projection `C ⥤ C/G` induces a map of
trisps `λ : Δ(C)/G ⟶ Δ(C/G)`.

## Main definitions and statements

* `TopComb.AcyclicCat.nerveGluingAction`: the action on the trisp `Δ(C)`;
* `TopComb.AcyclicCat.quotientGluingMap`: the map of trisps `λ`;
* `TopComb.AcyclicCat.quotientGluingMap_surjective`: `λ` is surjective;
* `TopComb.AcyclicCat.quotientGluingMap_injective_iff`: `λ` is injective if and only if
  Condition (C2) holds;
* `TopComb.injective_app_of_nonDegenerate`: a map of simplicial sets that preserves nondegenerate
  simplices and is injective on them is injective.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 14.2.
-/

@[expose] public section

open CategoryTheory Opposite SSet

open scoped Simplicial

universe w v u

namespace TopComb

/-- **Injectivity on nondegenerate simplices.** A map of simplicial sets that preserves
nondegenerate simplices and is injective on them is injective on all simplices. -/
theorem injective_app_of_nonDegenerate {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ (n : ℕ) (x : X _⦋n⦌), x ∈ X.nonDegenerate n → f.app _ x ∈ Y.nonDegenerate n)
    (hf' : ∀ (n : ℕ) (x y : X _⦋n⦌), x ∈ X.nonDegenerate n → y ∈ X.nonDegenerate n →
      f.app _ x = f.app _ y → x = y) (n : ℕ) :
    Function.Injective (f.app (op ⦋n⦌)) := by
  intro x y hxy
  obtain ⟨m, p, _, x', rfl⟩ := X.exists_nonDegenerate x
  obtain ⟨m', p', _, y', rfl⟩ := X.exists_nonDegenerate y
  have h₁ := NatTrans.naturality_apply f p.op x'.1
  have h₂ := hxy.symm.trans h₁
  have h₃ := hxy.symm.trans (hxy.trans (NatTrans.naturality_apply f p'.op y'.1))
  have h₄ := hxy.symm.trans h₁
  obtain rfl := Y.unique_nonDegenerate_dim _ p ⟨_, hf m _ x'.2⟩ h₄ p' ⟨_, hf m' _ y'.2⟩ h₃
  have h₅ := Y.unique_nonDegenerate_simplex _ p ⟨_, hf m _ x'.2⟩ h₄ p' ⟨_, hf m _ y'.2⟩ h₃
  obtain rfl := Y.unique_nonDegenerate_map _ p ⟨_, hf m _ x'.2⟩ h₄ p' ⟨_, hf m _ y'.2⟩ h₃
  rw [hf' m _ _ x'.2 y'.2 (congrArg Subtype.val h₅)]

namespace AcyclicCat

open GluingData

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C] {G : Type w} [Group G]

variable (ρ : G →* End (Cat.of C))

/-- The functor of a group element maps different objects of a chain to different objects. -/
theorem act_reflects (g : G) ⦃x y : C⦄ (f : x ⟶ y) (h : (act ρ g).obj x = (act ρ g).obj y) :
    MorphismProperty.identities C f :=
  (identities_iff f).2 (act_obj_injective ρ g h)

/-- If the quotient is acyclic, then the projection maps different objects of a chain to different
objects. -/
theorem quotientπ_reflects [IsAcyclicCat (QuotientCat ρ)] ⦃x y : C⦄ (f : x ⟶ y)
    (h : (quotientπ ρ).obj x = (quotientπ ρ).obj y) : MorphismProperty.identities C f :=
  (identities_iff f).2 ((isAcyclicCat_quotientCat_iff.1 ‹_›).eq (quotientπ_obj_eq_iff.1 h) f)

/-- **The action on the trisp** `Δ(C)`. -/
def nerveGluingAction : G →* End (nerveGluing C) where
  toFun g := End.of
    { app := fun n => ↾fun s : (nerveGluing C).Simplex n.unop.len =>
        nerveGluingMap (act ρ g) (act_reflects ρ g) s
      naturality := fun _ _ _ => rfl }
  map_one' := by
    apply End.ext
    ext n s
    refine simplexFunctorOf_injective (C := C) (n := n.unop.len) ?_
    exact congrArg (simplexFunctorOf (C := C) (n := n.unop.len) s ⋙ ·) (act_one ρ)
  map_mul' g h := by
    apply End.ext
    ext n s
    refine simplexFunctorOf_injective (C := C) (n := n.unop.len) ?_
    exact congrArg (simplexFunctorOf (C := C) (n := n.unop.len) s ⋙ ·) (act_mul ρ g h)

/-- A group element maps the simplex of a chain to the simplex of the image of the chain. -/
theorem simplexFunctorOf_nerveGluingAction (g : G) {n : ℕ} (s : (nerveGluing C).Simplex n) :
    simplexFunctorOf (C := C) (n := n) ((nerveGluingAction ρ g).asHom.app _ s) =
      simplexFunctorOf s ⋙ act ρ g := rfl

variable [IsAcyclicCat (QuotientCat ρ)]

/-- **The canonical map of trisps** `λ : Δ(C)/G ⟶ Δ(C/G)`. -/
noncomputable def quotientGluingMap :
    orbitGluing (nerveGluingAction ρ) ⟶ nerveGluing (QuotientCat ρ) :=
  orbitsDesc _
    { app := fun n => ↾fun s : (nerveGluing C).Simplex n.unop.len =>
        nerveGluingMap (quotientπ ρ) (quotientπ_reflects ρ) s
      naturality := fun _ _ _ => rfl } fun g => by
    ext n s
    refine simplexFunctorOf_injective (C := QuotientCat ρ) (n := n.unop.len) ?_
    exact congrArg (simplexFunctorOf (C := C) (n := n.unop.len) s ⋙ ·) (act_comp_quotientπ ρ g)

/-- The canonical map sends the orbit of the simplex of a chain to the simplex of the image of the
chain. -/
theorem simplexFunctorOf_quotientGluingMap {n : ℕ} (s : (nerveGluing C).Simplex n) :
    simplexFunctorOf (C := QuotientCat ρ) (n := n)
      ((quotientGluingMap ρ).app _ ((orbitsπ (nerveGluingAction ρ)).app _ s)) =
        simplexFunctorOf s ⋙ quotientπ ρ := rfl

/-- **The canonical map of trisps is surjective.** -/
theorem quotientGluingMap_surjective (n : ℕ) :
    Function.Surjective ((quotientGluingMap ρ).app (op ⦋n⦌ₛ)) := by
  intro t
  obtain ⟨s, hs⟩ := exists_comp_quotientπ_eq ρ (simplexFunctorOf (C := QuotientCat ρ) (n := n) t)
  have h : Function.Injective s.obj := by
    refine Function.Injective.of_comp (f := (quotientπ ρ).obj) ?_
    have h₁ := simplexFunctorOf_obj_injective (C := QuotientCat ρ) (n := n) t
    rw [← hs] at h₁
    exact h₁
  refine ⟨(orbitsπ (nerveGluingAction ρ)).app _ (simplexOfFunctor s h), ?_⟩
  exact simplexFunctorOf_injective (C := QuotientCat ρ) (n := n) hs

/-- The canonical map of nerves preserves and reflects nondegenerate simplices. -/
theorem quotientNerveMap_mem_nonDegenerate_iff {n : ℕ}
    (x : (orbitSSet (nerveAction ρ)) _⦋n⦌) :
    (quotientNerveMap ρ).app _ x ∈ (nerve (QuotientCat ρ)).nonDegenerate n ↔
      x ∈ (orbitSSet (nerveAction ρ)).nonDegenerate n := by
  obtain ⟨s, rfl⟩ := chainOrbit_surjective ρ x
  refine Iff.trans ?_
    (orbitsπ_mem_nonDegenerate_iff (X := nerve C) (nerveAction ρ) (n := n) s).symm
  refine (mem_nonDegenerate_iff_ne (C := QuotientCat ρ) (n := n) _).trans
    (Iff.trans ?_ (mem_nonDegenerate_iff_ne (C := C) (n := n) s).symm)
  refine forall_congr' fun i => not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact (identities_iff _).1
      (quotientπ_reflects ρ ((s : ComposableArrows C n).map (homOfLE i.castSucc_le_succ)) h)
  · exact congrArg (quotientπ ρ).obj h

/-- **The canonical map of trisps is injective if and only if Condition (C2) holds.** -/
theorem quotientGluingMap_injective_iff :
    (∀ n : ℕ, Function.Injective ((quotientGluingMap ρ).app (op ⦋n⦌ₛ))) ↔ ConditionC2 ρ := by
  constructor
  · intro h n
    refine injective_app_of_nonDegenerate (quotientNerveMap ρ)
      (fun n x hx => (quotientNerveMap_mem_nonDegenerate_iff ρ x).2 hx) ?_ n
    intro n x y hx hy hxy
    obtain ⟨s, rfl⟩ := chainOrbit_surjective ρ x
    obtain ⟨s', rfl⟩ := chainOrbit_surjective ρ y
    have hs := (mem_nonDegenerate_iff_injective (C := C) (n := n) s).1
      ((orbitsπ_mem_nonDegenerate_iff (X := nerve C) (nerveAction ρ) (n := n) s).1 hx)
    have hs' := (mem_nonDegenerate_iff_injective (C := C) (n := n) s').1
      ((orbitsπ_mem_nonDegenerate_iff (X := nerve C) (nerveAction ρ) (n := n) s').1 hy)
    have h₁ := h n (a₁ := (orbitsπ (nerveGluingAction ρ)).app _ (simplexOfFunctor s hs))
      (a₂ := (orbitsπ (nerveGluingAction ρ)).app _ (simplexOfFunctor s' hs'))
      (simplexFunctorOf_injective (C := QuotientCat ρ) (n := n) hxy)
    obtain ⟨g, hg⟩ := (orbitsπ_eq_iff (nerveGluingAction ρ)).1 h₁.symm
    exact chainOrbit_eq_iff.2
      ⟨g, congrArg (fun t => simplexFunctorOf (C := C) (n := n) t) hg⟩
  · intro h n x y hxy
    obtain ⟨s, rfl⟩ := orbitsπ_surjective (nerveGluingAction ρ) _ x
    obtain ⟨s', rfl⟩ := orbitsπ_surjective (nerveGluingAction ρ) _ y
    have h₁ : chainOrbit ρ (simplexFunctorOf (C := C) (n := n) s) =
        chainOrbit ρ (simplexFunctorOf (C := C) (n := n) s') :=
      h n (congrArg (fun t => simplexFunctorOf (C := QuotientCat ρ) (n := n) t) hxy)
    obtain ⟨g, hg⟩ := chainOrbit_eq_iff.1 h₁
    exact ((orbitsπ_eq_iff (nerveGluingAction ρ)).2
      ⟨g, simplexFunctorOf_injective (C := C) (n := n) hg⟩).symm

end AcyclicCat

end TopComb
