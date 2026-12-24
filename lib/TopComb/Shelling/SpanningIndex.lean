module

public import TopComb.Shelling.Cohomology
public import TopComb.Shelling.EulerCharacteristic

/-!
# Spanning simplices with a given index set

The homotopy type and the cohomology of a shellable complex are described by its spanning simplices.
Here the results are stated for a family `G : A → X.N` that lists the spanning simplices, for
instance by certain chains of a poset or of a category:

* `TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_of_index`: the realization is
  homotopy equivalent to the wedge of the spheres `S^{dim (G a)}`;
* `TopComb.FaceLabeling.IsShelling.exists_cohomologyBasis_of_index`: the classes of the elementary
  cochains of the simplices `G a` of dimension `n` are a basis of the reduced cohomology in degree
  `n`;
* `TopComb.FaceLabeling.IsShelling.reducedTrispEulerChar_eq_of_index`: the reduced Euler
  characteristic.

For this, `TopComb.nonempty_sphereWedge_homeomorph` compares wedges of spheres with index sets that
correspond to each other.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3, p. 213.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial ContinuousMap

universe w' w u

namespace TopComb

/-- The wedge sum of a family of pointed spaces does not depend on the names of the indices. -/
theorem nonempty_wedgeSum_homeomorph {I : Type w} {J : Type w'} {X : J → Type*}
    [∀ j, TopologicalSpace (X j)] (e : I ≃ J) (b : ∀ j, X j) :
    Nonempty (TauCeti.WedgeSum (fun i => b (e i)) ≃ₜ TauCeti.WedgeSum b) := by
  have h : ∀ j, ∃ f : C(X j, TauCeti.WedgeSum fun i => b (e i)),
      f (b j) = TauCeti.WedgeSum.base _ ∧ ∀ (i : I) (h : e i = j) (x : X (e i)),
        f (h ▸ x) = TauCeti.WedgeSum.incl (fun i => b (e i)) i x := by
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    refine ⟨TauCeti.WedgeSum.incl (fun i => b (e i)) i, TauCeti.WedgeSum.incl_apply_self i,
      fun i' h x => ?_⟩
    obtain rfl := e.injective h
    rfl
  choose f hf hf' using h
  have hf' : ∀ (i : I) (x : X (e i)), f (e i) x = TauCeti.WedgeSum.incl (fun i => b (e i)) i x :=
    fun i x => hf' (e i) i rfl x
  exact ⟨{ toFun := TauCeti.WedgeSum.lift (fun i : I => TauCeti.WedgeSum.incl b (e i))
             (TauCeti.WedgeSum.base _) fun i => TauCeti.WedgeSum.incl_apply_self (e i)
           invFun := TauCeti.WedgeSum.lift f (TauCeti.WedgeSum.base _) hf
           left_inv := fun w => by
            induction w using TauCeti.WedgeSum.ind with
            | base => simp
            | incl i x => simp [hf']
           right_inv := fun w => by
            induction w using TauCeti.WedgeSum.ind with
            | base => simp
            | incl j x =>
              obtain ⟨i, rfl⟩ := e.surjective j
              simp [hf']
           continuous_toFun := (TauCeti.WedgeSum.lift _ _ _).continuous
           continuous_invFun := (TauCeti.WedgeSum.lift _ _ _).continuous }⟩

/-- Wedges of spheres of given dimensions, with index sets that correspond to each other, are
homeomorphic. -/
theorem nonempty_sphereWedge_homeomorph {I J : Type w} (e : I ≃ J) (dim : J → ℕ) :
    Nonempty (TopCat.sphereWedge.{w} (fun i => dim (e i)) ≃ₜ TopCat.sphereWedge.{w} dim) :=
  nonempty_wedgeSum_homeomorph e fun j => TopCat.sphereBasepoint.{w} (dim j)

namespace FaceLabeling.IsShelling

variable {X : SSet.{u}} [X.Nonsingular] {I : Type w} [LinearOrder I] [_root_.Finite I] [Nonempty I]
  {F : I → X.N} (hF : (nFaceLabeling X).IsShelling F)

include hF

/-- **The homotopy type of a shellable complex**, for a given list `G` of the spanning simplices. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_index {A : Type u} {G : A → X.N}
    (hG : Function.Injective G) (h : ∀ σ, (∃ a, G a = σ) ↔ σ ∈ (nFaceLabeling X).spanning F) :
    Nonempty (|X| ≃ₕ TopCat.sphereWedge.{u} fun a : A => (G a).dim) := by
  obtain ⟨φ⟩ := hF.nonempty_homotopyEquiv_sphereWedge_nerve
  let e : A ≃ (nFaceLabeling X).spanning F := .ofBijective
    (fun a => ⟨G a, (h _).mp ⟨a, rfl⟩⟩) ⟨fun a b hab => hG (congrArg Subtype.val hab), fun σ =>
      let ⟨a, ha⟩ := (h _).mpr σ.2
      ⟨a, Subtype.ext ha⟩⟩
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph e fun σ => σ.1.dim
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

/-- **A basis of the reduced cohomology of a shellable complex**, for a given list `G` of the
spanning simplices of dimension `n`. -/
theorem exists_cohomologyBasis_of_index (R : Type w') [Ring R] {n : ℕ} {B : Type*} {G : B → X.N}
    (hG : Function.Injective G)
    (h : ∀ σ, (∃ a, G a = σ) ↔ σ ∈ (nFaceLabeling X).spanning F ∧ σ.dim = n) :
    ∃ b : Module.Basis B R (reducedCellCohomology R R X n),
      ∀ a, ∀ σ : X.nonDegenerate n, N.mk σ.1 σ.2 = G a → ∃ h, b a = (pointClasses R R X n).mkQ
        (cellClass R R X n ⟨elementaryCochain R σ.1, h⟩) := by
  have hdim : ∀ a, ∃ σ : X.nonDegenerate n, N.mk σ.1 σ.2 = G a := fun a => by
    have hd := ((h _).mp ⟨a, rfl⟩).2
    generalize G a = x at hd
    obtain ⟨k, σ, rfl⟩ := x.mk_surjective
    obtain rfl : k = n := hd
    exact ⟨σ, rfl⟩
  choose σ hσ using hdim
  let φ : B ≃ {σ : X.nonDegenerate n // N.mk σ.1 σ.2 ∈ (nFaceLabeling X).spanning F} :=
    .ofBijective (fun a => ⟨σ a, by
      rw [hσ]
      exact ((h _).mp ⟨a, rfl⟩).1⟩) ⟨fun a b hab => by
        have hab : σ a = σ b := congrArg Subtype.val hab
        exact hG (by rw [← hσ, ← hσ, hab]), fun τ => by
        obtain ⟨a, ha⟩ := (h _).mpr ⟨τ.2, rfl⟩
        exact ⟨a, Subtype.ext (Subtype.ext (nMk_eq_nMk_iff.mp ((hσ a).trans ha)))⟩⟩
  refine ⟨(hF.spanningCohomologyBasis R n).reindex φ.symm, fun a τ hτ => ?_⟩
  obtain rfl : τ = σ a := Subtype.ext (nMk_eq_nMk_iff.mp (hτ.trans (hσ a).symm))
  refine ⟨hF.elementaryCochain_mem R (φ a), ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, hF.spanningCohomologyBasis_apply R n]
  rfl

/-- The reduced Euler characteristic of a shellable complex, for a given list `G` of the spanning
simplices. -/
theorem reducedTrispEulerChar_eq_of_index {A : Type*} {G : A → X.N} (hG : Function.Injective G)
    (h : ∀ σ, (∃ a, G a = σ) ↔ σ ∈ (nFaceLabeling X).spanning F) :
    reducedTrispEulerChar X = ∑ᶠ a, (-1 : ℤ) ^ (G a).dim := by
  rw [hF.reducedTrispEulerChar_eq, ← (Set.ext h : Set.range G = _), finsum_mem_range hG]

end FaceLabeling.IsShelling

end TopComb
