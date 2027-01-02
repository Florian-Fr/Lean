import Mathlib.Topology.Homotopy.Equiv

/-!
# A sandwich criterion for homotopy equivalences

Let `i : A → C` be a homotopy equivalence (up to homotopy) and let `f : J → A`, `g : A → J` satisfy
`g ∘ f ≃ id_J` and `i ∘ f ∘ g ≃ i`. Then `f ∘ g ≃ id_A`, so `f` and `g` are inverse homotopy
equivalences (`homotopyEquivOfSandwich`). This is how the first-plateau homotopy type is obtained:
`A` and `C` are the Vietoris–Rips thickenings at two scales `b < c` just above the simplex scale,
`i` is the inclusion, which is a homotopy equivalence by the criterion of Mémoli and Wang, and `J`
is the join `S^n * Q_d`.

`homotopic_of_comm` transports a homotopy equivalence along a commutative square of homotopy
equivalences: it is used to move the inclusions of Vietoris–Rips complexes to the inclusions of
their metric thickenings.
-/

open ContinuousMap

namespace SphericalRips

variable {J A C : Type*} [TopologicalSpace J] [TopologicalSpace A] [TopologicalSpace C]

/-- **Sandwich.** If `i` is homotopic to a homotopy equivalence and `i ∘ (f ∘ g) ≃ i`, then
`f ∘ g ≃ id`. -/
theorem homotopic_id_of_sandwich (f : C(J, A)) (g : C(A, J)) (i : C(A, C)) (e : A ≃ₕ C)
    (hi : e.toFun.Homotopic i) (h : (i.comp (f.comp g)).Homotopic i) :
    (f.comp g).Homotopic (ContinuousMap.id A) := by
  have h1 : (f.comp g).Homotopic ((e.invFun.comp e.toFun).comp (f.comp g)) := by
    simpa using (e.left_inv.comp (Homotopic.refl (f.comp g))).symm
  have h2 : ((e.invFun.comp e.toFun).comp (f.comp g)).Homotopic (e.invFun.comp i) := by
    have h3 : (e.toFun.comp (f.comp g)).Homotopic i :=
      (hi.comp (Homotopic.refl (f.comp g))).trans h
    simpa [ContinuousMap.comp_assoc] using (Homotopic.refl e.invFun).comp h3
  have h4 : (e.invFun.comp i).Homotopic (e.invFun.comp e.toFun) :=
    (Homotopic.refl e.invFun).comp hi.symm
  exact h1.trans (h2.trans (h4.trans e.left_inv))

/-- **Sandwich, as a homotopy equivalence** `A ≃ₕ J` with forward map `g` and inverse `f`. -/
def homotopyEquivOfSandwich (f : C(J, A)) (g : C(A, J)) (i : C(A, C)) (e : A ≃ₕ C)
    (hi : e.toFun.Homotopic i) (hgf : (g.comp f).Homotopic (ContinuousMap.id J))
    (h : (i.comp (f.comp g)).Homotopic i) : A ≃ₕ J where
  toFun := g
  invFun := f
  left_inv := homotopic_id_of_sandwich f g i e hi h
  right_inv := hgf

variable {A' B B' : Type*} [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']

/-- A map `iT` that commutes with a homotopy equivalence `k` through homotopy equivalences
`Eb`, `Ec` is homotopic to the homotopy equivalence `Eb⁻¹ ∘ k ∘ Ec`. -/
theorem homotopic_of_comm (Eb : A ≃ₕ B) (Ec : A' ≃ₕ B') (k : A ≃ₕ A') (iT : C(B, B'))
    (h : iT.comp Eb.toFun = Ec.toFun.comp k.toFun) :
    ((Eb.symm.trans k).trans Ec).toFun.Homotopic iT := by
  change ((Ec.toFun.comp k.toFun).comp Eb.invFun).Homotopic iT
  rw [← h, ContinuousMap.comp_assoc]
  simpa using (Homotopic.refl iT).comp Eb.right_inv

end SphericalRips
