module

public import TopComb.TransformationGroups.BorelConnecting.Boundary
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# The connecting homomorphism `π₂(B W) → π₁(Z)` of the Borel fibration

The boundary maps of `TopComb.TransformationGroups.BorelConnecting.Boundary` for `n = 1`, with
values in fundamental groups. A class of `π₂(B W)` is represented by a square in `B W` whose
boundary goes to the base point. A square `Λ` in the total space over it, which is constant on the
sides `s = 0`, `t = 0` and `t = 1`, has a loop in the fibre as its side `s = 1`; the connecting
homomorphism sends the class of the square to the class of this loop.

* `TopComb.OrbitLoops.connecting`: `π₂(B W) → π₁(Z, z)` for `Z → E W ×_W Z → B W`;
* `TopComb.OrbitLoops.groupConnecting`: the isomorphism `π₂(B W) ≅ π₁(W, 1)` for `W → E W → B W`;
* `TopComb.OrbitLoops.connecting_mk`, `TopComb.OrbitLoops.groupConnecting_mk`: the description by
  squares;
* `TopComb.OrbitLoops.connecting_eq`: the first map is the inverse of the second one, followed by
  the map of `w ↦ w z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti MulAction
open scoped unitInterval Topology.Homotopy

universe u

namespace TopComb.OrbitLoops

variable {W Z : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [TopologicalSpace Z] [MulAction W Z] [ContinuousSMul W Z]

/-- The map induced on `π₁`, read in fundamental groups. -/
theorem pi1MulEquiv_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) (a : π_ 1 X x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (HomotopyGroup.map f hf a) =
      FundamentalGroup.mapOfEq f hf (HomotopyGroup.pi1MulEquivFundamentalGroup a) :=
  HomotopyGroup.pi1EquivFundamentalGroup_map f hf a

variable (W) in
/-- The second homotopy group of `B W`, with the first coordinate of the square singled out. -/
def pi2Equiv : π_ 2 (MilnorJoin.Base W) (proj W (vertex W)) ≃*
    HomotopyGroup (Option (Fin 1)) (MilnorJoin.Base W) (proj W (vertex W)) :=
  HomotopyGroup.congrMulEquiv (finSuccEquiv 1)

variable (W) in
/-- **The connecting homomorphism** `π₂(B W) → π₁(Z, z)` of the fibration `Z → E W ×_W Z → B W`. -/
def connecting (z : Z) :
    π_ 2 (MilnorJoin.Base W) (proj W (vertex W)) →* FundamentalGroup Z z :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.toMonoidHom.comp
    ((borelBoundary W (Fin 1) z).comp (pi2Equiv W).toMonoidHom)

variable (W) in
/-- **The connecting isomorphism** `π₂(B W) ≅ π₁(W, 1)` of the bundle `W → E W → B W`. -/
def groupConnecting :
    π_ 2 (MilnorJoin.Base W) (proj W (vertex W)) ≃* FundamentalGroup W 1 :=
  ((pi2Equiv W).trans (MulEquiv.ofBijective (universalBoundary W (Fin 1))
    bijective_universalBoundary)).trans HomotopyGroup.pi1MulEquivFundamentalGroup

/-- **The comparison of the connecting homomorphisms, with its sign**: the connecting homomorphism
of `Z → E W ×_W Z → B W` is the inverse of the one of `W → E W → B W`, followed by the map which is
induced by `w ↦ w z`. -/
theorem connecting_eq (z : Z) (a : π_ 2 (MilnorJoin.Base W) (proj W (vertex W))) :
    connecting W z a =
      FundamentalGroup.mapOfEq (orbitMap W z) (orbitMap_one z) (groupConnecting W a)⁻¹ := by
  refine (congrArg HomotopyGroup.pi1MulEquivFundamentalGroup
    (borelBoundary_eq_map_inv z (pi2Equiv W a))).trans ((pi1MulEquiv_map _ _ _).trans ?_)
  exact congrArg _ (map_inv HomotopyGroup.pi1MulEquivFundamentalGroup _)

/-! ### Description by squares -/

/-- A square in the total space which is constant on three sides is a boundary lift. -/
theorem isBoundaryLift_of_square {E B : TopCat.{u}} {p : E ⟶ B} {b : B} {e : p.fiber b}
    (c : Ω^ (Fin 2) B b) (Λ : C(I × I, E)) (h₀ : ∀ t, Λ (0, t) = e.1)
    (hl : ∀ s, Λ (s, 0) = e.1) (hr : ∀ s, Λ (s, 1) = e.1) (hc : ∀ t, c t = p (Λ (t 0, t 1))) :
    TopCat.IsBoundaryLift p e (GenLoop.congr b (finSuccEquiv 1) c)
      (Λ.comp ⟨fun y : I × (Fin 1 → I) ↦ (y.1, y.2 0), by fun_prop⟩) where
  proj_apply y := by
    rw [GenLoop.congr_apply, hc]
    refine congrArg (fun q ↦ p (Λ q)) (Prod.ext ?_ ?_)
    · exact (piOptionEquivProdHomeomorph_symm_apply_none (fun _ : Option (Fin 1) ↦ I) y).symm
    · exact (piOptionEquivProdHomeomorph_symm_apply_some (fun _ : Option (Fin 1) ↦ I) y 0).symm
  apply_zero t := h₀ _
  apply_of_mem_boundary s t := by
    rintro ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change Λ (s, t 0) = e.1
    rcases hi with hi | hi <;> rw [hi]
    exacts [hl s, hr s]

/-- **Description of the connecting homomorphism**: if `Λ` is a square in `E W ×_W Z` which is
constant for `s = 0`, `t = 0` and `t = 1`, and `Λ(1, t) = [v, γ(t)]` for a loop `γ` in `Z`, then the
class of the image of `Λ` in `B W` goes to the class of `γ`. -/
theorem connecting_mk (z : Z) (γ : Path z z) (Λ : C(I × I, Borel W Z))
    (h₀ : ∀ t, Λ (0, t) = basepoint W z) (hl : ∀ s, Λ (s, 0) = basepoint W z)
    (hr : ∀ s, Λ (s, 1) = basepoint W z) (h₁ : ∀ t, Λ (1, t) = includeFibre W Z (γ t))
    (c : Ω^ (Fin 2) (MilnorJoin.Base W) (proj W (vertex W)))
    (hc : ∀ t, c t = bundle W Z (Λ (t 0, t 1))) :
    connecting W z ⟦c⟧ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hG := isBoundaryLift_of_square (p := bundleHom W Z) (e := fibreHomeomorph W Z z) c Λ
    h₀ hl hr hc
  let g : Ω^ (Fin 1) Z z := ⟨⟨fun t ↦ γ (t 0), by fun_prop⟩, by
    rintro t ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change γ (t 0) = z
    rcases hi with hi | hi <;> rw [hi]
    exacts [γ.source, γ.target]⟩
  have hb : borelBoundary W (Fin 1) z (pi2Equiv W ⟦c⟧) = ⟦g⟧ := by
    refine (congrArg _ (HomotopyGroup.congrMulEquiv_mk _ c)).trans
      ((borelBoundary_apply z _).trans ((congrArg _
        (TopCat.fibrationBoundary_mk serre_bundle hG)).trans (congrArg (Quotient.mk _) ?_)))
    refine GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply _ _ _ t).trans ?_
    refine ((fibreHomeomorph W Z).symm_apply_eq).2 (Subtype.ext ?_)
    exact (hG.endLoop_apply_coe t).trans (h₁ (t 0))
  exact (congrArg HomotopyGroup.pi1MulEquivFundamentalGroup hb).trans rfl

/-- **Description of the connecting isomorphism**: if `Λ` is a square in `E W` which is constant for
`s = 0`, `t = 0` and `t = 1`, and `Λ(1, t) = γ(t) v` for a loop `γ` in `W`, then the class of the
image of `Λ` in `B W` goes to the class of `γ`. -/
theorem groupConnecting_mk (γ : Path (1 : W) 1) (Λ : C(I × I, MilnorJoin W))
    (h₀ : ∀ t, Λ (0, t) = vertex W) (hl : ∀ s, Λ (s, 0) = vertex W)
    (hr : ∀ s, Λ (s, 1) = vertex W) (h₁ : ∀ t, Λ (1, t) = γ t • vertex W)
    (c : Ω^ (Fin 2) (MilnorJoin.Base W) (proj W (vertex W)))
    (hc : ∀ t, c t = proj W (Λ (t 0, t 1))) :
    groupConnecting W ⟦c⟧ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have hv : vertex W = (orbitHomeomorph W 1 : MilnorJoin W) := by
    rw [orbitHomeomorph_apply, one_smul]
  have hG := isBoundaryLift_of_square (p := projHom W) (e := orbitHomeomorph W 1) c Λ
    (fun t ↦ (h₀ t).trans hv) (fun s ↦ (hl s).trans hv) (fun s ↦ (hr s).trans hv) hc
  let g : Ω^ (Fin 1) W 1 := ⟨⟨fun t ↦ γ (t 0), by fun_prop⟩, by
    rintro t ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change γ (t 0) = 1
    rcases hi with hi | hi <;> rw [hi]
    exacts [γ.source, γ.target]⟩
  have hb : universalBoundary W (Fin 1) (pi2Equiv W ⟦c⟧) = ⟦g⟧ := by
    refine (congrArg _ (HomotopyGroup.congrMulEquiv_mk _ c)).trans
      ((universalBoundary_apply _).trans ((congrArg _
        (TopCat.fibrationBoundary_mk serre_proj hG)).trans (congrArg (Quotient.mk _) ?_)))
    refine GenLoop.ext _ _ fun t ↦ (GenLoop.map_apply _ _ _ t).trans ?_
    refine ((orbitHomeomorph W).symm_apply_eq).2 (Subtype.ext ?_)
    exact (hG.endLoop_apply_coe t).trans ((h₁ (t 0)).trans (orbitHomeomorph_apply _).symm)
  exact (congrArg HomotopyGroup.pi1MulEquivFundamentalGroup hb).trans rfl

end TopComb.OrbitLoops
