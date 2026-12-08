module

public import TopologicalFLM.InvolutionQuotient
public import TopologicalFLM.SphericalQuotient

public section
noncomputable section

namespace TopologicalFLM.Geometry

open Set Topology ConnectedCover

/-- An odd sphere in a compact double cover gives a degree-one vertex estimate
for every finite simplicial homotopy model of its base. -/
theorem vertices_of_sphere_in_double_cover {E B V : Type} [TopologicalSpace E] [CompactSpace E]
    [T2Space E] [TopologicalSpace B] [T2Space B] [Fintype V] (p : C(E, B)) (τ : C(E, E))
    (hi : Function.Involutive τ) (hf : ∀ x, τ x ≠ x) (hs : Function.Surjective p)
    (fibers : ∀ x y, p x = p y ↔ x = y ∨ x = τ y) {d : ℕ} (hd : CoindexGE τ d)
    (K : AbstractSimplicialComplex V) (e : ContinuousMap.HomotopyEquiv K.Realization B) :
    Bound d 2 (Fintype.card V) := by
  classical
  let := OrbitCover.signs τ hi
  have ho := OrbitCover.principal τ hi hf
  have hp : IsQuotientCoveringMap p ℤˣ :=
    { toIsQuotientMap := .of_surjective_continuous hs p.continuous
      continuous_const_smul := ho.continuous_const_smul
      apply_eq_iff_mem_orbit := fun {x y} =>
        (fibers x y).trans ((OrbitCover.same_fiber τ hi).symm.trans ho.apply_eq_iff_mem_orbit)
      disjoint := ho.disjoint }
  have hd' : CoindexGE (action hp (-1 : ℤˣ)) d := hd
  let g := e.toFun
  have : CompactSpace K.Realization := K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  have : CompactSpace (Pull hp g) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (g.continuous.comp continuous_fst)
      (p.continuous.comp continuous_snd)).isCompact
  have : T2Space (Pull hp g) := inferInstanceAs (T2Space {w : K.Realization × E // g w.1 = p w.2})
  obtain ⟨u, _⟩ := hd
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i, _⟩ := Stars.covered K (e.invFun (p (u x)))
  have : Nonempty V := ⟨i⟩
  have h := (Pull.coindex hp g (-1 : ℤˣ) (by decide) hd' e.invFun e.right_inv.symm).le_index.trans
    (principal (Pull.quotient hp g) (-1 : ℤˣ) (by decide) (by decide) (Stars.star K)
      (Stars.open_star K) (Stars.covered K) (Stars.single K) (Stars.overlap K))
  apply bound (by decide) Fintype.card_pos
  simpa only [show Fintype.card ℤˣ = 2 by decide, Nat.cast_ofNat] using WithTop.coe_le_coe.mp h

end TopologicalFLM.Geometry
