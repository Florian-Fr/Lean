module

public import TopComb.PLMfd.Polyhedron
public import TauCeti.Topology.PL.Inverse
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic
public import TopComb.PLTop.PLVocab

@[expose] public section

/-!
# PL homeomorphisms of polyhedra, PL balls and PL spheres

## Main definitions

* `TopComb.PLEquiv X Y`: a homeomorphism `X ≃ₜ Y` between subsets of finite-dimensional real normed
  spaces, given in both directions by ambient maps that are PL (`TauCeti.IsPLOn`) on the respective
  sets. This mirrors TauCeti's `PreAbstractSimplicialComplex.PLHomeomorphic` for complexes.
* `TopComb.IsPLBallE n B`: `B` is PL homeomorphic to the cube `[0,1]^n` (2612.02152's
  `TopComb.unitCube`).
* `TopComb.IsPLSphere n S`: `S` is PL homeomorphic to the boundary of `[0,1]^(n+1)`.

## Main results

* `TopComb.PLEquiv.refl`, `.symm`, `.trans`: PL homeomorphisms form a groupoid.
* `TopComb.PLEquiv.ofInjOn`: a PL map injective on a compact polyhedron is a PL homeomorphism onto
  its image. The inverse is PL by TauCeti's `isPiecewiseAffineOn_inverse_of_finite_simplex_cover`
  applied to a triangulation on whose simplices the map is affine.
* `TopComb.PLEquiv.isCompactPolyhedron_iff`: PL homeomorphisms preserve compact polyhedra.
* `TopComb.isPLBall_iff_isPLBallIn`: on `Fin m → ℝ`, `IsPLBallE n` is 2612.02152's `IsPLBallIn n`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapters 1–2.
-/

noncomputable section

open Set Geometry TauCeti

namespace TopComb

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A **PL homeomorphism** between `X ⊆ E` and `Y ⊆ F`: a homeomorphism whose forward and inverse
maps are restrictions of ambient maps that are PL on `X` and on `Y`. -/
structure PLEquiv (X : Set E) (Y : Set F) extends X ≃ₜ Y where
  /-- The forward map is the restriction of a map PL on `X`. -/
  exists_isPLOn_toFun : ∃ f : E → F, TauCeti.IsPLOn f X ∧ ∀ x : X, f x = (toFun x : F)
  /-- The inverse map is the restriction of a map PL on `Y`. -/
  exists_isPLOn_invFun : ∃ g : F → E, TauCeti.IsPLOn g Y ∧ ∀ y : Y, g y = (invFun y : E)

namespace PLEquiv

variable {X : Set E} {Y : Set F} {Z : Set G}

/-- A PL homeomorphism from mutually inverse ambient maps, PL on `X` and `Y`. -/
def ofInverse (f : E → F) (g : F → E) (hf : TauCeti.IsPLOn f X) (hg : TauCeti.IsPLOn g Y) (hfXY : MapsTo f X Y)
    (hgYX : MapsTo g Y X) (hgf : LeftInvOn g f X) (hfg : RightInvOn g f Y) : PLEquiv X Y where
  toFun := hfXY.restrict f X Y
  invFun := hgYX.restrict g Y X
  left_inv x := Subtype.ext (hgf x.2)
  right_inv y := Subtype.ext (hfg y.2)
  continuous_toFun := (TauCeti.IsPLOn.continuousOn hf).mapsToRestrict hfXY
  continuous_invFun := (TauCeti.IsPLOn.continuousOn hg).mapsToRestrict hgYX
  exists_isPLOn_toFun := ⟨f, hf, fun _ => rfl⟩
  exists_isPLOn_invFun := ⟨g, hg, fun _ => rfl⟩

/-- The identity. -/
def refl (X : Set E) : PLEquiv X X where
  toHomeomorph := Homeomorph.refl X
  exists_isPLOn_toFun := ⟨id, isPLOn_id X, fun _ => rfl⟩
  exists_isPLOn_invFun := ⟨id, isPLOn_id X, fun _ => rfl⟩

/-- The inverse. -/
def symm (e : PLEquiv X Y) : PLEquiv Y X where
  toHomeomorph := e.toHomeomorph.symm
  exists_isPLOn_toFun := e.exists_isPLOn_invFun
  exists_isPLOn_invFun := e.exists_isPLOn_toFun

/-- Ambient PL formulas for both directions, with the mapping properties. -/
theorem exists_maps (e : PLEquiv X Y) :
    ∃ f : E → F, ∃ g : F → E, TauCeti.IsPLOn f X ∧ TauCeti.IsPLOn g Y ∧ (∀ x : X, f x = (e.toHomeomorph x : F)) ∧
      ∀ y : Y, g y = (e.toHomeomorph.symm y : E) := by
  obtain ⟨f, hf, hfe⟩ := e.exists_isPLOn_toFun
  obtain ⟨g, hg, hge⟩ := e.exists_isPLOn_invFun
  exact ⟨f, g, hf, hg, hfe, hge⟩

/-- The composition. -/
def trans (e : PLEquiv X Y) (e' : PLEquiv Y Z) : PLEquiv X Z where
  toHomeomorph := e.toHomeomorph.trans e'.toHomeomorph
  exists_isPLOn_toFun := by
    obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
    obtain ⟨f', -, hf', -, hfe', -⟩ := e'.exists_maps
    refine ⟨f' ∘ f, hf'.comp hf fun x hx => ?_, fun x => ?_⟩
    · rw [mem_preimage, hfe ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · simp only [Function.comp_apply, hfe x, hfe']
      rfl
  exists_isPLOn_invFun := by
    obtain ⟨-, g, -, hg, -, hge⟩ := e.exists_maps
    obtain ⟨-, g', -, hg', -, hge'⟩ := e'.exists_maps
    refine ⟨g ∘ g', hg.comp hg' fun y hy => ?_, fun y => ?_⟩
    · rw [mem_preimage, hge' ⟨y, hy⟩]
      exact Subtype.coe_prop _
    · simp only [Function.comp_apply, hge' y, hge]
      rfl

/-- Transport along equalities of the two sets. -/
def cast (e : PLEquiv X Y) {X' : Set E} {Y' : Set F} (hX : X = X') (hY : Y = Y') :
    PLEquiv X' Y' :=
  hX ▸ hY ▸ e

end PLEquiv

/-! ### PL homeomorphisms from injective PL maps -/

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **An injective PL map on a compact polyhedron is a PL homeomorphism onto its image.** -/
def PLEquiv.ofInjOn {X : Set E} (hX : IsCompactPolyhedron X) {f : E → F} (hf : TauCeti.IsPLOn f X)
    (hinj : InjOn f X) : PLEquiv X (f '' X) := by
  classical
  refine PLEquiv.ofInverse f (Function.invFunOn f X) hf ?_ (mapsTo_image f X)
    (surjOn_image f X).mapsTo_invFunOn hinj.leftInvOn_invFunOn
    (surjOn_image f X).rightInvOn_invFunOn
  obtain ⟨K, hK, -, haff⟩ := hX.exists_triangulation (ι := Empty) (Y := Empty.elim)
    (fun i => i.elim) (fun i => i.elim) (M := Unit) (f := fun _ => f) (fun _ => hf)
  choose A hA using fun s : K.faces => haff s s.2 ()
  have : Finite K.faces := hK.1.to_subtype
  have hX' : X = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) := by
    rw [← hK.2, SimplicialComplex.space, iUnion_subtype]
  have hpa := isPiecewiseAffineOn_inverse_of_finite_simplex_cover
    (fun s : K.faces => ((s : Finset E) : Set E)) A (g := Function.invFunOn f X) hA
    (fun s => by
      have hsX : convexHull ℝ ((s : Finset E) : Set E) ⊆ X := hX' ▸ subset_iUnion
        (fun s : K.faces => convexHull ℝ ((s : Finset E) : Set E)) s
      have hinjA : InjOn (A s) (convexHull ℝ (range ((↑) : ↥((s : Finset E) : Set E) → E))) := by
        rw [Subtype.range_coe]
        exact (hinj.mono hsX).congr (hA s)
      have hind := ((K.indep s.2).map_of_injOn_convexHull (A s).toAffineMap hinjA).range
      have hrange : range ((A s).toAffineMap ∘ ((↑) : ↥((s : Finset E) : Set E) → E)) =
          (A s) '' ((s : Finset E) : Set E) := by
        rw [range_comp, Subtype.range_coe]
        rfl
      exact hind.mono hrange.ge)
    (fun x hx => hinj.leftInvOn_invFunOn (hX'.symm ▸ hx))
  rw [← hX'] at hpa
  exact hpa.isPLOn

/-- `PLEquiv.ofInjOn` onto a prescribed image. -/
def PLEquiv.ofInjOn' {X : Set E} (hX : IsCompactPolyhedron X) {f : E → F} (hf : TauCeti.IsPLOn f X)
    (hinj : InjOn f X) {Y : Set F} (hY : f '' X = Y) : PLEquiv X Y :=
  (PLEquiv.ofInjOn hX hf hinj).cast rfl hY

@[simp]
theorem PLEquiv.ofInjOn'_apply {X : Set E} (hX : IsCompactPolyhedron X) {f : E → F}
    (hf : TauCeti.IsPLOn f X) (hinj : InjOn f X) {Y : Set F} (hY : f '' X = Y) (x : X) :
    ((PLEquiv.ofInjOn' hX hf hinj hY).toHomeomorph x : F) = f x := by
  subst hY
  rfl

/-- PL homeomorphisms preserve compact polyhedra. -/
theorem PLEquiv.isCompactPolyhedron {X : Set E} {Y : Set F} (e : PLEquiv X Y)
    (hX : IsCompactPolyhedron X) : IsCompactPolyhedron Y := by
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  convert hX.image hf using 1
  ext y
  refine ⟨fun hy => ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩, ?_⟩
  · rw [hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]
    simp
  · rintro ⟨x, hx, rfl⟩
    rw [hfe ⟨x, hx⟩]
    exact Subtype.coe_prop _

theorem PLEquiv.isCompactPolyhedron_iff {X : Set E} {Y : Set F} (e : PLEquiv X Y) :
    IsCompactPolyhedron X ↔ IsCompactPolyhedron Y :=
  ⟨e.isCompactPolyhedron, e.symm.isCompactPolyhedron⟩

end FiniteDimensional

/-! ### PL balls and spheres -/

open TopComb in
/-- `B` is a **PL `n`-ball**: PL homeomorphic to the cube `[0,1]^n`. -/
def IsPLBallE (n : ℕ) (B : Set E) : Prop :=
  Nonempty (PLEquiv (unitCube n) B)

open TopComb in
/-- `S` is a **PL `n`-sphere**: PL homeomorphic to the boundary of the cube `[0,1]^(n+1)`. -/
def IsPLSphere (n : ℕ) (S : Set E) : Prop :=
  Nonempty (PLEquiv (frontier (unitCube (n + 1))) S)

theorem IsPLBallE.of_plEquiv {n : ℕ} {B : Set E} {B' : Set F} (hB : IsPLBallE n B)
    (e : PLEquiv B B') : IsPLBallE n B' :=
  hB.map fun e₀ => e₀.trans e

theorem IsPLSphere.of_plEquiv {n : ℕ} {S : Set E} {S' : Set F} (hS : IsPLSphere n S)
    (e : PLEquiv S S') : IsPLSphere n S' :=
  hS.map fun e₀ => e₀.trans e

theorem isCell_unitCube (n : ℕ) : IsConvexCell (TopComb.unitCube n) :=
  ⟨by rw [TopComb.unitCube, ← pi_univ_Icc]; exact isConvexPolyhedron_pi_Icc 0 1,
    TopComb.isCompact_unitCube n⟩

theorem isPLBall_unitCube (n : ℕ) : IsPLBallE n (TopComb.unitCube n) :=
  ⟨PLEquiv.refl _⟩

/-- On `ℝ^m`, `IsPLBallE n` is 2612.02152's `IsPLBallIn n`: the image of `[0,1]^n` under a map
piecewise affine and injective on the cube. -/
theorem isPLBall_iff_isPLBallIn {m n : ℕ} {B : Set (Fin m → ℝ)} :
    IsPLBallE n B ↔ TopComb.IsPLBallIn n B := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
    refine ⟨f, hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (TopComb.isCompact_unitCube n), fun x hx y hy hxy => ?_, ?_⟩
    · rw [hfe ⟨x, hx⟩, hfe ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext hxy))
    · ext z
      refine ⟨?_, fun hz => ⟨_, (e.toHomeomorph.symm ⟨z, hz⟩).2, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩
        rw [hfe ⟨x, hx⟩]
        exact Subtype.coe_prop _
      · rw [hfe ⟨_, (e.toHomeomorph.symm ⟨z, hz⟩).2⟩]
        simp
  · rintro ⟨φ, hφ, hinj, rfl⟩
    exact ⟨PLEquiv.ofInjOn (isCell_unitCube n).isCompactPolyhedron hφ.isPLOn hinj⟩

end TopComb
