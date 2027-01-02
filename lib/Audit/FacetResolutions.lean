module

import PaperLib.Geometry.Convex.Zonotope
import PaperLib.Geometry.Convex.RegularPolytope
import PaperLib.Analysis.PolyhedralBanach.Polytope
import TopComb.Polytopes.FaceLattice
import TopComb.Polytopes.Graph
import TopComb.Polytopes.BlindMani
import TopComb.Polytopes.CombinatorialPolarity
import TopComb.Polytopes.FacetComplex
import TopComb.Polytopes.UpFaces
import TopComb.Convex.MomentCurve
import TopComb.Polytope.Cyclic
import TopComb.PolytopeTverberg.Neighborly
import TopComb.PolyhedralProducts.DiskSphere
import TopComb.PolyhedralProducts.MomentAngle
import TopComb.QuasitoricManifolds.Characters
import TopComb.FaceRing.LinearForms
import TopComb.QuasitoricManifolds.Space
import TopComb.Polytopes.FaceTruncations
import TopComb.Polytopes.CyclicPolars
import TopComb.QuasitoricManifolds.Lifting.SubdivisionStep
import TopComb.QuasitoricManifolds.Resolution.LabelledFamilies
import TopComb.QuasitoricManifolds.Resolution.AdmissibleTruncations
import TopComb.QuasitoricManifolds.Resolution.PolytopeResolutions
import TopComb.QuasitoricManifolds.Resolution.TruncationSequences
import TopComb.QuasitoricManifolds.Resolution.LabelColorings
import TopComb.QuasitoricManifolds.Resolution.ChromaticNumbers
import TopComb.QuasitoricManifolds.Resolution.LatticeVectors
import TopComb.QuasitoricManifolds.Resolution.IntegralResolutions
import TopComb.QuasitoricManifolds.ChainWeights
import TopComb.QuasitoricManifolds.FacetCoordinates
import TopComb.Polytopes.VertexCoordinates
import TopComb.QuasitoricManifolds.LocallyStandard
import TopComb.QuasitoricManifolds.OrbitPolytopes
import TopComb.QuasitoricManifolds.FieldBuchstaberNumbers

/-! Guards the theorems about truncations of simple polytopes that make labellings of the facets
nonsingular, over fields and over the integers, with the chromatic numbers, and pins the definitions
in them, with the definitions of polytopes, faces, cyclic polytopes, small covers and quasitoric manifolds
that they use. -/

set_option pp.funBinderTypes true in
/--
info: def Convex.IsPolytope.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set
    E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (P : Set E) => ∃ (S : Finset E), (convexHull ℝ)
    ↑S = P
-/
#guard_msgs (whitespace := lax) in
#print Convex.IsPolytope

/--
info: 'Convex.IsPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsPolytope

set_option pp.funBinderTypes true in
/--
info: def Convex.IsFace.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Set E → Prop :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) => IsExposed
    ℝ P F
-/
#guard_msgs (whitespace := lax) in
#print Convex.IsFace

/--
info: 'Convex.IsFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsFace

/--
info: def Convex.affineDim.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set
    E → ℕ :=
fun {E} [AddCommGroup E] [Module ℝ E] P => Module.finrank ℝ ↥(vectorSpan ℝ P)
-/
#guard_msgs (whitespace := lax) in
#print Convex.affineDim

/--
info: 'Convex.affineDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.affineDim

/--
info: def Convex.IsFacet.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Set E → Prop :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] P Q =>
  Convex.IsFace P Q ∧ Q.Nonempty ∧ Q ≠ P ∧ Convex.affineDim Q + 1 = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
#print Convex.IsFacet

/--
info: 'Convex.IsFacet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Convex.IsFacet

/--
info: @[reducible] def TopComb.Polytopes.FaceLattice.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Type u_1 :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] P => { F // Convex.IsFace P F }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.FaceLattice

/--
info: 'TopComb.Polytopes.FaceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.FaceLattice

set_option pp.funBinderTypes true in
/--
info: def TopComb.Polytopes.neighbors.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → E → Set E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) (v : E) =>
  {w : E | w ∈ Set.extremePoints ℝ P ∧ w ≠ v ∧ Convex.IsFace P (segment ℝ v w)}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.neighbors

/--
info: 'TopComb.Polytopes.neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.neighbors

/--
info: def TopComb.Polytopes.IsSimple.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Prop :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] P =>
  ∀ v ∈ Set.extremePoints ℝ P, (TopComb.Polytopes.neighbors P v).ncard = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.IsSimple

/--
info: 'TopComb.Polytopes.IsSimple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple

set_option pp.funBinderTypes true in
/--
info: def TopComb.Polytopes.IsCombinatoriallyPolar.{u_1, u_2} : {E : Type u_1} →
  {E' : Type u_2} →
    [inst : AddCommGroup E] →
      [Module ℝ E] →
        [TopologicalSpace E] →
          [inst : AddCommGroup E'] → [Module ℝ E'] → [TopologicalSpace E'] → Set E → Set E' →
    Prop :=
fun {E : Type u_1} {E' : Type u_2} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (P : Set E) (Q : Set E') =>
  Nonempty (TopComb.Polytopes.FaceLattice P ≃o (TopComb.Polytopes.FaceLattice Q)ᵒᵈ)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.IsCombinatoriallyPolar

/--
info: 'TopComb.Polytopes.IsCombinatoriallyPolar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsCombinatoriallyPolar

set_option pp.funBinderTypes true in
/--
info: def TopComb.Polytopes.facetComplex.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      [inst_2 : TopologicalSpace E] → (Q : Set E) → PreAbstractSimplicialComplex { F : Set E //
    Convex.IsFacet Q F } :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (Q : Set E) =>
  { faces := {τ : Finset { F : Set E // Convex.IsFacet Q F } | τ.Nonempty ∧ ∃ (x : E), ∀ F ∈ τ, x
    ∈ ↑F},
    isRelLowerSet_faces := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.facetComplex

/--
info: 'TopComb.Polytopes.facetComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.facetComplex

/--
info: def TopComb.Polytopes.upperPart.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → Set E → (E →ₗ[ℝ] ℝ) → ℝ → Set E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] P f c => P ∩ {x | c ≤ f x}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.upperPart

/--
info: 'TopComb.Polytopes.upperPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.upperPart

/--
info: def TopComb.MomentCurve.point : (d : ℕ) → ℝ → Fin d → ℝ :=
fun d s i => s ^ (↑i + 1)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MomentCurve.point

/--
info: 'TopComb.MomentCurve.point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentCurve.point

/--
info: def TopComb.Polytope.momentPt : (D : ℕ) → ℝ → EuclideanSpace ℝ (Fin D) :=
fun D s => WithLp.toLp 2 (TopComb.MomentCurve.point D s)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytope.momentPt

/--
info: 'TopComb.Polytope.momentPt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.momentPt

/--
info: def TopComb.Polytope.cyclicPts : {N : ℕ} → (D : ℕ) → (Fin (N + 1) → ℝ) → Fin (N + 1) →
    EuclideanSpace ℝ (Fin D) :=
fun {N} D t v => TopComb.Polytope.momentPt D (t v)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytope.cyclicPts

/--
info: 'TopComb.Polytope.cyclicPts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.cyclicPts

/--
info: def TopComb.PolytopeTverberg.cyclicPolytope : {N : ℕ} → (D : ℕ) → (Fin (N + 1) → ℝ) → Set
    (EuclideanSpace ℝ (Fin D)) :=
fun {N} D t => (convexHull ℝ) (Set.range (TopComb.Polytope.cyclicPts D t))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PolytopeTverberg.cyclicPolytope

/--
info: 'TopComb.PolytopeTverberg.cyclicPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.cyclicPolytope

/--
info: def TopComb.PolyhedralProducts.diskSphereProduct.{u_1, u_2} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι → (E : ι → Type u_2) → [(i : ι) → NormedAddCommGroup (E i)] →
    Set ((i : ι) → E i) :=
fun {ι} K E [(i : ι) → NormedAddCommGroup (E i)] =>
  {z |
    (∀ (i : ι), z i ∈ Metric.closedBall 0 1) ∧
      z ∈ TopComb.PolyhedralProducts.polyhedralProduct K fun x => Metric.sphere 0 1}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PolyhedralProducts.diskSphereProduct

/--
info: 'TopComb.PolyhedralProducts.diskSphereProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralProducts.diskSphereProduct

/--
info: def TopComb.PolyhedralProducts.diskSphereSub.{u_1, u_2, u_3} : {ι : Type u_1} →
  PreAbstractSimplicialComplex ι →
    {G : ι → Type u_2} →
      {E : ι → Type u_3} →
        [inst : (i : ι) → Group (G i)] →
          [inst_1 : (i : ι) → NormedAddCommGroup (E i)] →
            [inst_2 : (i : ι) → MulAction (G i) (E i)] →
              (∀ (i : ι) (g : G i) (x : E i), ‖g • x‖ = ‖x‖) → SubMulAction ((i : ι) → G i) ((i :
    ι) → E i) :=
fun {ι} K {G} {E} [(i : ι) → Group (G i)] [(i : ι) → NormedAddCommGroup (E i)] [(i : ι) →
    MulAction (G i) (E i)] h =>
  { carrier := TopComb.PolyhedralProducts.diskSphereProduct K E, smul_mem' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PolyhedralProducts.diskSphereSub

/--
info: 'TopComb.PolyhedralProducts.diskSphereSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolyhedralProducts.diskSphereSub

/--
info: class TopComb.QuasitoricManifolds.PowerGroup.{u_1, u_2} (S : Type u_1) (G : Type u_2)
    [CommRing S] [CommGroup G]
  [TopologicalSpace G] : Type (max u_1 u_2)
number of parameters: 5
parents:
  TopComb.QuasitoricManifolds.PowerGroup.toModule : Module S (Additive G)
fields:
  SMul.smul : S → Additive G → Additive G
  SemigroupAction.mul_smul : ∀ (x y : S) (b : Additive G), (x * y) • b = x • y • b
  MulAction.one_smul : ∀ (b : Additive G), 1 • b = b
  DistribMulAction.smul_zero : ∀ (a : S), a • 0 = 0
  DistribMulAction.smul_add : ∀ (a : S) (x y : Additive G), a • (x + y) = a • x + a • y
  Module.add_smul : ∀ (r s : S) (x : Additive G), (r + s) • x = r • x + s • x
  Module.zero_smul : ∀ (x : Additive G), 0 • x = 0
  TopComb.QuasitoricManifolds.PowerGroup.continuous_smul_const : ∀ (s : S),
      Continuous fun g => Additive.toMul (s • Additive.ofMul g)
constructor:
  TopComb.QuasitoricManifolds.PowerGroup.mk.{u_1, u_2} {S : Type u_1} {G : Type u_2} [CommRing S]
    [CommGroup G]
    [TopologicalSpace G] [toModule : Module S (Additive G)]
    (continuous_smul_const : ∀ (s : S), Continuous fun g => Additive.toMul (s • Additive.ofMul
    g)) :
    TopComb.QuasitoricManifolds.PowerGroup S G
field notation resolution order:
  TopComb.QuasitoricManifolds.PowerGroup, Module, DistribMulAction, MulAction, SemigroupAction,
    SMul
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.PowerGroup

/--
info: 'TopComb.QuasitoricManifolds.PowerGroup' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.PowerGroup

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.instPowerGroupIntCircle :
    TopComb.QuasitoricManifolds.PowerGroup ℤ
  Circle :=
{ toModule := AddCommGroup.toIntModule (Additive Circle),
  continuous_smul_const := TopComb.QuasitoricManifolds.instPowerGroupIntCircle._proof_1 }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.instPowerGroupIntCircle

/--
info: 'TopComb.QuasitoricManifolds.instPowerGroupIntCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.instPowerGroupIntCircle

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.instPowerGroupZModOfNatNatUnitsInt :
    TopComb.QuasitoricManifolds.PowerGroup
  (ZMod 2) ℤˣ :=
{ toModule := instModuleZModOfNatNatAdditiveUnitsInt,
  continuous_smul_const :=
    TopComb.QuasitoricManifolds.instPowerGroupZModOfNatNatUnitsInt._proof_1 }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.instPowerGroupZModOfNatNatUnitsInt

/--
info: 'TopComb.QuasitoricManifolds.instPowerGroupZModOfNatNatUnitsInt' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.instPowerGroupZModOfNatNatUnitsInt

/--
info: def TopComb.QuasitoricManifolds.powHom.{u_1, u_2} : {S : Type u_1} →
  (G : Type u_2) →
    [inst : CommRing S] →
      [inst_1 : CommGroup G] →
        [inst_2 : TopologicalSpace G] → [TopComb.QuasitoricManifolds.PowerGroup S G] → S → G →ₜ*
    G :=
fun {S} G [CommRing S] [CommGroup G] [TopologicalSpace G] [TopComb.QuasitoricManifolds.PowerGroup
    S G] s =>
  { toFun := fun g => Additive.toMul (s • Additive.ofMul g), map_one' := ⋯, map_mul' := ⋯,
    continuous_toFun := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.powHom

/--
info: 'TopComb.QuasitoricManifolds.powHom' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.powHom

/--
info: def TopComb.QuasitoricManifolds.matrixHom.{u_1, u_2, u_3, u_5} : {S : Type u_1} →
  [inst : CommRing S] →
    {ι : Type u_2} →
      {κ : Type u_3} →
        [Fintype ι] →
          (G : Type u_5) →
            [inst_2 : CommGroup G] →
              [inst_3 : TopologicalSpace G] →
                [TopComb.QuasitoricManifolds.PowerGroup S G] →
                  [IsTopologicalGroup G] → Matrix κ ι S → (ι → G) →ₜ* κ → G :=
fun {S} [CommRing S] {ι} {κ} [Fintype ι] G [CommGroup G] [TopologicalSpace G]
    [TopComb.QuasitoricManifolds.PowerGroup S G] [IsTopologicalGroup G] Λ =>
  { toFun := fun t j => ∏ i, (TopComb.QuasitoricManifolds.powHom G (Λ j i)) (t i), map_one' := ⋯,
    map_mul' := ⋯,
    continuous_toFun := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.matrixHom

/--
info: 'TopComb.QuasitoricManifolds.matrixHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.matrixHom

set_option pp.funBinderTypes true in
/--
info: def TopComb.FaceRing.SpansFace.{u_1, u_2} : {ι : Type u_1} →
  {R : Type u_2} → [CommRing R] → {d : ℕ} → Matrix (Fin d) ι R → Finset ι → Prop :=
fun {ι : Type u_1} {R : Type u_2} [CommRing R] {d : ℕ} (Θ : Matrix (Fin d) ι R) (σ : Finset ι) =>
  ∃ (N : Matrix (↥σ) (Fin d) R), N * Θ.submatrix id Subtype.val = 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.FaceRing.SpansFace

/--
info: 'TopComb.FaceRing.SpansFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.SpansFace

/--
info: class TopComb.QuasitoricManifolds.SphereAction.{u_1, u_2} (G : Type u_1) (E : Type u_2)
    [Group G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MulAction G E] : Type u_2
number of parameters: 6
fields:
  TopComb.QuasitoricManifolds.SphereAction.norm_smul : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖
  TopComb.QuasitoricManifolds.SphereAction.smul_real : ∀ (g : G) (r : ℝ) (x : E), g • r • x = r •
    g • x
  TopComb.QuasitoricManifolds.SphereAction.eq_one_of_smul_eq : ∀ {g : G} {x : E}, x ≠ 0 → g • x =
    x → g = 1
  TopComb.QuasitoricManifolds.SphereAction.exists_smul_eq : ∀ {x y : E}, ‖x‖ = ‖y‖ → ∃ g, g • x =
    y
  TopComb.QuasitoricManifolds.SphereAction.base : E
  TopComb.QuasitoricManifolds.SphereAction.norm_base :
    ‖TopComb.QuasitoricManifolds.SphereAction.base G‖ = 1
constructor:
  TopComb.QuasitoricManifolds.SphereAction.mk.{u_1, u_2} {G : Type u_1} {E : Type u_2} [Group G]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MulAction G E] (norm_smul : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖)
    (smul_real : ∀ (g : G) (r : ℝ) (x : E), g • r • x = r • g • x)
    (eq_one_of_smul_eq : ∀ {g : G} {x : E}, x ≠ 0 → g • x = x → g = 1)
    (exists_smul_eq : ∀ {x y : E}, ‖x‖ = ‖y‖ → ∃ g, g • x = y) (base : E) (norm_base : ‖base‖ =
    1) :
    TopComb.QuasitoricManifolds.SphereAction G E
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.SphereAction

/--
info: 'TopComb.QuasitoricManifolds.SphereAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.SphereAction

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal :
    TopComb.QuasitoricManifolds.SphereAction
  ℤˣ ℝ :=
{ norm_smul := TopComb.PolyhedralProducts.norm_units_smul,
  smul_real := TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal._proof_3,
    eq_one_of_smul_eq := ⋯,
  exists_smul_eq := ⋯, base := 1, norm_base :=
    TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal._proof_4 }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal

/--
info: 'TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.instSphereActionUnitsIntReal

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.instSphereActionCircleComplex :
    TopComb.QuasitoricManifolds.SphereAction
  Circle ℂ :=
{ norm_smul := TopComb.QuasitoricManifolds.instSphereActionCircleComplex._proof_3,
  smul_real := TopComb.QuasitoricManifolds.instSphereActionCircleComplex._proof_4,
    eq_one_of_smul_eq := ⋯,
  exists_smul_eq := ⋯, base := 1, norm_base :=
    TopComb.QuasitoricManifolds.instSphereActionCircleComplex._proof_5 }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.instSphereActionCircleComplex

/--
info: 'TopComb.QuasitoricManifolds.instSphereActionCircleComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.instSphereActionCircleComplex

/--
info: def TopComb.QuasitoricManifolds.IsCharacteristic.{u_1, u_2} : {S : Type u_1} →
  {ι : Type u_2} → [CommRing S] → {d : ℕ} → PreAbstractSimplicialComplex ι → Matrix (Fin d) ι S →
    Prop :=
fun {S} {ι} [CommRing S] {d} K Λ => ∀ σ ∈ K, TopComb.FaceRing.SpansFace Λ σ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsCharacteristic

/--
info: 'TopComb.QuasitoricManifolds.IsCharacteristic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsCharacteristic

/--
info: def TopComb.QuasitoricManifolds.momentSub.{u_2, u_3, u_4} : (G : Type u_2) →
  (E : Type u_3) →
    {ι : Type u_4} →
      [inst : CommGroup G] →
        [inst_1 : NormedAddCommGroup E] →
          [inst_2 : NormedSpace ℝ E] →
            [inst_3 : MulAction G E] →
              [TopComb.QuasitoricManifolds.SphereAction G E] →
                PreAbstractSimplicialComplex ι → SubMulAction (ι → G) (ι → E) :=
fun G E {ι} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
    [TopComb.QuasitoricManifolds.SphereAction G E] K =>
  TopComb.PolyhedralProducts.diskSphereSub K ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.momentSub

/--
info: 'TopComb.QuasitoricManifolds.momentSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.momentSub

/--
info: def TopComb.QuasitoricManifolds.characterKernel.{u_1, u_2, u_3, u_5} : {S : Type u_1} →
  [inst : CommRing S] →
    {ι : Type u_2} →
      {κ : Type u_3} →
        [Fintype ι] →
          (G : Type u_5) →
            [inst_2 : CommGroup G] →
              [inst_3 : TopologicalSpace G] →
                [TopComb.QuasitoricManifolds.PowerGroup S G] →
                  [IsTopologicalGroup G] → Matrix κ ι S → Subgroup (ι → G) :=
fun {S} [CommRing S] {ι} {κ} [Fintype ι] G [CommGroup G] [TopologicalSpace G]
    [TopComb.QuasitoricManifolds.PowerGroup S G] [IsTopologicalGroup G] Λ =>
  (TopComb.QuasitoricManifolds.matrixHom G Λ).ker
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.characterKernel

/--
info: 'TopComb.QuasitoricManifolds.characterKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.characterKernel

/--
info: @[reducible] def TopComb.QuasitoricManifolds.toricSpace.{u_1, u_2, u_3, u_4} : {S : Type
    u_1} →
  (G : Type u_2) →
    (E : Type u_3) →
      {ι : Type u_4} →
        [inst : CommRing S] →
          [inst_1 : CommGroup G] →
            [inst_2 : TopologicalSpace G] →
              [inst_3 : NormedAddCommGroup E] →
                [inst_4 : NormedSpace ℝ E] →
                  [inst_5 : MulAction G E] →
                    [TopComb.QuasitoricManifolds.SphereAction G E] →
                      [TopComb.QuasitoricManifolds.PowerGroup S G] →
                        [IsTopologicalGroup G] →
                          [Fintype ι] →
                            {d : ℕ} → PreAbstractSimplicialComplex ι → Matrix (Fin d) ι S → Type
    (max u_3 u_4) :=
fun {S} G E {ι} [CommRing S] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MulAction G E]
    [TopComb.QuasitoricManifolds.SphereAction G E] [TopComb.QuasitoricManifolds.PowerGroup S G]
    [IsTopologicalGroup G]
    [Fintype ι] {d} K Λ =>
  MulAction.orbitRel.Quotient ↥(TopComb.QuasitoricManifolds.characterKernel G Λ)
    ↥(TopComb.QuasitoricManifolds.momentSub G E K)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.toricSpace

/--
info: 'TopComb.QuasitoricManifolds.toricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.toricSpace

/--
info: @[reducible] def TopComb.QuasitoricManifolds.toToric.{u_1, u_2, u_3, u_4} : {S : Type u_1} →
  {G : Type u_2} →
    {E : Type u_3} →
      {ι : Type u_4} →
        [inst : CommRing S] →
          [inst_1 : CommGroup G] →
            [inst_2 : TopologicalSpace G] →
              [inst_3 : NormedAddCommGroup E] →
                [inst_4 : NormedSpace ℝ E] →
                  [inst_5 : MulAction G E] →
                    [inst_6 : TopComb.QuasitoricManifolds.SphereAction G E] →
                      {K : PreAbstractSimplicialComplex ι} →
                        [inst_7 : TopComb.QuasitoricManifolds.PowerGroup S G] →
                          [inst_8 : IsTopologicalGroup G] →
                            [inst_9 : Fintype ι] →
                              {d : ℕ} →
                                (Λ : Matrix (Fin d) ι S) →
                                  ↥(TopComb.QuasitoricManifolds.momentSub G E K) →
                                    TopComb.QuasitoricManifolds.toricSpace G E K Λ :=
fun {S} {G} {E} {ι} [CommRing S] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [MulAction G E] [TopComb.QuasitoricManifolds.SphereAction G E] {K}
    [TopComb.QuasitoricManifolds.PowerGroup S G]
    [IsTopologicalGroup G] [Fintype ι] {d} Λ z =>
  ⟦z⟧
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.toToric

/--
info: 'TopComb.QuasitoricManifolds.toToric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.toToric

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.toricAction.{u_1, u_2, u_3, u_4} : {S
    : Type u_1} →
  {G : Type u_2} →
    {E : Type u_3} →
      {ι : Type u_4} →
        [inst : CommRing S] →
          [inst_1 : CommGroup G] →
            [inst_2 : TopologicalSpace G] →
              [inst_3 : NormedAddCommGroup E] →
                [inst_4 : NormedSpace ℝ E] →
                  [inst_5 : MulAction G E] →
                    [inst_6 : TopComb.QuasitoricManifolds.SphereAction G E] →
                      {K : PreAbstractSimplicialComplex ι} →
                        [inst_7 : TopComb.QuasitoricManifolds.PowerGroup S G] →
                          [inst_8 : IsTopologicalGroup G] →
                            [inst_9 : Fintype ι] →
                              {d : ℕ} →
                                {Λ : Matrix (Fin d) ι S} →
                                  MulAction (ι → G) (TopComb.QuasitoricManifolds.toricSpace G E K
    Λ) :=
fun {S} {G} {E} {ι} [CommRing S] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [MulAction G E] [TopComb.QuasitoricManifolds.SphereAction G E] {K}
    [TopComb.QuasitoricManifolds.PowerGroup S G]
    [IsTopologicalGroup G] [Fintype ι] {d} {Λ} =>
  { smul := fun g => Quotient.map (fun x => g • x) ⋯, mul_smul := ⋯, one_smul := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.toricAction

/--
info: 'TopComb.QuasitoricManifolds.toricAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.toricAction

/--
info: @[instance_reducible] def TopComb.QuasitoricManifolds.residualAction.{u_1, u_2, u_3, u_4} :
    {S : Type u_1} →
  {G : Type u_2} →
    {E : Type u_3} →
      {ι : Type u_4} →
        [inst : CommRing S] →
          [inst_1 : CommGroup G] →
            [inst_2 : TopologicalSpace G] →
              [inst_3 : NormedAddCommGroup E] →
                [inst_4 : NormedSpace ℝ E] →
                  [inst_5 : MulAction G E] →
                    [inst_6 : TopComb.QuasitoricManifolds.SphereAction G E] →
                      {K : PreAbstractSimplicialComplex ι} →
                        [inst_7 : TopComb.QuasitoricManifolds.PowerGroup S G] →
                          [inst_8 : IsTopologicalGroup G] →
                            [inst_9 : Fintype ι] →
                              {d : ℕ} →
                                {Λ : Matrix (Fin d) ι S} →
                                  Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G
    Λ) →
                                    MulAction (Fin d → G) (TopComb.QuasitoricManifolds.toricSpace
    G E K Λ) :=
fun {S} {G} {E} {ι} [CommRing S] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [MulAction G E] [TopComb.QuasitoricManifolds.SphereAction G E] {K}
    [TopComb.QuasitoricManifolds.PowerGroup S G]
    [IsTopologicalGroup G] [Fintype ι] {d} {Λ} h =>
  { smul := fun w x => Function.surjInv h w • x, mul_smul := ⋯, one_smul := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.residualAction

/--
info: 'TopComb.QuasitoricManifolds.residualAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.residualAction

/--
info: @[reducible] def TopComb.QuasitoricManifolds.quasitoricSpace.{u_1} : {ι : Type u_1} →
  [Fintype ι] → {d : ℕ} → PreAbstractSimplicialComplex ι → Matrix (Fin d) ι ℤ → Type u_1 :=
fun {ι} [Fintype ι] {d} K Λ => TopComb.QuasitoricManifolds.toricSpace Circle ℂ K Λ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.quasitoricSpace

/--
info: 'TopComb.QuasitoricManifolds.quasitoricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.quasitoricSpace

/--
info: @[reducible] def TopComb.QuasitoricManifolds.smallCover.{u_1} : {ι : Type u_1} →
  [Fintype ι] → {d : ℕ} → PreAbstractSimplicialComplex ι → Matrix (Fin d) ι (ZMod 2) → Type u_1 :=
fun {ι} [Fintype ι] {d} K Λ => TopComb.QuasitoricManifolds.toricSpace ℤˣ ℝ K Λ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.smallCover

/--
info: 'TopComb.QuasitoricManifolds.smallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.smallCover

/--
info: structure TopComb.Polytopes.IsFaceCut.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P L : Set E)
  (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Prop
number of parameters: 7
fields:
  TopComb.Polytopes.IsFaceCut.isFace : Convex.IsFace P L
  TopComb.Polytopes.IsFaceCut.nonempty : L.Nonempty
  TopComb.Polytopes.IsFaceCut.ne : L ≠ P
  TopComb.Polytopes.IsFaceCut.lt : ∀ v ∈ Set.extremePoints ℝ P, v ∈ L → f v < c
  TopComb.Polytopes.IsFaceCut.gt : ∀ v ∈ Set.extremePoints ℝ P, v ∉ L → c < f v
constructor:
  TopComb.Polytopes.IsFaceCut.mk.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {P
    L : Set E}
    {f : E →ₗ[ℝ] ℝ} {c : ℝ} (isFace : Convex.IsFace P L) (nonempty : L.Nonempty) (ne : L ≠ P)
    (lt : ∀ v ∈ Set.extremePoints ℝ P, v ∈ L → f v < c) (gt : ∀ v ∈ Set.extremePoints ℝ P, v ∉ L
    → c < f v) :
    TopComb.Polytopes.IsFaceCut P L f c
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.IsFaceCut

/--
info: 'TopComb.Polytopes.IsFaceCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFaceCut

/--
info: TopComb.Polytopes.exists_isFaceCut.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace
    ℝ E] {P L : Set E}
  (hP : Convex.IsPolytope P) (hL : Convex.IsFace P L) (hne : L.Nonempty) (hLP : L ≠ P) :
  ∃ f c, TopComb.Polytopes.IsFaceCut P L f c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.exists_isFaceCut

/--
info: 'TopComb.Polytopes.exists_isFaceCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isFaceCut

/--
info: TopComb.Polytopes.IsFaceCut.affineDim_upperPart.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  {P L : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (h : TopComb.Polytopes.IsFaceCut P L f c) (hP :
    Convex.IsPolytope P) :
  Convex.affineDim (TopComb.Polytopes.upperPart P f c) = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsFaceCut.affineDim_upperPart

/--
info: 'TopComb.Polytopes.IsFaceCut.affineDim_upperPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFaceCut.affineDim_upperPart

/--
info: TopComb.Polytopes.IsFaceCut.isFacet_upperPart_iff.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [NormedSpace ℝ E]
  {P L G : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} [FiniteDimensional ℝ E] (h :
    TopComb.Polytopes.IsFaceCut P L f c)
  (hP : Convex.IsPolytope P) :
  Convex.IsFacet (TopComb.Polytopes.upperPart P f c) G ↔
    G = {x | x ∈ P ∧ f x = c} ∨ ∃ F, Convex.IsFacet P F ∧ F ≠ L ∧ G = F ∩ {x | c ≤ f x}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsFaceCut.isFacet_upperPart_iff

/--
info: 'TopComb.Polytopes.IsFaceCut.isFacet_upperPart_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFaceCut.isFacet_upperPart_iff

/--
info: TopComb.Polytopes.IsSimple.affineDim_sInter_add_ncard.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set E} [FiniteDimensional ℝ E] (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple
    P) {T : Set (Set E)}
  (hT : ∀ F ∈ T, Convex.IsFacet P F) (hne : (P ∩ ⋂₀ T).Nonempty) :
  Convex.affineDim (P ∩ ⋂₀ T) + T.ncard = Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsSimple.affineDim_sInter_add_ncard

/--
info: 'TopComb.Polytopes.IsSimple.affineDim_sInter_add_ncard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple.affineDim_sInter_add_ncard

/--
info: TopComb.Polytopes.IsSimple.isFacet_sInter_inter.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  {P : Set E} [FiniteDimensional ℝ E] (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple
    P) {T : Set (Set E)}
  (hT : ∀ F ∈ T, Convex.IsFacet P F) {F : Set E} (hF : Convex.IsFacet P F) (hFT : F ∉ T)
  (hne : (P ∩ ⋂₀ T ∩ F).Nonempty) : Convex.IsFacet (P ∩ ⋂₀ T) (P ∩ ⋂₀ T ∩ F)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsSimple.isFacet_sInter_inter

/--
info: 'TopComb.Polytopes.IsSimple.isFacet_sInter_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple.isFacet_sInter_inter

/--
info: TopComb.Polytopes.isSimple_of_isCombinatoriallyPolar_cyclicPolytope.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht :
    StrictMono t)
  (hP : Convex.IsPolytope P)
  (h : TopComb.Polytopes.IsCombinatoriallyPolar (TopComb.PolytopeTverberg.cyclicPolytope d t) P) :
  TopComb.Polytopes.IsSimple P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.isSimple_of_isCombinatoriallyPolar_cyclicPolytope

/--
info: 'TopComb.Polytopes.isSimple_of_isCombinatoriallyPolar_cyclicPolytope' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isSimple_of_isCombinatoriallyPolar_cyclicPolytope

/--
info: TopComb.Polytopes.facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope.{u_1} {E :
    Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} {N d : ℕ} {t : Fin (N + 1) → ℝ} (ht :
    StrictMono t) (hd : 4 ≤ d)
  (hN : d ≤ N) (hP : Convex.IsPolytope P)
  (h : TopComb.Polytopes.IsCombinatoriallyPolar (TopComb.PolytopeTverberg.cyclicPolytope d t) P) :
  TopComb.Polytopes.facetGraph P = ⊤
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope

/--
info: 'TopComb.Polytopes.facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.facetGraph_eq_top_of_isCombinatoriallyPolar_cyclicPolytope

/--
info: TopComb.Polytopes.exists_isCombinatoriallyPolar_cyclicPolytope {N d : ℕ} {t : Fin (N + 1) →
    ℝ} (ht : StrictMono t)
  (hN : d ≤ N) :
  ∃ P, Convex.IsPolytope P ∧ TopComb.Polytopes.IsCombinatoriallyPolar
    (TopComb.PolytopeTverberg.cyclicPolytope d t) P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.exists_isCombinatoriallyPolar_cyclicPolytope

/--
info: 'TopComb.Polytopes.exists_isCombinatoriallyPolar_cyclicPolytope' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isCombinatoriallyPolar_cyclicPolytope

/--
info: def TopComb.QuasitoricManifolds.facetDet.{u_1} : {ι : Type u_1} → {d : ℕ} → (ι → Fin d → ℤ)
    → Finset ι → ℕ :=
fun {ι} {d} V σ => if h : σ.card = d then (Matrix.of fun k => V ↑((Finset.equivFinOfCardEq
    h).symm k)).det.natAbs else 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.facetDet

/--
info: 'TopComb.QuasitoricManifolds.facetDet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.facetDet

/--
info: def TopComb.QuasitoricManifolds.IsCircuit.{u_1, u_2, u_3} : (k : Type u_1) →
  {U : Type u_2} →
    {ι : Type u_3} → [inst : Field k] → [inst_1 : AddCommGroup U] → [Module k U] → (ι → U) →
    Finset ι → Prop :=
fun k {U} {ι} [Field k] [AddCommGroup U] [Module k U] l C => ¬LinearIndepOn k l ↑C ∧ ∀ D ⊂ C,
    LinearIndepOn k l ↑D
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsCircuit

/--
info: 'TopComb.QuasitoricManifolds.IsCircuit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsCircuit

/--
info: def TopComb.QuasitoricManifolds.IsNonsingularLabelling.{u_1, u_2, u_3} : (R : Type u_1) →
  {E : Type u_2} →
    {U : Type u_3} →
      [inst : CommRing R] →
        [inst_1 : AddCommGroup U] →
          [Module R U] → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → (Set E → U)
    → Prop :=
fun R {E} {U} [CommRing R] [AddCommGroup U] [Module R U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    P ν =>
  ∀ v ∈ Set.extremePoints ℝ P,
    LinearIndepOn R ν {F | Convex.IsFacet P F ∧ v ∈ F} ∧ Submodule.span R (ν '' {F |
    Convex.IsFacet P F ∧ v ∈ F}) = ⊤
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsNonsingularLabelling

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling

/--
info: structure TopComb.QuasitoricManifolds.IsCircuitFace.{u_1, u_2, u_3} (k : Type u_1) {E :
    Type u_2} {U : Type u_3}
  [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) (ν
    : Set E → U)
  (C : Finset (Set E)) : Prop
number of parameters: 11
fields:
  TopComb.QuasitoricManifolds.IsCircuitFace.isFacet : ∀ F ∈ C, Convex.IsFacet P F
  TopComb.QuasitoricManifolds.IsCircuitFace.nonempty : (P ∩ ⋂₀ ↑C).Nonempty
  TopComb.QuasitoricManifolds.IsCircuitFace.isCircuit : TopComb.QuasitoricManifolds.IsCircuit k ν
    C
constructor:
  TopComb.QuasitoricManifolds.IsCircuitFace.mk.{u_1, u_2, u_3} {k : Type u_1} {E : Type u_2} {U :
    Type u_3} [Field k]
    [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ν : Set E
    → U}
    {C : Finset (Set E)} (isFacet : ∀ F ∈ C, Convex.IsFacet P F) (nonempty : (P ∩ ⋂₀ ↑C).Nonempty)
    (isCircuit : TopComb.QuasitoricManifolds.IsCircuit k ν C) :
    TopComb.QuasitoricManifolds.IsCircuitFace k P ν C
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsCircuitFace

/--
info: 'TopComb.QuasitoricManifolds.IsCircuitFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsCircuitFace

/--
info: def TopComb.QuasitoricManifolds.IsAdmissibleLabel.{u_1, u_2, u_3} : (k : Type u_1) →
  {E : Type u_2} →
    {U : Type u_3} →
      [inst : Field k] →
        [inst_1 : AddCommGroup U] →
          [Module k U] → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E → (Set E → U)
    → Set E → U → Prop :=
fun k {E} {U} [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] P
    ν L μ =>
  ∀ v ∈ Set.extremePoints ℝ P, v ∈ L → μ ∉ Submodule.span k (ν '' {F | Convex.IsFacet P F ∧ v ∈
    F})
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsAdmissibleLabel

/--
info: 'TopComb.QuasitoricManifolds.IsAdmissibleLabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsAdmissibleLabel

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.IsAdmissibleTruncation.{u_1, u_2, u_3} : (k : Type u_1) →
  {E : Type u_2} →
    {U : Type u_3} →
      [inst : Field k] →
        [inst_1 : AddCommGroup U] →
          [Module k U] →
            [inst : NormedAddCommGroup E] →
              [NormedSpace ℝ E] → Set E → (Set E → U) → Set E → U → Set E → (Set E → U) → Prop :=
fun (k : Type u_1) {E : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Set E) (ν : Set E → U) (L : Set E) (μ : U) (P' : Set E) (ν' : Set E →
    U) =>
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ),
    TopComb.Polytopes.IsFaceCut P L f c ∧
      P' = TopComb.Polytopes.upperPart P f c ∧
        (∀ (F : Set E), Convex.IsFacet P F → F ≠ L → ν' (F ∩ P') = ν F) ∧
          ν' {x : E | x ∈ P ∧ f x = c} = μ ∧ TopComb.QuasitoricManifolds.IsAdmissibleLabel k P ν
    L μ
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsAdmissibleTruncation

/--
info: 'TopComb.QuasitoricManifolds.IsAdmissibleTruncation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsAdmissibleTruncation

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.AdmissibleStep.{u_1, u_2, u_3} : (k : Type u_1) →
  {E : Type u_2} →
    {U : Type u_3} →
      [inst : Field k] →
        [inst_1 : AddCommGroup U] →
          [Module k U] →
            [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Set E × (Set E → U) → Set E ×
    (Set E → U) → Prop :=
fun (k : Type u_1) {E : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p q : Set E × (Set E → U)) =>
  ∃ (L : Set E) (μ : U), TopComb.QuasitoricManifolds.IsAdmissibleTruncation k p.1 p.2 L μ q.1 q.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.AdmissibleStep

/--
info: 'TopComb.QuasitoricManifolds.AdmissibleStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.AdmissibleStep

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.TruncationStep.{u_2} : {E : Type u_2} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → ℕ → Set E → Set E → Prop :=
fun {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (P P' : Set E) =>
  ∃ (L : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ),
    TopComb.Polytopes.IsFaceCut P L f c ∧
      Convex.affineDim L + m ≤ Convex.affineDim P ∧ P' = TopComb.Polytopes.upperPart P f c
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.TruncationStep

/--
info: 'TopComb.QuasitoricManifolds.TruncationStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.TruncationStep

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.ResolutionStep.{u_1, u_2, u_3} : (k : Type u_1) →
  {E : Type u_2} →
    {U : Type u_3} →
      [inst : Field k] →
        [inst_1 : AddCommGroup U] →
          [Module k U] →
            [inst : NormedAddCommGroup E] →
              [NormedSpace ℝ E] → Set (Finset (Set E)) → Set U → Set E × (Set E → U) → Set E ×
    (Set E → U) → Prop :=
fun (k : Type u_1) {E : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝒞 : Set (Finset (Set E))) (X : Set U) (p q : Set E × (Set E → U)) =>
  ∃ (L : Set E),
    ∃ μ ∈ X, (∃ C ∈ 𝒞, L ⊆ ⋂₀ ↑C) ∧ TopComb.QuasitoricManifolds.IsAdmissibleTruncation k p.1 p.2
    L μ q.1 q.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.ResolutionStep

/--
info: 'TopComb.QuasitoricManifolds.ResolutionStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.ResolutionStep

/--
info: structure TopComb.QuasitoricManifolds.IsResolution.{u, u_1, u_2} (k : Type u_1) {E : Type
    u_2} {U : Type u} [Field k]
  [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Set U) (p q : Set E
    × (Set E → U)) : Prop
number of parameters: 11
fields:
  TopComb.QuasitoricManifolds.IsResolution.steps : Relation.ReflTransGen
      (TopComb.QuasitoricManifolds.ResolutionStep k {C |
    TopComb.QuasitoricManifolds.IsCircuitFace k p.1 p.2 C} X) p q
  TopComb.QuasitoricManifolds.IsResolution.isNonsingularLabelling :
    TopComb.QuasitoricManifolds.IsNonsingularLabelling k
      q.1 q.2
constructor:
  TopComb.QuasitoricManifolds.IsResolution.mk.{u, u_1, u_2} {k : Type u_1} {E : Type u_2} {U :
    Type u} [Field k]
    [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set U} {p q : Set
    E × (Set E → U)}
    (steps :
      Relation.ReflTransGen
        (TopComb.QuasitoricManifolds.ResolutionStep k {C |
    TopComb.QuasitoricManifolds.IsCircuitFace k p.1 p.2 C} X) p
        q)
    (isNonsingularLabelling : TopComb.QuasitoricManifolds.IsNonsingularLabelling k q.1 q.2) :
    TopComb.QuasitoricManifolds.IsResolution k X p q
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsResolution

/--
info: 'TopComb.QuasitoricManifolds.IsResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsResolution

/--
info: TopComb.QuasitoricManifolds.exists_isResolution.{u, u_1, u_2} {k : Type u_1} {E : Type u_2}
    {U : Type u} [Field k]
  [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {X : Set U}
  [FiniteDimensional k U] (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P)
  (hd : Convex.affineDim P = Module.finrank k U) (ν : Set E → U) (hX : Submodule.span k X = ⊤) :
  ∃ q, TopComb.QuasitoricManifolds.IsResolution k X (P, ν) q
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_isResolution

/--
info: 'TopComb.QuasitoricManifolds.exists_isResolution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isResolution

/--
info: TopComb.QuasitoricManifolds.IsResolution.nonempty_inter_iff.{u, u_1, u_2} {k : Type u_1} {E
    : Type u_2} {U : Type u}
  [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E}
  {ν : Set E → U} {X : Set U} {q : Set E × (Set E → U)} [FiniteDimensional k U]
  (h : TopComb.QuasitoricManifolds.IsResolution k X (P, ν) q) (hP : Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = Module.finrank k U) {S : Set
    (Set E)}
  (hS : ∀ F ∈ S, Convex.IsFacet P F) (hne : (P ∩ ⋂₀ S).Nonempty) : (q.1 ∩ ⋂₀ S).Nonempty ↔
    LinearIndepOn k ν S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsResolution.nonempty_inter_iff

/--
info: 'TopComb.QuasitoricManifolds.IsResolution.nonempty_inter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsResolution.nonempty_inter_iff

/--
info: TopComb.QuasitoricManifolds.IsResolution.label_eq.{u, u_1, u_2} {k : Type u_1} {E : Type
    u_2} {U : Type u} [Field k]
  [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E}
  {ν : Set E → U} {X : Set U} {q : Set E × (Set E → U)} [FiniteDimensional k U]
  (h : TopComb.QuasitoricManifolds.IsResolution k X (P, ν) q) (hP : Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = Module.finrank k U) {F : Set E}
  (hF : Convex.IsFacet P F) (h0 : ν F ≠ 0) : Convex.IsFacet q.1 (F ∩ q.1) ∧ q.2 (F ∩ q.1) = ν F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsResolution.label_eq

/--
info: 'TopComb.QuasitoricManifolds.IsResolution.label_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsResolution.label_eq

/--
info: TopComb.QuasitoricManifolds.IsResolution.label_mem.{u, u_1, u_2} {k : Type u_1} {E : Type
    u_2} {U : Type u} [Field k]
  [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E}
  {ν : Set E → U} {X : Set U} {q : Set E × (Set E → U)} (h :
    TopComb.QuasitoricManifolds.IsResolution k X (P, ν) q)
  (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) (hν : ∀ (F : Set E),
    Convex.IsFacet P F → ν F ∈ X)
  {F : Set E} (hF : Convex.IsFacet q.1 F) : q.2 F ∈ X
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsResolution.label_mem

/--
info: 'TopComb.QuasitoricManifolds.IsResolution.label_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsResolution.label_mem

/--
info: TopComb.QuasitoricManifolds.exists_isCircuitFace_of_admissibleSteps.{u, u_1, u_2} {k : Type
    u_1} {E : Type u_2}
  {U : Type u} [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
  {P : Set E} {ν : Set E → U} {q : Set E × (Set E → U)} [DecidableEq (Set E)] (hP :
    Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P)
  (hq : Relation.ReflTransGen (TopComb.QuasitoricManifolds.AdmissibleStep k) (P, ν) q) {D' :
    Finset (Set E)}
  (hD' : TopComb.QuasitoricManifolds.IsCircuitFace k q.1 q.2 D') :
  ∃ D, TopComb.QuasitoricManifolds.IsCircuitFace k P ν D ∧ D' = Finset.image (fun x => x ∩ q.1) D
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_isCircuitFace_of_admissibleSteps

/--
info: 'TopComb.QuasitoricManifolds.exists_isCircuitFace_of_admissibleSteps' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isCircuitFace_of_admissibleSteps

/--
info: def TopComb.Polytopes.facetIntersectionGraph.{u_2} : {E : Type u_2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] → [inst_2 : TopologicalSpace E] → (P : Set E) → SimpleGraph { F //
    Convex.IsFacet P F } :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] P =>
  { Adj := fun F G => F ≠ G ∧ (↑F ∩ ↑G).Nonempty, symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Polytopes.facetIntersectionGraph

/--
info: 'TopComb.Polytopes.facetIntersectionGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.facetIntersectionGraph

/--
info: TopComb.Polytopes.IsFaceCut.isSimple.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P L : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (h : TopComb.Polytopes.IsFaceCut
    P L f c)
  (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) :
  TopComb.Polytopes.IsSimple (TopComb.Polytopes.upperPart P f c)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsFaceCut.isSimple

/--
info: 'TopComb.Polytopes.IsFaceCut.isSimple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFaceCut.isSimple

/--
info: TopComb.Polytopes.IsFaceCut.inter_eq_empty_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P L F G : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (h :
    TopComb.Polytopes.IsFaceCut P L f c)
  (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) (hL : Convex.affineDim L + 2 ≤
    Convex.affineDim P)
  (hF : Convex.IsFacet P F) (hG : Convex.IsFacet P G) (hFG : F ≠ G) (hne : (F ∩ G).Nonempty) :
  F ∩ G ∩ TopComb.Polytopes.upperPart P f c = ∅ ↔ L = F ∩ G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsFaceCut.inter_eq_empty_iff

/--
info: 'TopComb.Polytopes.IsFaceCut.inter_eq_empty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsFaceCut.inter_eq_empty_iff

/--
info: structure TopComb.QuasitoricManifolds.PreservesFacetIntersections.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] (P Q : Set E) : Prop
number of parameters: 5
fields:
  TopComb.QuasitoricManifolds.PreservesFacetIntersections.isFacet : ∀ (F : Set E),
      Convex.IsFacet P F → Convex.IsFacet Q (F ∩ Q)
  TopComb.QuasitoricManifolds.PreservesFacetIntersections.injOn : Set.InjOn (fun x => x ∩ Q) {F |
    Convex.IsFacet P F}
  TopComb.QuasitoricManifolds.PreservesFacetIntersections.nonempty_inter_iff : ∀ (F G : Set E),
      Convex.IsFacet P F → Convex.IsFacet P G → ((F ∩ Q ∩ (G ∩ Q)).Nonempty ↔ (F ∩ G).Nonempty)
constructor:
  TopComb.QuasitoricManifolds.PreservesFacetIntersections.mk.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P Q : Set E} (isFacet : ∀ (F : Set E), Convex.IsFacet P F → Convex.IsFacet
    Q (F ∩ Q))
    (injOn : Set.InjOn (fun x => x ∩ Q) {F | Convex.IsFacet P F})
    (nonempty_inter_iff :
      ∀ (F G : Set E), Convex.IsFacet P F → Convex.IsFacet P G → ((F ∩ Q ∩ (G ∩ Q)).Nonempty ↔ (F
    ∩ G).Nonempty)) :
    TopComb.QuasitoricManifolds.PreservesFacetIntersections P Q
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.PreservesFacetIntersections

/--
info: 'TopComb.QuasitoricManifolds.PreservesFacetIntersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.PreservesFacetIntersections

/--
info: TopComb.QuasitoricManifolds.truncationSteps_isSimple.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Set E} {m : ℕ}
  (h : Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep m) P Q) (hP :
    Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) :
  Convex.IsPolytope Q ∧ TopComb.Polytopes.IsSimple Q ∧ Convex.affineDim Q = Convex.affineDim P ∧
    Q ⊆ P
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.truncationSteps_isSimple

/--
info: 'TopComb.QuasitoricManifolds.truncationSteps_isSimple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.truncationSteps_isSimple

/--
info: TopComb.QuasitoricManifolds.truncationSteps_preservesFacetIntersections.{u_1} {E : Type
    u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P Q : Set E} {m : ℕ} (hm : 3 ≤ m)
  (h : Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep m) P Q) (hP :
    Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) : TopComb.QuasitoricManifolds.PreservesFacetIntersections P
    Q
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.truncationSteps_preservesFacetIntersections

/--
info: 'TopComb.QuasitoricManifolds.truncationSteps_preservesFacetIntersections' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.truncationSteps_preservesFacetIntersections

/--
info: TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_ncard.{u, u_1, u_2}
    {k : Type u_1} {E : Type u_2}
  {U : Type u} [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E}
  {ν : Set E → U} {X : Set U} (h : TopComb.QuasitoricManifolds.IsNonsingularLabelling k P ν) (hP
    : Convex.IsPolytope P)
  (hX : X.Finite) (hν : ∀ (F : Set E), Convex.IsFacet P F → ν F ∈ X) :
  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber ≤ ↑X.ncard
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_ncard

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_ncard' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_ncard

/--
info: TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_projectivization.{u,
    u_1, u_2} {k : Type u_1}
  {E : Type u_2} {U : Type u} [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  {P : Set E} {ν : Set E → U} [Finite (Projectivization k U)]
  (h : TopComb.QuasitoricManifolds.IsNonsingularLabelling k P ν) (hP : Convex.IsPolytope P) :
  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber ≤ ↑(Nat.card (Projectivization k
    U))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_projectivization

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_projectivization'
  depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_projectivization

/--
info: TopComb.QuasitoricManifolds.affineDim_le_chromaticNumber.{u_2} {E : Type u_2}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set E} [FiniteDimensional ℝ E] (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple
    P) :
  ↑(Convex.affineDim P) ≤ (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.affineDim_le_chromaticNumber

/--
info: 'TopComb.QuasitoricManifolds.affineDim_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.affineDim_le_chromaticNumber

/--
info: TopComb.QuasitoricManifolds.exists_truncationSteps_of_labelling.{u, u_1, u_2} {k : Type
    u_1} {E : Type u_2} {U : Type u}
  [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set U}
    [FiniteDimensional ℝ E]
  [FiniteDimensional k U] {Q : Set E} (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple
    Q)
  (hd : Convex.affineDim Q = Module.finrank k U) (hX : Submodule.span k X = ⊤) {ν : Set E → U}
  (hνX : ∀ (F : Set E), Convex.IsFacet Q F → ν F ∈ X) (h0 : ∀ (F : Set E), Convex.IsFacet Q F → ν
    F ≠ 0)
  (h2 : ∀ (F G : Set E), Convex.IsFacet Q F → Convex.IsFacet Q G → F ≠ G → (F ∩ G).Nonempty →
    LinearIndepOn k ν {F, G})
  {m : ℕ} (hm : ∀ (C : Finset (Set E)), TopComb.QuasitoricManifolds.IsCircuitFace k Q ν C → 3 ≤
    C.card → m ≤ C.card) :
  ∃ P ν',
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep m) Q P ∧
      TopComb.QuasitoricManifolds.IsNonsingularLabelling k P ν' ∧
        (∀ (F : Set E), Convex.IsFacet P F → ν' F ∈ X) ∧ ∀ (F : Set E), Convex.IsFacet Q F → ν'
    (F ∩ P) = ν F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_truncationSteps_of_labelling

/--
info: 'TopComb.QuasitoricManifolds.exists_truncationSteps_of_labelling' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_truncationSteps_of_labelling

/--
info: TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling.{u_2, u_3} {E :
    Type u_2} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P : Set E} [FiniteDimensional ℝ E] {R : Type u_3} [CommRing R] {d : ℕ} (hP :
    Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = d) (h₁ : 1 ≤ d)
  {Λ : Matrix (Fin d) { F // Convex.IsFacet P F } R} {ν : Set E → Fin d → R}
  (hΛ : ∀ (F : { F // Convex.IsFacet P F }), Λ.col F = ν ↑F) :
  TopComb.QuasitoricManifolds.IsCharacteristic (TopComb.Polytopes.facetComplex P) Λ ↔
    TopComb.QuasitoricManifolds.IsNonsingularLabelling R P ν
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling

/--
info: 'TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling

/--
info: TopComb.QuasitoricManifolds.exists_isSimple_chromaticNumber_eq {n c : ℕ} (hn : 4 ≤ n) (hc :
    n ≤ c) :
  ∃ Q,
    Convex.IsPolytope Q ∧
      TopComb.Polytopes.IsSimple Q ∧
        Convex.affineDim Q = n ∧ (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber = ↑c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_isSimple_chromaticNumber_eq

/--
info: 'TopComb.QuasitoricManifolds.exists_isSimple_chromaticNumber_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_isSimple_chromaticNumber_eq

/--
info: TopComb.QuasitoricManifolds.exists_truncationSteps_chromaticNumber_eq.{u, u_1, u_2} {E :
    Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {k : Type u_2} {U : Type u} [Field k] [AddCommGroup U]
    [Module k U]
  [FiniteDimensional k U] [FiniteDimensional ℝ E] {Y : Finset U} (hY : Submodule.span k ↑Y = ⊤)
  (hY2 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → LinearIndependent k ![x, y]) (hY0 : 0 ∉ Y) {m : ℕ} (hm3 : 3 ≤
    m)
  (hm :
    ∀ (ν : Set E → U) (C : Finset (Set E)),
      (∀ F ∈ C, ν F ∈ Y) → TopComb.QuasitoricManifolds.IsCircuit k ν C → 3 ≤ C.card → m ≤ C.card)
  {Q : Set E} (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple Q)
  (hd : Convex.affineDim Q = Module.finrank k U) {c : ℕ}
  (hc : (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber = ↑c) (hcY : c ≤ Y.card) :
  ∃ P ν,
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep m) Q P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = Convex.affineDim Q ∧
            TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P ∧
              TopComb.QuasitoricManifolds.IsNonsingularLabelling k P ν ∧
                (∀ (F : Set E), Convex.IsFacet P F → ν F ∈ Y) ∧
                  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑c
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_truncationSteps_chromaticNumber_eq

/--
info: 'TopComb.QuasitoricManifolds.exists_truncationSteps_chromaticNumber_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_truncationSteps_chromaticNumber_eq

/--
info: def TopComb.QuasitoricManifolds.IsPrimitiveVector : {d : ℕ} → (Fin d → ℤ) → Prop :=
fun {d} v => ∀ (k : ℤ) (u : Fin d → ℤ), v = k • u → IsUnit k
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsPrimitiveVector

/--
info: 'TopComb.QuasitoricManifolds.IsPrimitiveVector' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsPrimitiveVector

/--
info: TopComb.QuasitoricManifolds.exists_primitive_sum.{u_1} {ι : Type u_1} {d : ℕ} [DecidableEq
    ι] {V : ι → Fin d → ℤ}
  {G : Finset ι} (hG : G.card = d) (h1 : 1 < TopComb.QuasitoricManifolds.facetDet V G) :
  ∃ T ⊆ G,
    ∃ q p w,
      0 < q ∧ TopComb.QuasitoricManifolds.IsPrimitiveVector w ∧ q • w = ∑ j ∈ T, p j • V j ∧ ∀ j
    ∈ T, 0 < p j ∧ p j < q
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_primitive_sum

/--
info: 'TopComb.QuasitoricManifolds.exists_primitive_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_primitive_sum

/--
info: TopComb.QuasitoricManifolds.exists_basis_of_zero_one {d : ℕ} {a b : Fin d → ℤ} (ha : ∀ (i :
    Fin d), a i = 0 ∨ a i = 1)
  (hb : ∀ (i : Fin d), b i = 0 ∨ b i = 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) : ∃ B i j, i
    ≠ j ∧ B i = a ∧ B j = b
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_basis_of_zero_one

/--
info: 'TopComb.QuasitoricManifolds.exists_basis_of_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_basis_of_zero_one

/--
info: TopComb.QuasitoricManifolds.IsNonsingularLabelling.map.{u_1, u_2, u_3} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {P : Set E} {R : Type u_2} {S : Type u_3}
    [CommRing R] [CommRing S]
  (f : R →+* S) {ν : Set E → Fin d → R} (h : TopComb.QuasitoricManifolds.IsNonsingularLabelling R
    P ν)
  (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = d) :
  TopComb.QuasitoricManifolds.IsNonsingularLabelling S P fun F i => f (ν F i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsNonsingularLabelling.map

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling.map

/--
info: TopComb.QuasitoricManifolds.exists_truncationSteps_int_of_det_ne_zero.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {P : Set E} (hP : Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = d) {ν : Set E → Fin d → ℤ}
  (hprim : ∀ (F : Set E), Convex.IsFacet P F → TopComb.QuasitoricManifolds.IsPrimitiveVector (ν
    F))
  (hν : TopComb.QuasitoricManifolds.IsNonsingularLabelling ℚ P fun F i => ↑(ν F i)) {𝒪 : Set (Set
    E)}
  (h𝒪 : ∀ F ∈ 𝒪, Convex.IsFacet P F)
  (hsat : ∀ F ∈ 𝒪, ∀ G ∈ 𝒪, F ≠ G → (F ∩ G).Nonempty → ∃ B i j, i ≠ j ∧ B i = ν F ∧ B j = ν G) :
  ∃ P' ν',
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 2) P P' ∧
      TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P' ν' ∧
        (∀ F ∈ 𝒪, ν' (F ∩ P') = ν F) ∧ ∀ F ∈ 𝒪, ∀ G ∈ 𝒪, (F ∩ G).Nonempty → (F ∩ G ∩ P').Nonempty
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_truncationSteps_int_of_det_ne_zero

/--
info: 'TopComb.QuasitoricManifolds.exists_truncationSteps_int_of_det_ne_zero' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_truncationSteps_int_of_det_ne_zero

/--
info: TopComb.QuasitoricManifolds.exists_truncationSteps_isNonsingularLabelling_int.{u_1} {E :
    Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} {Q : Set E} (hQ :
    Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = d) {V : Set E → Fin d → ℤ}
  (hV : ∀ (F : Set E), Convex.IsFacet Q F → TopComb.QuasitoricManifolds.IsPrimitiveVector (V F))
  (hV2 :
    ∀ (F G : Set E),
      Convex.IsFacet Q F → Convex.IsFacet Q G → F ≠ G → (F ∩ G).Nonempty → ∃ B i j, i ≠ j ∧ B i =
    V F ∧ B j = V G) :
  ∃ P Λ,
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 2) Q P ∧
      TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P ∧
        TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ ∧ ∀ (F : Set E), Convex.IsFacet
    Q F → Λ (F ∩ P) = V F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_truncationSteps_isNonsingularLabelling_int

/--
info: 'TopComb.QuasitoricManifolds.exists_truncationSteps_isNonsingularLabelling_int' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_truncationSteps_isNonsingularLabelling_int

/--
info: def TopComb.QuasitoricManifolds.chainWeights.{u_1} : (X : Type u_1) → [Fintype X] →
    [PartialOrder X] → Set (X → ℝ) :=
fun X [Fintype X] [PartialOrder X] =>
  {w | (∀ (x : X), 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ ∀ (x y : X), w x ≠ 0 → w y ≠ 0 → x ≤ y ∨ y ≤ x}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.chainWeights

/--
info: 'TopComb.QuasitoricManifolds.chainWeights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.chainWeights

/--
info: TopComb.QuasitoricManifolds.levelMap_mem.{u_1, u_2} {X : Type u_1} {ι : Type u_2} [Fintype
    X] [PartialOrder X]
  {w : X → ℝ} {s : X → Finset ι} {K : PreAbstractSimplicialComplex ι} (hs : ∀ (x y : X), x ≤ y ↔
    s y ⊆ s x)
  (hK : Set.range s = TopComb.augFaces K) (hw : w ∈ TopComb.QuasitoricManifolds.chainWeights X) :
  TopComb.QuasitoricManifolds.levelMap s w ∈ TopComb.QuasitoricManifolds.orbitCube K
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.levelMap_mem

/--
info: 'TopComb.QuasitoricManifolds.levelMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.levelMap_mem

/--
info: def TopComb.QuasitoricManifolds.orbitCube.{u_4} : {ι : Type u_4} →
    PreAbstractSimplicialComplex ι → Set (ι → ℝ) :=
fun {ι} K => {r | (∀ (i : ι), r i ∈ Set.Icc 0 1) ∧ ∃ σ ∈ TopComb.augFaces K, ∀ i ∉ σ, r i = 1}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.orbitCube

/--
info: 'TopComb.QuasitoricManifolds.orbitCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.orbitCube

set_option pp.funBinderTypes true in
/--
info: TopComb.QuasitoricManifolds.bijOn_chainWeights_sum.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Γ : TopComb.GeometricPolyhedralComplex E} [Fintype ↑Γ.cells] {c : Set
    E → E}
  (hc : ∀ G ∈ Γ.cells, c G ∈ intrinsicInterior ℝ G) :
  Set.BijOn (fun (w : ↑Γ.cells → ℝ) => ∑ G : ↑Γ.cells, w G • c ↑G)
    (TopComb.QuasitoricManifolds.chainWeights ↑Γ.cells)
    (⋃₀ Γ.cells)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.bijOn_chainWeights_sum

/--
info: 'TopComb.QuasitoricManifolds.bijOn_chainWeights_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.bijOn_chainWeights_sum

set_option pp.funBinderTypes true in
/--
info: TopComb.QuasitoricManifolds.exists_homeomorph_orbitCube.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Set E} [FiniteDimensional ℝ E] (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple
    Q) (hne : Q.Nonempty)
  [Fintype { F : Set E // Convex.IsFacet Q F }] :
  ∃ (φ : ↑Q ≃ₜ ↑(TopComb.QuasitoricManifolds.orbitCube (TopComb.Polytopes.facetComplex Q))),
    ∀ (x : ↑Q) (F : { F : Set E // Convex.IsFacet Q F }), ↑(φ x) F = 0 ↔ ↑x ∈ ↑F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_homeomorph_orbitCube

/--
info: 'TopComb.QuasitoricManifolds.exists_homeomorph_orbitCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_homeomorph_orbitCube

/--
info: TopComb.Polytopes.IsSimple.card_facets_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Set E} {v : E} (hQ : Convex.IsPolytope Q) (hs :
    TopComb.Polytopes.IsSimple Q)
  (hv : v ∈ Set.extremePoints ℝ Q) {σ : Finset { F // Convex.IsFacet Q F }}
  (hσ : ∀ (F : { F // Convex.IsFacet Q F }), F ∈ σ ↔ v ∈ ↑F) : σ.card = Convex.affineDim Q
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsSimple.card_facets_eq

/--
info: 'TopComb.Polytopes.IsSimple.card_facets_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple.card_facets_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.Polytopes.IsSimple.exists_vertex_coordinates.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Set E} {v : E} (hQ : Convex.IsPolytope Q) (hs :
    TopComb.Polytopes.IsSimple Q)
  (hv : v ∈ Set.extremePoints ℝ Q) {σ : Finset { F : Set E // Convex.IsFacet Q F }}
  (hσ : ∀ (F : { F : Set E // Convex.IsFacet Q F }), F ∈ σ ↔ v ∈ ↑F) :
  ∃ (m : { F : Set E // Convex.IsFacet Q F } → E → ℝ) (B : (↥σ → ℝ) → E),
    (∀ (F : { F : Set E // Convex.IsFacet Q F }), Continuous (m F)) ∧
      Continuous B ∧
        (∀ (F : { F : Set E // Convex.IsFacet Q F }), ∀ p ∈ Q, 0 ≤ m F p ∧ (m F p = 0 ↔ p ∈ ↑F)) ∧
          (∀ p ∈ Q, (B fun (F : ↥σ) => m (↑F) p) = p) ∧
            ∀ (x : ↥σ → ℝ), (∀ (F : ↥σ), 0 ≤ x F) → (∀ F ∉ σ, 0 < m F (B x)) → B x ∈ Q ∧ ∀ (F :
    ↥σ), m (↑F) (B x) = x F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.IsSimple.exists_vertex_coordinates

/--
info: 'TopComb.Polytopes.IsSimple.exists_vertex_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple.exists_vertex_coordinates

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.IsLocallyStandard.{u_1, u_2, u_3, u_4} : (R : Type u_1) →
  (G : Type u_2) →
    (V : Type u_3) →
      [inst : CommRing R] →
        [inst_1 : CommGroup G] →
          [inst_2 : TopologicalSpace G] →
            [IsTopologicalGroup G] →
              [TopComb.QuasitoricManifolds.PowerGroup R G] →
                [TopologicalSpace V] →
                  [SMul G V] → {n : ℕ} → (M : Type u_4) → [TopologicalSpace M] → [MulAction (Fin
    n → G) M] → Prop :=
fun (R : Type u_1) (G : Type u_2) (V : Type u_3) [CommRing R] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [TopComb.QuasitoricManifolds.PowerGroup R G] [TopologicalSpace V] [SMul G V] {n : ℕ} (M :
    Type u_4)
    [TopologicalSpace M] [MulAction (Fin n → G) M] =>
  ∀ (x : M),
    ∃ (c : OpenPartialHomeomorph M (Fin n → V)) (A : Matrix (Fin n) (Fin n) R),
      IsUnit A ∧
        x ∈ c.source ∧
          ∀ (w : Fin n → G),
            ∀ y ∈ c.source,
              w • y ∈ c.source ∧ ∀ (i : Fin n), ↑c (w • y) i =
    (TopComb.QuasitoricManifolds.matrixHom G A) w i • ↑c y i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsLocallyStandard

/--
info: 'TopComb.QuasitoricManifolds.IsLocallyStandard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsLocallyStandard

set_option pp.funBinderTypes true in
/--
info: TopComb.QuasitoricManifolds.exists_vertex_chart.{u_1, u_2, u_3, u_4} {E : Type u_1} {R :
    Type u_2} {G : Type u_3}
  {V : Type u_4} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E}
    [CommRing R] [CommGroup G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction G V]
  [TopComb.QuasitoricManifolds.SphereAction G V] [TopComb.QuasitoricManifolds.PowerGroup R G]
    [IsTopologicalGroup G]
  [CompactSpace G] [ContinuousSMul G V] [Fintype { F : Set E // Convex.IsFacet Q F }] {n : ℕ}
  {Λ : Matrix (Fin n) { F : Set E // Convex.IsFacet Q F } R} [DecidableEq { F : Set E //
    Convex.IsFacet Q F }]
  (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple Q) {v : E} (hv : v ∈
    Set.extremePoints ℝ Q)
  {σ : Finset { F : Set E // Convex.IsFacet Q F }} (hσ : ∀ (F : { F : Set E // Convex.IsFacet Q F
    }), F ∈ σ ↔ v ∈ ↑F)
  (h : TopComb.FaceRing.SpansFace Λ σ) (hcard : σ.card = n) :
  ∃ (O : Set (↥σ → V)) (γ : ↑O → TopComb.QuasitoricManifolds.toricSpace G V
    (TopComb.Polytopes.facetComplex Q) Λ),
    IsOpen O ∧
      Topology.IsOpenEmbedding γ ∧
        (∀ (z : ↥(TopComb.QuasitoricManifolds.momentSub G V (TopComb.Polytopes.facetComplex Q))),
            (∀ F ∉ σ, ↑z F ≠ 0) → TopComb.QuasitoricManifolds.toToric Λ z ∈ Set.range γ) ∧
          ∀ (u : { F : Set E // Convex.IsFacet Q F } → G),
            (∀ F ∉ σ, u F = 1) → ∀ (y : ↑O), ∃ (y' : ↑O), (∀ (F : ↥σ), ↑y' F = u ↑F • ↑y F) ∧ u •
    γ y = γ y'
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_vertex_chart

/--
info: 'TopComb.QuasitoricManifolds.exists_vertex_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_vertex_chart

set_option pp.funBinderTypes true in
/--
info: TopComb.QuasitoricManifolds.isLocallyStandard_residualAction.{u_1, u_2, u_3, u_4} {E : Type
    u_1} {R : Type u_2}
  {G : Type u_3} {V : Type u_4} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E}
  [CommRing R] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MulAction G V]
  [TopComb.QuasitoricManifolds.SphereAction G V] [TopComb.QuasitoricManifolds.PowerGroup R G]
    [IsTopologicalGroup G]
  [CompactSpace G] [ContinuousSMul G V] [Fintype { F : Set E // Convex.IsFacet Q F }] {n : ℕ}
  {Λ : Matrix (Fin n) { F : Set E // Convex.IsFacet Q F } R} (hQ : Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hne : Q.Nonempty) (hd : Convex.affineDim Q = n)
  (hΛ : TopComb.QuasitoricManifolds.IsCharacteristic (TopComb.Polytopes.facetComplex Q) Λ)
  (h : Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)) :
  TopComb.QuasitoricManifolds.IsLocallyStandard R G V
    (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.isLocallyStandard_residualAction

/--
info: 'TopComb.QuasitoricManifolds.isLocallyStandard_residualAction' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.isLocallyStandard_residualAction

set_option pp.funBinderTypes true in
/--
info: TopComb.Polytopes.nonempty_homeomorph_closedBall.{u_1} {E : Type u_1} [NormedAddCommGroup
    E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Set E} (hQ : Convex.IsPolytope Q) (hne : Q.Nonempty) :
  Nonempty (↑Q ≃ₜ ↑(Metric.closedBall 0 1))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Polytopes.nonempty_homeomorph_closedBall

/--
info: 'TopComb.Polytopes.nonempty_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.nonempty_homeomorph_closedBall

/--
info: def TopComb.QuasitoricManifolds.characterSubgroup.{u_2, u_5, u_6} : {R : Type u_2} →
  {ι : Type u_5} →
    [inst : CommRing R] →
      {d : ℕ} →
        (G : Type u_6) →
          [inst_1 : CommGroup G] →
            [inst_2 : TopologicalSpace G] →
              [TopComb.QuasitoricManifolds.PowerGroup R G] → Matrix (Fin d) ι R → ι → Subgroup
    (Fin d → G) :=
fun {R} {ι} [CommRing R] {d} G [CommGroup G] [TopologicalSpace G]
    [TopComb.QuasitoricManifolds.PowerGroup R G] Λ i =>
  (MonoidHom.pi fun k => (TopComb.QuasitoricManifolds.powHom G (Λ k i)).toMonoidHom).range
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.characterSubgroup

/--
info: 'TopComb.QuasitoricManifolds.characterSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.characterSubgroup

/--
info: TopComb.QuasitoricManifolds.stabilizer_toToric.{u_2, u_3, u_4, u_5} {R : Type u_2} {G :
    Type u_3} {V : Type u_4}
  {ι : Type u_5} [CommRing R] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace ℝ V]
  [MulAction G V] [TopComb.QuasitoricManifolds.SphereAction G V]
    [TopComb.QuasitoricManifolds.PowerGroup R G] {d : ℕ}
  [IsTopologicalGroup G] [Fintype ι] {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι R}
  (h : Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ))
  (z : ↥(TopComb.QuasitoricManifolds.momentSub G V K)) :
  MulAction.stabilizer (Fin d → G) (TopComb.QuasitoricManifolds.toToric Λ z) =
    ⨆ i, ⨆ (_ : ↑z i = 0), TopComb.QuasitoricManifolds.characterSubgroup G Λ i
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.stabilizer_toToric

/--
info: 'TopComb.QuasitoricManifolds.stabilizer_toToric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.stabilizer_toToric

set_option pp.funBinderTypes true in
/--
info: structure TopComb.QuasitoricManifolds.IsManifoldOver.{u_1, u_2, u_3, u_4} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] {R : Type u_2} (G : Type u_3) (V : Type u_4) [CommRing R] [CommGroup G]
    [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction G V]
  [TopComb.QuasitoricManifolds.SphereAction G V] [TopComb.QuasitoricManifolds.PowerGroup R G] {n
    : ℕ} (Q : Set E)
  [Fintype { F : Set E // Convex.IsFacet Q F }] (Λ : Matrix (Fin n) { F : Set E // Convex.IsFacet
    Q F } R) (m : ℕ) :
  Prop
number of parameters: 20
fields:
  TopComb.QuasitoricManifolds.IsManifoldOver.isCharacteristic :
    TopComb.QuasitoricManifolds.IsCharacteristic
      (TopComb.Polytopes.facetComplex Q) Λ
  TopComb.QuasitoricManifolds.IsManifoldOver.compactSpace : CompactSpace
      (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)
  TopComb.QuasitoricManifolds.IsManifoldOver.t2Space : T2Space
      (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)
  TopComb.QuasitoricManifolds.IsManifoldOver.nonempty_chartedSpace : Nonempty
      (ChartedSpace (EuclideanSpace ℝ (Fin m))
        (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ))
  TopComb.QuasitoricManifolds.IsManifoldOver.isLocallyStandard : ∃ (h :
      Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)),
      TopComb.QuasitoricManifolds.IsLocallyStandard R G V
        (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)
  TopComb.QuasitoricManifolds.IsManifoldOver.exists_homeomorph : ∃ (h :
      Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)),
      ContinuousSMul (Fin n → G) (TopComb.QuasitoricManifolds.toricSpace G V
    (TopComb.Polytopes.facetComplex Q) Λ) ∧
        ∃ (φ :
          MulAction.orbitRel.Quotient (Fin n → G)
              (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ) ≃ₜ
            ↑Q),
          (∀ (z : ↥(TopComb.QuasitoricManifolds.momentSub G V (TopComb.Polytopes.facetComplex Q)))
              (F : { F : Set E // Convex.IsFacet Q F }),
              ↑(φ ⟦TopComb.QuasitoricManifolds.toToric Λ z⟧) ∈ ↑F ↔ ↑z F = 0) ∧
            ∀ (x : TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q)
    Λ),
              MulAction.stabilizer (Fin n → G) x =
                ⨆ (F : { F : Set E // Convex.IsFacet Q F }),
                  ⨆ (_ : ↑(φ ⟦x⟧) ∈ ↑F), TopComb.QuasitoricManifolds.characterSubgroup G Λ F
constructor:
  TopComb.QuasitoricManifolds.IsManifoldOver.mk.{u_1, u_2, u_3, u_4} {E : Type u_1}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : Type u_2} {G : Type u_3} {V : Type u_4} [CommRing R] [CommGroup G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction G V]
    [TopComb.QuasitoricManifolds.SphereAction G V] [TopComb.QuasitoricManifolds.PowerGroup R G]
    {n : ℕ} {Q : Set E}
    [Fintype { F : Set E // Convex.IsFacet Q F }] {Λ : Matrix (Fin n) { F : Set E //
    Convex.IsFacet Q F } R} {m : ℕ}
    (isCharacteristic : TopComb.QuasitoricManifolds.IsCharacteristic
    (TopComb.Polytopes.facetComplex Q) Λ)
    (compactSpace : CompactSpace (TopComb.QuasitoricManifolds.toricSpace G V
    (TopComb.Polytopes.facetComplex Q) Λ))
    (t2Space : T2Space (TopComb.QuasitoricManifolds.toricSpace G V
    (TopComb.Polytopes.facetComplex Q) Λ))
    (nonempty_chartedSpace :
      Nonempty
        (ChartedSpace (EuclideanSpace ℝ (Fin m))
          (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)))
    (isLocallyStandard :
      ∃ (h : Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)),
        TopComb.QuasitoricManifolds.IsLocallyStandard R G V
          (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ))
    (exists_homeomorph :
      ∃ (h : Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)),
        ContinuousSMul (Fin n → G) (TopComb.QuasitoricManifolds.toricSpace G V
    (TopComb.Polytopes.facetComplex Q) Λ) ∧
          ∃ (φ :
            MulAction.orbitRel.Quotient (Fin n → G)
                (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ)
    ≃ₜ
              ↑Q),
            (∀ (z : ↥(TopComb.QuasitoricManifolds.momentSub G V (TopComb.Polytopes.facetComplex
    Q)))
                (F : { F : Set E // Convex.IsFacet Q F }),
                ↑(φ ⟦TopComb.QuasitoricManifolds.toToric Λ z⟧) ∈ ↑F ↔ ↑z F = 0) ∧
              ∀ (x : TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex
    Q) Λ),
                MulAction.stabilizer (Fin n → G) x =
                  ⨆ (F : { F : Set E // Convex.IsFacet Q F }),
                    ⨆ (_ : ↑(φ ⟦x⟧) ∈ ↑F), TopComb.QuasitoricManifolds.characterSubgroup G Λ F) :
    TopComb.QuasitoricManifolds.IsManifoldOver G V Q Λ m
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.IsManifoldOver

/--
info: 'TopComb.QuasitoricManifolds.IsManifoldOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsManifoldOver

set_option pp.funBinderTypes true in
/--
info: TopComb.QuasitoricManifolds.exists_orbitSpace_homeomorph_polytope.{u_1, u_2, u_3, u_4} {E :
    Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {R : Type u_2} {G
    : Type u_3}
  {V : Type u_4} [CommRing R] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
    [NormedSpace ℝ V]
  [MulAction G V] [TopComb.QuasitoricManifolds.SphereAction G V]
    [TopComb.QuasitoricManifolds.PowerGroup R G]
  [IsTopologicalGroup G] {n : ℕ} (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple Q)
    (hne : Q.Nonempty)
  [Fintype { F : Set E // Convex.IsFacet Q F }] {Λ : Matrix (Fin n) { F : Set E // Convex.IsFacet
    Q F } R}
  (h : Function.Surjective ⇑(TopComb.QuasitoricManifolds.matrixHom G Λ)) :
  ∃ (φ :
    MulAction.orbitRel.Quotient (Fin n → G)
        (TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ) ≃ₜ
      ↑Q),
    (∀ (z : ↥(TopComb.QuasitoricManifolds.momentSub G V (TopComb.Polytopes.facetComplex Q)))
        (F : { F : Set E // Convex.IsFacet Q F }), ↑(φ ⟦TopComb.QuasitoricManifolds.toToric Λ z⟧)
    ∈ ↑F ↔ ↑z F = 0) ∧
      ∀ (x : TopComb.QuasitoricManifolds.toricSpace G V (TopComb.Polytopes.facetComplex Q) Λ),
        MulAction.stabilizer (Fin n → G) x =
          ⨆ (F : { F : Set E // Convex.IsFacet Q F }),
            ⨆ (_ : ↑(φ ⟦x⟧) ∈ ↑F), TopComb.QuasitoricManifolds.characterSubgroup G Λ F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_orbitSpace_homeomorph_polytope

/--
info: 'TopComb.QuasitoricManifolds.exists_orbitSpace_homeomorph_polytope' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_orbitSpace_homeomorph_polytope

/--
info: def TopComb.QuasitoricManifolds.HasSmallCover.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {n : ℕ} → Set E → (Set E → Fin n → ZMod 2)
    → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {n} Q ν =>
  ∃ x, TopComb.QuasitoricManifolds.IsManifoldOver ℤˣ ℝ Q (Matrix.of fun i F => ν (↑F) i) n
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.HasSmallCover

/--
info: 'TopComb.QuasitoricManifolds.HasSmallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.HasSmallCover

/--
info: def TopComb.QuasitoricManifolds.HasQuasitoricSpace.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {n : ℕ} → Set E → (Set E → Fin n → ℤ) →
    Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {n} Q ν =>
  ∃ x, TopComb.QuasitoricManifolds.IsManifoldOver Circle ℂ Q (Matrix.of fun i F => ν (↑F) i) (2 *
    n)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.HasQuasitoricSpace

/--
info: 'TopComb.QuasitoricManifolds.HasQuasitoricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.HasQuasitoricSpace

/--
info: TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasSmallCover.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {n : ℕ} (hn : 1 ≤ n) (hQ :
    Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n) {ν : Set E → Fin n → ZMod 2}
  (hν : TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) Q ν) :
    TopComb.QuasitoricManifolds.HasSmallCover Q ν
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasSmallCover

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasSmallCover' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasSmallCover

/--
info: TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasQuasitoricSpace.{u_1} {E : Type u_1}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} {n : ℕ} (hn : 1 ≤ n) (hQ :
    Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n) {ν : Set E → Fin n → ℤ}
  (hν : TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ Q ν) :
    TopComb.QuasitoricManifolds.HasQuasitoricSpace Q ν
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasQuasitoricSpace

/--
info: 'TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasQuasitoricSpace' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.IsNonsingularLabelling.hasQuasitoricSpace

set_option pp.funBinderTypes true in
/--
info: def TopComb.QuasitoricManifolds.universalRank.{u_1, u_2} : (F : Type u_1) →
  [Field F] → {ι : Type u_2} → PreAbstractSimplicialComplex ι → ℕ :=
fun (F : Type u_1) [Field F] {ι : Type u_2} (K : PreAbstractSimplicialComplex ι) =>
  sInf {l : ℕ | ∃ (v : ι → Fin l → F), ∀ σ ∈ K, LinearIndepOn F v ↑σ}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.universalRank

/--
info: 'TopComb.QuasitoricManifolds.universalRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.universalRank

/--
info: def TopComb.QuasitoricManifolds.fieldBuchstaberNumber.{u_1, u_2} : (F : Type u_1) →
  [Field F] → {ι : Type u_2} → [Fintype ι] → PreAbstractSimplicialComplex ι → ℕ :=
fun F [Field F] {ι} [Fintype ι] K => Fintype.card ι - TopComb.QuasitoricManifolds.universalRank F
    K
-/
#guard_msgs (whitespace := lax) in
#print TopComb.QuasitoricManifolds.fieldBuchstaberNumber

/--
info: 'TopComb.QuasitoricManifolds.fieldBuchstaberNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.fieldBuchstaberNumber

/--
info: TopComb.QuasitoricManifolds.exists_linearIndepOn_universalRank.{u_1, u_2} {F : Type u_1}
    [Field F] {ι : Type u_2}
  [Fintype ι] (K : PreAbstractSimplicialComplex ι) : ∃ v, ∀ σ ∈ K, LinearIndepOn F v ↑σ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.exists_linearIndepOn_universalRank

/--
info: 'TopComb.QuasitoricManifolds.exists_linearIndepOn_universalRank' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.exists_linearIndepOn_universalRank

/--
info: TopComb.QuasitoricManifolds.universalRank_facetComplex_eq_iff.{u_1, u_3} {F : Type u_1}
    [Field F] {E : Type u_3}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} [Fintype { G //
    Convex.IsFacet P G }]
  (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P) {n : ℕ} (hd : Convex.affineDim P
    = n) (hn : 1 ≤ n) :
  n ≤ TopComb.QuasitoricManifolds.universalRank F (TopComb.Polytopes.facetComplex P) ∧
    (TopComb.QuasitoricManifolds.universalRank F (TopComb.Polytopes.facetComplex P) = n ↔
      ∃ ν, TopComb.QuasitoricManifolds.IsNonsingularLabelling F P ν)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.QuasitoricManifolds.universalRank_facetComplex_eq_iff

/--
info: 'TopComb.QuasitoricManifolds.universalRank_facetComplex_eq_iff' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuasitoricManifolds.universalRank_facetComplex_eq_iff
