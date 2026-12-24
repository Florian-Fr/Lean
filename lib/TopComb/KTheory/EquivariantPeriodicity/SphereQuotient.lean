module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TopComb.KTheory.EquivariantPairs.LongExactSequence
public import TopComb.KTheory.EquivariantPeriodicity.IndexOperations

/-!
# The K-groups of `S² ∧ Y` and of `Y × S²`

Let `Y` be a pointed compact Hausdorff `G`-space with base point `y₀`, for a finite group `G`, and
let `∞` be a point of the 2-sphere, with trivial action. The quotient map `Y × S² → S² ∧ Y`
collapses `Y × ∞ ∪ y₀ × S²`. The two parts are retracts of `Y × S²`, and therefore the pullback
`K̃_G(S² ∧ Y) → K_G(Y × S²)` is injective, and its image consists of the elements whose restrictions
to `Y × ∞` and to `y₀ × S²` are zero.

* `TopComb.reducedKMap_injective_of_retracts`, `TopComb.exists_reducedKMap_eq_of_retracts`: the
  general statement for the collapse of a wedge of two retracts.
* `TopComb.sphereQuot`: the quotient map `Y × S² → S² ∧ Y`.
* `TopComb.pull_sphereQuot_injective`, `TopComb.exists_pull_sphereQuot_eq`: the statement for the
  product with the 2-sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb

open BurnsideRing PointedGSpace
open KTheory (Sphere2)

variable {G : Type u} [Group G]

/-! ### Quotients by a wedge of retracts -/

section Retracts

theorem suspension_map_constHom {V : Type} [NormedAddCommGroup V] [DistribMulAction G V]
    (A B : PointedGSpace.{v} G) : (suspension V).map (constHom A B) = constHom _ _ :=
  Smash.map_ext fun s _ ↦ Smash.mk_right s

variable [Finite G] {A B C M Q : PointedGSpace.{v} G}

/-- An element of `K̃_G(C)` is zero if its restrictions to `A` and to `B` are zero, where `B` is a
retract of `C` through the collapse of `A`. -/
theorem eq_zero_of_restrictions (hC : IsCompactT2 C) {i : A ⟶ C} {p : C ⟶ B} {s : B ⟶ C}
    (hi : IsClosedEmbedding (map i).1) (hp : IsCollapse (map p).1 (range (map i).1) B.pt)
    (hs : s ≫ p = 𝟙 B) {x : reducedContinuousK C} (h1 : reducedKMap i x = 0)
    (h2 : reducedKMap s x = 0) : x = 0 := by
  obtain ⟨w, rfl⟩ := (exact_reducedKMap_collapse hC hi hp x).1 h1
  rw [← LinearMap.comp_apply, ← reducedKMap_comp, hs, reducedKMap_id] at h2
  rw [show w = 0 from h2, map_zero]

/-- The data of a closed subspace `C` of `M` which is the wedge of two retracts `A` and `B` of `M`,
and of the quotient `Q` of `M` by `C`. -/
structure RetractWedge (i : A ⟶ C) (p : C ⟶ B) (s : B ⟶ C) (j : C ⟶ M) (c : M ⟶ Q) (r₁ : M ⟶ A)
    (r₂ : M ⟶ B) : Prop where
  compactC : IsCompactT2 C
  compactB : IsCompactT2 B
  compactM : IsCompactT2 M
  compactQ : IsCompactT2 Q
  compactA : IsCompactT2 A
  embedding_i : IsClosedEmbedding (map i).1
  collapse_p : IsCollapse (map p).1 (range (map i).1) B.pt
  section_s : s ≫ p = 𝟙 B
  embedding_j : IsClosedEmbedding (map j).1
  collapse_c : IsCollapse (map c).1 (range (map j).1) Q.pt
  retract_i : i ≫ j ≫ r₁ = 𝟙 A
  retract_s : s ≫ j ≫ r₂ = 𝟙 B
  const_i : i ≫ j ≫ r₂ = constHom A B
  const_s : s ≫ j ≫ r₁ = constHom B A

variable {i : A ⟶ C} {p : C ⟶ B} {s : B ⟶ C} {j : C ⟶ M} {c : M ⟶ Q} {r₁ : M ⟶ A} {r₂ : M ⟶ B}
  (h : RetractWedge i p s j c r₁ r₂)

include h

theorem RetractWedge.surjective_suspension : Function.Surjective
    (reducedKMap ((suspension (TrivialRep G 1)).map j)) := by
  intro x
  let S := suspension.{v} (G := G) (TrivialRep G 1)
  let a := reducedKMap (S.map i) x
  let b := reducedKMap (S.map s) x
  refine ⟨reducedKMap (S.map r₁) a + reducedKMap (S.map r₂) b, ?_⟩
  have key {A' B' : PointedGSpace.{v} G} (f : A' ⟶ C) (r : M ⟶ B')
      (y : reducedContinuousK (S.obj B')) :
      reducedKMap (S.map f) (reducedKMap (S.map j) (reducedKMap (S.map r) y)) =
        reducedKMap (S.map (f ≫ j ≫ r)) y := by
    rw [S.map_comp, S.map_comp, reducedKMap_comp, reducedKMap_comp]
    rfl
  rw [← sub_eq_zero]
  refine eq_zero_of_restrictions (h.compactC.suspension 1)
    (isClosedEmbedding_suspension 1 h.compactA h.compactC h.embedding_i)
    (isCollapse_suspension 1 h.compactC h.compactB h.collapse_p)
    (by rw [← Functor.map_comp, h.section_s, CategoryTheory.Functor.map_id]) ?_ ?_
  · refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans ?_)
    rw [key, key, h.retract_i, h.const_i, suspension_map_constHom, reducedKMap_constHom,
      CategoryTheory.Functor.map_id, reducedKMap_id]
    exact add_zero a
  · refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans ?_)
    rw [key, key, h.retract_s, h.const_s, suspension_map_constHom, reducedKMap_constHom,
      CategoryTheory.Functor.map_id, reducedKMap_id]
    exact zero_add b

/-- The pullback along the collapse of a wedge of two retracts is injective. -/
theorem reducedKMap_injective_of_retracts : Function.Injective (reducedKMap c) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := (exact_cofibreBoundary_collapse h.compactC h.compactM h.compactQ
    h.embedding_j h.collapse_c y).1 hy
  exact (exact_line_cofibreBoundary h.compactC h.compactM h.compactQ
    h.embedding_j h.collapse_c z).2 (h.surjective_suspension z)

/-- The image of the pullback along the collapse of a wedge of two retracts consists of the
elements whose restrictions to the retracts are zero. -/
theorem exists_reducedKMap_eq_of_retracts {u : reducedContinuousK M}
    (h1 : reducedKMap (i ≫ j) u = 0) (h2 : reducedKMap (s ≫ j) u = 0) :
    ∃ z, reducedKMap c z = u := by
  refine (exact_reducedKMap_collapse h.compactM h.embedding_j h.collapse_c u).1 ?_
  refine eq_zero_of_restrictions h.compactC h.embedding_i h.collapse_p h.section_s ?_ ?_
  · rwa [reducedKMap_comp] at h1
  · rwa [reducedKMap_comp] at h2

end Retracts

/-! ### The product with the 2-sphere -/

section Sphere

variable (G) in
/-- A homeomorphism between the 2-sphere and the one-point compactification of the trivial
representation `ℝ²`. -/
def sphereCoord : Sphere2 ≃ₜ OnePoint (TrivialRep G 2) :=
  have h : Module.finrank ℝ (TrivialRep G 2) + 1 = Fintype.card (Fin 3) :=
    congrArg (· + 1) (Module.finrank_fin_fun ℝ (n := 2))
  (onePointEquivSphereOfFinrankEq h).symm

variable (G) in
/-- The point of the 2-sphere which corresponds to the point at infinity. -/
def spherePole : Sphere2 := (sphereCoord G).symm OnePoint.infty

omit [Group G] in
theorem sphereCoord_eq_infty_iff {s : Sphere2} :
    sphereCoord G s = OnePoint.infty ↔ s = spherePole G :=
  (Homeomorph.eq_symm_apply _).symm

variable (Y : PointedGSpace.{v} G)

/-- The quotient map `Y × S² → S² ∧ Y`. -/
def sphereQuot : SphereProd G Y →[G] (suspension (TrivialRep G 2)).obj Y where
  toFun p := Smash.mk (sphereCoord G p.2) p.1
  map_smul' g p := by
    refine congrArg (Smash.mk · (g • p.1)) ?_
    change sphereCoord G p.2 = g • sphereCoord G p.2
    cases sphereCoord G p.2 <;> rfl

theorem continuous_sphereQuot : Continuous (sphereQuot Y) :=
  Collapse.continuous_mk.comp
    (((sphereCoord G).continuous.comp continuous_snd).prodMk continuous_fst)

/-- The inclusion `Y → Y × S²`, `y ↦ (y, ∞)`. -/
def poleIncl (X : Type v) [MulAction G X] : X →[G] SphereProd G X where
  toFun y := (y, spherePole G)
  map_smul' _ _ := rfl

theorem continuous_poleIncl (X : Type v) [MulAction G X] [TopologicalSpace X] :
    Continuous (poleIncl (G := G) X) := continuous_id.prodMk continuous_const

namespace SphereQuotient

/-- The product `Y × S²` as a pointed space. -/
def prod : PointedGSpace.{v} G :=
  ⟨SphereProd G Y, (Y.pt, spherePole G), fun g ↦ Prod.ext (Y.smul_pt g) rfl⟩

variable (G) in
/-- The 2-sphere as a pointed space with trivial action. -/
def sphere : PointedGSpace.{v} G :=
  ⟨TrivialGSpace G (ULift.{v} Sphere2), ULift.up (spherePole G), fun _ ↦ rfl⟩

/-- The subset `Y × ∞ ∪ y₀ × S²` of `Y × S²`. -/
def wedgeSet : SubMulAction G (SphereProd G Y) where
  carrier := {p | p.1 = Y.pt ∨ p.2 = spherePole G}
  smul_mem' g _ hp := hp.imp (fun h ↦ (congrArg (g • ·) h).trans (Y.smul_pt g)) id

/-- The wedge `Y × ∞ ∪ y₀ × S²` as a pointed space. -/
def wedge : PointedGSpace.{v} G :=
  ⟨wedgeSet Y, ⟨(Y.pt, spherePole G), .inl rfl⟩, fun g ↦ Subtype.ext (Prod.ext (Y.smul_pt g) rfl)⟩

/-- The inclusion of `y₀ × S²`. -/
def sphereIn : sphere G ⟶ wedge Y :=
  ⟨⟨⟨fun s ↦ ⟨(Y.pt, s.down), .inl rfl⟩, (continuous_const.prodMk
    continuous_uliftDown).subtype_mk _⟩, fun g _ ↦ Subtype.ext (Prod.ext (Y.smul_pt g).symm rfl)⟩,
      rfl⟩

/-- The collapse of `y₀ × S²`. -/
def wedgeFst : wedge Y ⟶ Y :=
  ⟨⟨⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The inclusion of `Y × ∞`. -/
def spaceIn : Y ⟶ wedge Y :=
  ⟨⟨⟨fun y ↦ ⟨(y, spherePole G), .inr rfl⟩, (continuous_id.prodMk
    continuous_const).subtype_mk _⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The inclusion of the wedge into the product. -/
def wedgeIncl : wedge Y ⟶ prod Y :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The quotient map, as a pointed map. -/
def quot : prod Y ⟶ (suspension (TrivialRep G 2)).obj Y :=
  ⟨⟨⟨sphereQuot Y, continuous_sphereQuot Y⟩, (sphereQuot Y).map_smul⟩, Smash.mk_right _⟩

/-- The projection onto the 2-sphere. -/
def prodSnd : prod Y ⟶ sphere G :=
  ⟨⟨⟨fun p ↦ ULift.up p.2, continuous_uliftUp.comp continuous_snd⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The projection onto `Y`. -/
def prodFst : prod Y ⟶ Y := ⟨⟨⟨Prod.fst, continuous_fst⟩, fun _ _ ↦ rfl⟩, rfl⟩

variable {Y} (hY : IsCompactT2 Y)
include hY

theorem isCompactT2_prod : IsCompactT2 (prod Y) where
  compactSpace :=
    have := hY.compactSpace
    inferInstanceAs (CompactSpace (Y × Sphere2))
  t2Space :=
    have := hY.t2Space
    inferInstanceAs (T2Space (Y × Sphere2))
  continuousConstSMul := ⟨fun g ↦
    have := hY.continuousConstSMul
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩

theorem isClosed_wedgeSet : IsClosed (wedgeSet Y : Set (SphereProd G Y)) :=
  have := hY.t2Space
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

theorem isCompactT2_wedge : IsCompactT2 (wedge Y) where
  compactSpace :=
    have : CompactSpace (SphereProd G Y) := (isCompactT2_prod hY).compactSpace
    isCompact_iff_compactSpace.1 (isClosed_wedgeSet hY).isCompact
  t2Space :=
    have : T2Space (SphereProd G Y) := (isCompactT2_prod hY).t2Space
    inferInstanceAs (T2Space (wedgeSet Y))
  continuousConstSMul := ⟨fun g ↦
    have := (isCompactT2_prod hY).continuousConstSMul
    ((continuous_const_smul (T := prod Y) g).comp continuous_subtype_val).subtype_mk _⟩

omit hY in
theorem isCompactT2_sphere : IsCompactT2 (sphere.{u, v} G) where
  compactSpace := inferInstanceAs (CompactSpace (ULift Sphere2))
  t2Space := inferInstanceAs (T2Space (ULift Sphere2))
  continuousConstSMul := ⟨fun _ ↦ continuous_id⟩

theorem retractWedge : RetractWedge (sphereIn Y) (wedgeFst Y) (spaceIn Y) (wedgeIncl Y) (quot Y)
    (prodSnd Y) (prodFst Y) := by
  have hC := isCompactT2_wedge hY
  have hM := isCompactT2_prod hY
  have hQ := hY.suspension 2
  have hS := isCompactT2_sphere.{u, v} (G := G)
  have := hC.compactSpace
  have := hC.t2Space
  have := hM.compactSpace
  have := hM.t2Space
  have := hQ.t2Space
  have := hY.t2Space
  have := hS.compactSpace
  have hw : range (map (wedgeIncl Y)).1 = (wedgeSet Y : Set (SphereProd G Y)) := Subtype.range_val
  refine ⟨hC, hY, hM, hQ, hS, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact (map (sphereIn Y)).1.continuous.isClosedEmbedding fun s s' h ↦
      ULift.down_injective (congrArg (fun p : wedge Y ↦ p.1.2) h)
  · refine isCollapse_of_compact (map (wedgeFst Y)).1.continuous (fun y ↦ ⟨(map (spaceIn Y)).1 y,
      rfl⟩) (by rintro _ ⟨s, rfl⟩; rfl) fun p p' h hp ↦ ?_
    have hy : p.1.1 ≠ Y.pt := fun hy ↦ hp ⟨ULift.up p.1.2, Subtype.ext (Prod.ext hy.symm rfl)⟩
    have h1 := p.2.resolve_left hy
    have h2 := p'.2.resolve_left fun h' ↦ hy (Eq.trans h h')
    exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
  · exact (isClosed_wedgeSet hY).isClosedEmbedding_subtypeVal
  · rw [hw]
    refine isCollapse_of_compact (continuous_sphereQuot Y) (fun z ↦ ?_) (fun p hp ↦ ?_)
      fun p p' h hp ↦ ?_
    · induction z using Smash.mk_induction with
      | h s y => exact ⟨(y, (sphereCoord G).symm s), congrArg (Smash.mk · y)
          ((sphereCoord G).apply_symm_apply s)⟩
    · exact smash_mk_eq_pt_iff.2 (hp.symm.imp sphereCoord_eq_infty_iff.2 id)
    · obtain ⟨h1, h2⟩ := not_or.1 hp
      obtain ⟨h3, h4⟩ := (smash_mk_eq_iff (fun h ↦ h2 (sphereCoord_eq_infty_iff.1 h)) h1).1 h
      exact Prod.ext h4 ((sphereCoord G).injective h3)

end SphereQuotient

variable {Y} [Finite G] (hY : IsCompactT2 Y)
include hY

/-- The pullback `K̃_G(S² ∧ Y) → K_G(Y × S²)` is injective. -/
theorem pull_sphereQuot_injective {z z' : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y)}
    (h : pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z.1 =
      pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z'.1) : z = z' :=
  reducedKMap_injective_of_retracts (SphereQuotient.retractWedge hY) (Subtype.ext h)

/-- The image of the pullback `K̃_G(S² ∧ Y) → K_G(Y × S²)` consists of the elements whose
restrictions to `Y × ∞` and to `y₀ × S²` are zero. -/
theorem exists_pull_sphereQuot_eq {u : ContinuousK G (SphereProd G Y)}
    (h1 : pullContinuousK (poleIncl Y) (continuous_poleIncl Y) u = 0)
    (h2 : pullContinuousK (sphereMap (baseMap Y))
      (continuous_sphereMap (baseMap Y) continuous_const) u = 0) :
    ∃ z : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y),
      pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z.1 = u := by
  have h3 : u ∈ reducedContinuousK (SphereQuotient.prod Y) := by
    refine mem_reducedContinuousK.2 ((pullContinuousK_comp (baseMap Y) continuous_const (poleIncl Y)
      (continuous_poleIncl Y) u).trans ?_)
    rw [h1, map_zero]
  have h4 : reducedKMap (SphereQuotient.sphereIn Y ≫ SphereQuotient.wedgeIncl Y) ⟨u, h3⟩ = 0 := by
    let k : TrivialGSpace G (ULift.{v} Sphere2) →[G] SphereProd G PUnit.{1} :=
      ⟨fun s ↦ (PUnit.unit, s.down), fun _ _ ↦ rfl⟩
    refine Subtype.ext ((pullContinuousK_comp k (continuous_const.prodMk continuous_uliftDown)
      (sphereMap (baseMap Y)) (continuous_sphereMap (baseMap Y) continuous_const) u).trans ?_)
    rw [h2, map_zero]
    rfl
  obtain ⟨z, hz⟩ := exists_reducedKMap_eq_of_retracts (SphereQuotient.retractWedge hY) h4
    (Subtype.ext h1)
  exact ⟨z, congrArg Subtype.val hz⟩

end Sphere

end TopComb
