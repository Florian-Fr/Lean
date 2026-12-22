module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

@[expose] public section

/-!
# Homotopy classes from homology of the source

For the obstruction argument of Theorem 6.3 of arXiv:1502.02975, a map `f : X → Y` from a
`(q − 1)`-connected source to a simply connected target gives a homomorphism
`H_q(X; ℤ) → π_q(Y, y)` for `q ≥ 2`. Apply the inverse Hurewicz isomorphism on `X`, then
`π_q(f)`, then transport to `y`. This construction is natural in the source and invariant under
free homotopy of `f`. When `X` is a sphere and `z` generates its homology, the value at `z`
ranges over the entire homotopy group and vanishes exactly for null-homotopic maps.
-/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti TopologicalSpace
open scoped Topology.Homotopy

namespace TopComb.TopObstruction

/-- Integral singular homology of a space. -/
abbrev IntHomology (X : Type) [TopologicalSpace X] (q : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SimplyConnectedSpace Y] {n : ℕ}

/-- The inverse Hurewicz isomorphism on the source followed by the map on homotopy groups,
with base point transported to `y`. Used in Theorem 6.3 of arXiv:1502.02975. -/
def liftClass (hX : IsConnBelow (n + 2) X) (y : Y) (f : C(X, Y)) :
    IntHomology X (n + 2) →+ Additive (HomotopyGroup (Fin (n + 2)) Y y) :=
  let x := Classical.choice hX.1
  let γ := PathConnectedSpace.somePath (f x) y
  (MonoidHom.toAdditive ((homotopyGroupMulEquivOfPath (N := Fin (n + 2)) γ).toMonoidHom.comp
    (HomotopyGroup.mapHom f rfl))).comp
      (HomotopyGroup.hurewiczAddEquiv (hX.2 x)).symm.toAddMonoidHom

private theorem liftClass_at_choice (hX : IsConnBelow (n + 2) X) (y : Y) (f : C(X, Y))
    (a : HomotopyGroup (Fin (n + 2)) X (Classical.choice hX.1)) :
    liftClass hX y f
      (HomotopyGroup.hurewiczIntHom X _ (n + 1) (Additive.ofMul a)) =
    Additive.ofMul (homotopyGroupTransport (PathConnectedSpace.somePath (f _) y)
      (HomotopyGroup.map f rfl a)) := by
  rw [← HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom (hX.2 (Classical.choice hX.1))]
  unfold liftClass
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  exact congrArg Additive.ofMul (homotopyGroupMulEquivOfPath_apply _ _)

/-- Evaluation on a Hurewicz class with any choice of base point and path. -/
theorem liftClass_hurewiczIntHom (hX : IsConnBelow (n + 2) X) (y : Y) (f : C(X, Y))
    {x : X} (a : HomotopyGroup (Fin (n + 2)) X x) (γ : Path (f x) y) :
    liftClass hX y f (HomotopyGroup.hurewiczIntHom X x (n + 1) (Additive.ofMul a)) =
      Additive.ofMul (homotopyGroupTransport γ (HomotopyGroup.map f rfl a)) := by
  have : PathConnectedSpace X := (isConnBelow_one_iff X |>.mp (hX.mono (by omega))).2
  let p := PathConnectedSpace.somePath x (Classical.choice hX.1)
  have hp := map_homotopyGroupEquivOfPath f p a
  rw [homotopyGroupEquivOfPath_apply, homotopyGroupEquivOfPath_apply] at hp
  rw [← HomotopyGroup.hurewiczIntHom_homotopyGroupTransport p a, liftClass_at_choice, hp]
  let δ := PathConnectedSpace.somePath (f (Classical.choice hX.1)) y
  have h := homotopyGroupTransport_congr (N := Fin (n + 2))
    (SimplyConnectedSpace.paths_homotopic γ ((p.map f.continuous).trans δ))
  rw [h, homotopyGroupTransport_trans, Function.comp_apply]

private theorem exists_hurewiczIntHom (hX : IsConnBelow (n + 2) X) (z : IntHomology X (n + 2)) :
    ∃ (x : X) (a : HomotopyGroup (Fin (n + 2)) X x),
      HomotopyGroup.hurewiczIntHom X x (n + 1) (Additive.ofMul a) = z := by
  obtain ⟨x⟩ := hX.1
  obtain ⟨a, ha⟩ := (HomotopyGroup.hurewiczAddEquiv (hX.2 x)).surjective z
  rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom] at ha
  exact ⟨x, a.toMul, ha⟩

/-- Naturality in a `(q − 1)`-connected source, for Theorem 6.3 of arXiv:1502.02975. -/
theorem liftClass_comp (hX : IsConnBelow (n + 2) X) (hZ : IsConnBelow (n + 2) Z)
    (y : Y) (f : C(X, Y)) (g : C(Z, X)) (z : IntHomology Z (n + 2)) :
    liftClass hZ y (f.comp g) z = liftClass hX y f
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom g)).hom z) := by
  obtain ⟨x, a, rfl⟩ := exists_hurewiczIntHom hZ z
  let γ := PathConnectedSpace.somePath (f (g x)) y
  rw [← HomotopyGroup.hurewiczIntHom_map g rfl a, liftClass_hurewiczIntHom hZ y _ a γ,
    liftClass_hurewiczIntHom hX y _ _ γ, HomotopyGroup.map_comp_apply]

/-- Freely homotopic maps give the same homomorphism, since the target is simply connected. -/
theorem liftClass_homotopic (hX : IsConnBelow (n + 2) X) (y : Y) {f g : C(X, Y)}
    (h : f.Homotopic g) : liftClass hX y f = liftClass hX y g := by
  obtain ⟨H⟩ := h
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, a, rfl⟩ := exists_hurewiczIntHom hX z
  let γ := PathConnectedSpace.somePath (g x) y
  rw [liftClass_hurewiczIntHom hX y f a (((H.evalAt x).cast rfl rfl).trans γ),
    liftClass_hurewiczIntHom hX y g a γ, homotopyGroupTransport_trans, Function.comp_apply,
    homotopyGroupTransport_map H rfl rfl a]

/-- A null-homotopic map induces the zero homomorphism. -/
theorem liftClass_of_nullhomotopic (hX : IsConnBelow (n + 2) X) (y : Y) {f : C(X, Y)}
    (hf : f.Nullhomotopic) : liftClass hX y f = 0 := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, a, rfl⟩ := exists_hurewiczIntHom hX z
  let γ := PathConnectedSpace.somePath (f x) y
  rw [liftClass_hurewiczIntHom hX y f a γ, HomotopyGroup.map_eq_one_of_nullhomotopic hf,
    ← homotopyGroupMulEquivOfPath_apply, map_one]
  rfl

section Sphere

private abbrev Src (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)

private def sphereGen (n : ℕ) : IntHomology (Src n) (n + 2) :=
  (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 2))).hom 1

private theorem bijective_sphereGen (n : ℕ) :
    Function.Bijective (fun a : ℤ => a • sphereGen n) := by
  let e := (asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 2)))).toLinearEquiv
  have he : ⇑e = fun a : ℤ => a • sphereGen n := by
    funext a
    rw [sphereGen, ← map_zsmul, smul_eq_mul, mul_one, CategoryTheory.Iso.toLinearEquiv_apply,
      asIso_hom]
  exact he ▸ e.bijective

private theorem liftClass_sphereGen (hS : IsConnBelow (n + 2) (Src n)) (y : Y) (f : C(Src n, Y))
    (γ : Path (f (sphereNorthPole (n + 2))) y) :
    liftClass hS y f (sphereGen n) = Additive.ofMul (homotopyGroupMulEquivOfPath γ
      (⟦GenLoop.map f rfl (sphereGenLoop (n + 2))⟧ :
        HomotopyGroup (Fin (n + 2)) Y (f (sphereNorthPole (n + 2))))) := by
  have h := liftClass_hurewiczIntHom hS y f
    (⟦sphereGenLoop (n + 2)⟧ : HomotopyGroup (Fin (n + 2)) _ _) γ
  erw [HomotopyGroup.hurewiczIntHom_mk, HomotopyGroup.map_mk] at h
  exact h.trans (congrArg Additive.ofMul (homotopyGroupMulEquivOfPath_apply γ _).symm)

private theorem liftClass_sphereGen_based (hS : IsConnBelow (n + 2) (Src n)) (y : Y)
    (f : C(Src n, Y)) (hf : f (sphereNorthPole (n + 2)) = y) :
    liftClass hS y f (sphereGen n) =
      Additive.ofMul (⟦GenLoop.map f hf (sphereGenLoop (n + 2))⟧ :
        HomotopyGroup (Fin (n + 2)) Y y) := by
  subst y
  erw [liftClass_sphereGen hS _ _ (Path.refl _), homotopyGroupMulEquivOfPath_apply,
    homotopyGroupTransport_refl, id_eq]
  rfl

private theorem liftClass_sphereGen_eq_zero_iff (hS : IsConnBelow (n + 2) (Src n)) (y : Y)
    (f : C(Src n, Y)) : liftClass hS y f (sphereGen n) = 0 ↔ f.Nullhomotopic := by
  let γ := PathConnectedSpace.somePath (f (sphereNorthPole (n + 2))) y
  have h : GenLoop.toSphere (GenLoop.map f rfl (sphereGenLoop (n + 2))) = f := by
    ext s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 2) s
    erw [GenLoop.toSphere_cubeToSphere, GenLoop.map_apply, sphereGenLoop_apply]
  erw [liftClass_sphereGen hS y f γ, ofMul_eq_zero, MulEquiv.map_eq_one_iff,
    HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere, h]

private theorem surjective_liftClass_sphereGen (hS : IsConnBelow (n + 2) (Src n)) (y : Y) :
    Function.Surjective (fun f : C(Src n, Y) => liftClass hS y f (sphereGen n)) := by
  intro a
  obtain ⟨b, rfl⟩ := Additive.ofMul.surjective a
  induction b using Quotient.inductionOn with
  | h p =>
    refine ⟨GenLoop.toSphere p, ?_⟩
    change liftClass hS y (GenLoop.toSphere p) (sphereGen n) = _
    erw [liftClass_sphereGen_based hS y _ (GenLoop.toSphere_sphereNorthPole p),
      GenLoop.map_toSphere_sphereGenLoop]
    rfl

/-- For a sphere a map is null-homotopic iff its homotopy class evaluated at a homology
generator vanishes. This detects extendibility over a simplex in Theorem 6.3 of
arXiv:1502.02975. -/
theorem liftClass_eq_zero_iff (hX : IsConnBelow (n + 2) X) (y : Y)
    (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
    {z : IntHomology X (n + 2)} (hz : Function.Surjective (fun a : ℤ => a • z)) (f : C(X, Y)) :
    liftClass hX y f z = 0 ↔ f.Nullhomotopic := by
  constructor
  · intro h
    have hS := (IsConnBelow.homeomorph_iff e _).mp hX
    have hv : ∀ b, liftClass hX y f b = 0 := by
      intro b
      obtain ⟨k, rfl⟩ := hz b
      rw [map_zsmul, h, smul_zero]
    have hp : (f.comp (⟨e.symm, e.symm.continuous⟩ : C(Src n, X))).Nullhomotopic := by
      apply (liftClass_sphereGen_eq_zero_iff hS y _).mp
      rw [liftClass_comp hX hS]
      exact hv _
    have he : (f.comp (⟨e.symm, e.symm.continuous⟩ : C(Src n, X))).comp ⟨e, e.continuous⟩ = f := by
      ext x
      exact congrArg f (e.symm_apply_apply x)
    exact he ▸ hp.comp_left ⟨e, e.continuous⟩
  · intro hf
    rw [liftClass_of_nullhomotopic hX y hf, AddMonoidHom.zero_apply]

/-- Every element of the target homotopy group is realized by a map out of a sphere with
a chosen homology generator, as needed for Theorem 6.3 of arXiv:1502.02975. -/
theorem surjective_liftClass (hX : IsConnBelow (n + 2) X) (y : Y)
    (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
    {z : IntHomology X (n + 2)} (hz : Function.Surjective (fun a : ℤ => a • z)) :
    Function.Surjective (fun f : C(X, Y) => liftClass hX y f z) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)
  let E : TopCat.of X ≅ TopCat.of (Src n) := TopCat.isoOfHomeo e
  let L := (H.mapIso E).toLinearEquiv
  obtain ⟨k, hk⟩ := (bijective_sphereGen n).2 (L z)
  obtain ⟨m, hm⟩ := hz (L.symm (sphereGen n))
  dsimp only at hk hm
  have hmk : k * m = 1 := by
    apply (bijective_sphereGen n).1
    change (k * m) • sphereGen n = (1 : ℤ) • sphereGen n
    rw [mul_comm, mul_smul, hk, ← map_zsmul, hm, L.apply_symm_apply, one_smul]
  intro a
  have hS := (IsConnBelow.homeomorph_iff e _).mp hX
  obtain ⟨g, hg⟩ := surjective_liftClass_sphereGen hS y (m • a)
  dsimp only at hg
  refine ⟨g.comp ⟨e, e.continuous⟩, ?_⟩
  change liftClass hX y (g.comp ⟨e, e.continuous⟩) z = a
  rw [liftClass_comp hS hX]
  change liftClass hS y g (L z) = a
  rw [← hk, map_zsmul, hg, smul_smul, hmk, one_smul]

end Sphere

end TopComb.TopObstruction
