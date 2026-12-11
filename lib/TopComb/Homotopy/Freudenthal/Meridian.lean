module

public import TopComb.Homotopy.Backport.SphereSuspension
public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.PathSpace.Loop
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

@[expose] public section

/-!
# The meridian `Sⁿ → ΩSⁿ⁺¹` is `(2n − 1)`-connected

This is the key step of the Freudenthal suspension theorem for spheres, by homology.

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, pointed at its north pole
(Tau Ceti's model), and let `σ : Sⁿ × I → Sⁿ⁺¹` be Tau Ceti's suspension map
(`TauCeti.sphereSuspensionMap`, backported in `TopComb.Homotopy.Backport`). The **meridian**
`μ : Sⁿ → ΩSⁿ⁺¹`, `v ↦ (s ↦ σ (v, s))` (`TopComb.Freudenthal.sphereMeridian`), sends the north pole to
the constant loop, and the suspension homomorphism of spheres is the map it induces followed by the
loop shift `π_{m+1}(ΩSⁿ⁺¹) ≅ π_{m+2}(Sⁿ⁺¹)` (`TopComb.Freudenthal.sphereSuspensionHom_eq`).

**Theorem** (`TopComb.Freudenthal.sphereMeridian_isNConnected`). For `n ≥ 2` the meridian is
`(2n − 1)`-connected.

**Proof.** Both spaces are simply connected (`n ≥ 2`). By the homological Whitehead theorem
(PaperLib, `ContinuousMap.isNConnected_iff_singularHomologyMap_int`) it suffices that `μ` induces
isomorphisms on `H_k(−; ℤ)` for `k ≤ 2n − 1`:
* `k = 0`: both spaces are path connected (`TopComb.Freudenthal.isIso_hmap_zero`);
* `k ∉ {0, n}`: both groups vanish, `H_k(Sⁿ)` by the homology of spheres, and `H_k(ΩSⁿ⁺¹)` because
  it vanishes in degrees not divisible by `n` (Tau Ceti, the Wang sequence of the path fibration);
* `k = n`: both spaces are `(n − 1)`-connected, so the Hurewicz maps are isomorphisms, and on `πₙ`
  the meridian is, up to the loop shift, `E : πₙ(Sⁿ) → πₙ₊₁(Sⁿ⁺¹)`, which sends the generator `ιₙ`
  to the generator `ιₙ₊₁` of an infinite cyclic group, hence is bijective
  (`TopComb.Freudenthal.sphereSuspensionHom_bijective_self`). ∎

## References

* A. Hatcher, *Algebraic Topology*, Section 4.2 (Corollary 4.33, the homological Whitehead theorem;
  the Freudenthal suspension theorem) and Section 4.J (the homology of `ΩSⁿ⁺¹`).
-/

open Metric TauCeti
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace TopComb.Freudenthal

/-- The unit sphere `Sⁿ` of `EuclideanSpace ℝ (Fin (n + 1))`, Tau Ceti's model of the sphere. -/
abbrev Sph (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

/-- The **meridian** `Sⁿ → ΩSⁿ⁺¹`, `v ↦ (s ↦ σ (v, s))`: the meridian `X → Ω(ΣX)` of the reduced
suspension followed by the loop map of `ΣSⁿ ≃ₜ Sⁿ⁺¹`. -/
def sphereMeridian (n : ℕ) [NeZero n] :
    C(Sph n, Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1))) :=
  (ContinuousMap.loopMap ⟨sphereReducedSuspensionHomeomorph n,
      (sphereReducedSuspensionHomeomorph n).continuous⟩
    sphereReducedSuspensionHomeomorph_basepoint).comp ReducedSuspension.meridian

/-- The meridian through `v` at time `s` is `σ (v, s)`. -/
theorem sphereMeridian_apply (n : ℕ) [NeZero n] (v : Sph n) (s : I) :
    sphereMeridian n v s = sphereSuspensionMap n (v, s) := by
  simp [sphereMeridian]

/-- The meridian through the north pole is the constant loop. -/
theorem sphereMeridian_northPole (n : ℕ) [NeZero n] :
    sphereMeridian n (sphereNorthPole n) = Path.refl _ := by
  simp [sphereMeridian]

/-- **The suspension homomorphism is the loop shift of the map induced by the meridian.** -/
theorem sphereSuspensionHom_eq (n : ℕ) [NeZero n] (m : ℕ) (a : π_ (m + 1) (Sph n) (sphereNorthPole n)) :
    sphereSuspensionHom n m a =
      HomotopyGroup.pathLoopSpaceMulEquiv m (HomotopyGroup.map (sphereMeridian n) (sphereMeridian_northPole n) a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [HomotopyGroup.map_mk, HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph]
    refine sphereSuspensionHom_mk p _ fun t ↦ ?_
    rw [GenLoop.genLoopLoopHomeomorph_apply]
    rw [GenLoop.map_apply, sphereMeridian_apply]
    rfl


/-- `Sⁿ` is simply connected for `n ≥ 2`. -/
theorem simplyConnectedSpace_sph {n : ℕ} (hn : 2 ≤ n) : SimplyConnectedSpace (Sph n) :=
  simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 2 < n + 1)) 0 zero_le_one

/-- `ΩSⁿ⁺¹` is simply connected for `n ≥ 2`: it is path connected and `π₁(ΩSⁿ⁺¹) ≅ π₂(Sⁿ⁺¹) = 0`. -/
theorem simplyConnectedSpace_loop_sph {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1))) := by
  have : PathConnectedSpace (Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1))) :=
    pathConnectedSpace_loopSpace_sphere (finrank_euclideanSpace_fin) (by omega) _
  have h2 : Subsingleton (π_ 2 (Sph (n + 1)) (sphereNorthPole (n + 1))) :=
    subsingleton_homotopyGroup_sphere_of_lt finrank_euclideanSpace_fin (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) _
  have : Subsingleton (FundamentalGroup (Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1)))
      (Path.refl _)) :=
    (HomotopyGroup.pi1EquivFundamentalGroup.symm.trans
      (HomotopyGroup.pathLoopSpaceMulEquiv 0).toEquiv).subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (Path.refl _)


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

/-- `H_k(f; ℤ)`, singular homology with integer coefficients as a functor to `ModuleCat ℤ`. -/
abbrev Hmap (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)

/-- `H_k(X; ℤ)`. -/
abbrev Hobj (k : ℕ) (X : Type) [TopologicalSpace X] :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- A map between path-connected spaces is an isomorphism on `H₀`. Reproduced from the private
lemma `isIso_singularHomology_zero_of_pathConnected` of PaperLib's `HomologyWhitehead`. -/
theorem isIso_hmap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) : IsIso (Hmap 0 f) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let R := ModuleCat.of ℤ ℤ
  let sX := TauCeti.singularHomology₀Section R (X := TopCat.of X) x₀
  let εX := (TopCat.of X).singularHomology₀ε R
  let sY := TauCeti.singularHomology₀Section R (X := TopCat.of Y) (f x₀)
  let εY := (TopCat.of Y).singularHomology₀ε R
  have hsX : IsIso sX := ⟨εX,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of X) x₀,
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of X) x₀⟩
  have hsY : IsIso sY := ⟨εY,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of Y) (f x₀),
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of Y) (f x₀)⟩
  have hnat : sX ≫ Hmap 0 f = sY :=
    TauCeti.singularHomology₀Section_naturality R (TopCat.ofHom f) x₀
  have : Hmap 0 f = inv sX ≫ sY := by
    rw [← hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [this]
  infer_instance

/-- `H_k(Sⁿ; ℤ) = 0` for `k ∉ {0, n}`. -/
theorem isZero_hobj_sph {n k : ℕ} (hk0 : k ≠ 0) (hkn : k ≠ n) : IsZero (Hobj k (Sph n)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    finrank_euclideanSpace_fin hkn).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) j).app _).symm

/-- `H_k(ΩSⁿ⁺¹; ℤ) = 0` when `n ∤ k` (Tau Ceti). -/
theorem isZero_hobj_loop {n k : ℕ} (hn : 1 ≤ n) (hk : ¬ n ∣ k) :
    IsZero (Hobj k (Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1)))) :=
  isZero_singularHomology_loopSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1 + 1)))
    finrank_euclideanSpace_fin (by omega) _ ℤ (by simpa using hk)


/-- A homomorphism from a cyclic group sending a generator to a generator of infinite order is
bijective. -/
theorem bijective_of_zpowers_eq_top {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G)
    (hg : Subgroup.zpowers g = ⊤) (hfg : Subgroup.zpowers (f g) = ⊤) (hinf : orderOf (f g) = 0) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_one f).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers g)
    rw [map_zpow] at hx
    have : ((orderOf (f g) : ℤ)) ∣ k := orderOf_dvd_iff_zpow_eq_one.2 hx
    rw [hinf, Nat.cast_zero, zero_dvd_iff] at this
    rw [this, zpow_zero]
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1
      (hfg ▸ Subgroup.mem_top y : y ∈ Subgroup.zpowers (f g))
    exact ⟨g ^ k, map_zpow f g k⟩

/-- A generator of an infinite group has infinite order. -/
theorem orderOf_eq_zero_of_zpowers_eq_top {H : Type*} [Group H] [Infinite H] (h : H)
    (hh : Subgroup.zpowers h = ⊤) : orderOf h = 0 := by
  by_contra h0
  have hfin : IsOfFinOrder h := orderOf_ne_zero_iff.1 h0
  have : (Set.univ : Set H).Finite := by
    rw [← Subgroup.coe_top, ← hh]
    exact hfin.finite_zpowers
  exact Set.infinite_univ this

/-- `E : πₙ(Sⁿ) → πₙ₊₁(Sⁿ⁺¹)` is bijective (`n = q + 2`). -/
theorem sphereSuspensionHom_bijective_self (q : ℕ) :
    Function.Bijective (sphereSuspensionHom (q + 2) (q + 1)) := by
  have hE : sphereSuspensionHom (q + 2) (q + 1) (sphereFundamentalClass (q + 1)) =
      sphereFundamentalClass (q + 2) := by
    rw [sphereFundamentalClass_def, sphereFundamentalClass_def, ← sphereGenLoopClass_def,
      ← sphereGenLoopClass_def]
    exact sphereSuspensionHom_sphereGenLoopClass (q + 1)
  have : Infinite (π_ (q + 3) (Sph (q + 3)) (sphereNorthPole (q + 3))) :=
    Infinite.of_injective _ ((homotopyGroupSphereAddEquiv
      (EuclideanSpace.basisFun (Fin (q + 4)) ℝ) (sphereNorthPole (q + 3))).symm.injective.comp
        (fun a b h ↦ h) : Function.Injective fun z : ℤ ↦ Additive.toMul
          ((homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (q + 4)) ℝ)
            (sphereNorthPole (q + 3))).symm z))
  refine bijective_of_zpowers_eq_top _ (sphereFundamentalClass (q + 1))
    (zpowers_sphereFundamentalClass q) ?_ ?_
  · rw [hE]; exact zpowers_sphereFundamentalClass (q + 1)
  · rw [hE]; exact orderOf_eq_zero_of_zpowers_eq_top _ (zpowers_sphereFundamentalClass (q + 1))


/-- `π_k(Sⁿ) = 0` for `k < n`. -/
theorem subsingleton_homotopyGroup_sph {n k : ℕ} (hk : k < n) :
    Subsingleton (HomotopyGroup (Fin k) (Sph n) (sphereNorthPole n)) :=
  subsingleton_homotopyGroup_sphere_of_lt finrank_euclideanSpace_fin
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hk) _

/-- `π_k(ΩSⁿ⁺¹) = 0` for `k < n`. -/
theorem subsingleton_homotopyGroup_loop_sph {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Subsingleton (HomotopyGroup (Fin k) (Path (sphereNorthPole (n + 1)) (sphereNorthPole (n + 1)))
      (Path.refl _)) := by
  cases k with
  | zero =>
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1
      (pathConnectedSpace_loopSpace_sphere finrank_euclideanSpace_fin (by omega) _)
  | succ j =>
    exact (HomotopyGroup.pathLoopSpaceMulEquiv j).toEquiv.subsingleton_congr.2
      (subsingleton_homotopyGroup_sph (by omega))

/-- The meridian induces an isomorphism `Hₙ(Sⁿ; ℤ) ≅ Hₙ(ΩSⁿ⁺¹; ℤ)` (`n = q + 2`). -/
theorem isIso_hmap_meridian_self (q : ℕ) : IsIso (Hmap (q + 2) (sphereMeridian (q + 2))) := by
  have hμ := sphereMeridian_northPole (q + 2)
  have hmap : Function.Bijective
      (HomotopyGroup.map (N := Fin (q + 2)) (sphereMeridian (q + 2)) hμ) := by
    have h := sphereSuspensionHom_bijective_self q
    have heq : ⇑(sphereSuspensionHom (q + 2) (q + 1)) =
        (HomotopyGroup.pathLoopSpaceMulEquiv (q + 1)) ∘
          HomotopyGroup.map (sphereMeridian (q + 2)) hμ :=
      funext (sphereSuspensionHom_eq (q + 2) (q + 1))
    rw [heq] at h
    exact (Function.Bijective.of_comp_iff' (HomotopyGroup.pathLoopSpaceMulEquiv (q + 1)).bijective
      _).1 h
  let eX := HomotopyGroup.hurewiczAddEquiv (X := Sph (q + 2)) (x := sphereNorthPole (q + 2))
    (n := q) fun k hk ↦ subsingleton_homotopyGroup_sph hk
  let eΩ := HomotopyGroup.hurewiczAddEquiv
    (X := Path (sphereNorthPole (q + 2 + 1)) (sphereNorthPole (q + 2 + 1))) (x := Path.refl _)
    (n := q) fun k hk ↦ subsingleton_homotopyGroup_loop_sph (by omega) hk
  have hcomm : (Hmap (q + 2) (sphereMeridian (q + 2))).hom ∘ (fun a ↦ eX (Additive.ofMul a)) =
      (fun a ↦ eΩ (Additive.ofMul a)) ∘ HomotopyGroup.map (sphereMeridian (q + 2)) hμ :=
    funext fun a ↦ by
      simp only [Function.comp_apply, eX, eΩ, HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom]
      exact (HomotopyGroup.hurewiczIntHom_map (sphereMeridian (q + 2)) hμ a).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff _ (eX.bijective.comp Additive.ofMul.bijective)).1 ?_
  exact (show _ = _ from hcomm) ▸ (eΩ.bijective.comp Additive.ofMul.bijective).comp hmap


/-- The meridian is an isomorphism on `H_k(−; ℤ)` for `k ≤ 2n − 1` (`n = q + 2`). -/
theorem isIso_hmap_meridian (q : ℕ) {k : ℕ} (hk : k ≤ 2 * q + 3) :
    IsIso (Hmap k (sphereMeridian (q + 2))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : PathConnectedSpace (Path (sphereNorthPole (q + 2 + 1)) (sphereNorthPole (q + 2 + 1))) :=
      pathConnectedSpace_loopSpace_sphere finrank_euclideanSpace_fin (by omega) _
    have : PathConnectedSpace (Sph (q + 2)) := by
      have := simplyConnectedSpace_sph (n := q + 2) (by omega); infer_instance
    exact isIso_hmap_zero _
  by_cases hkn : k = q + 2
  · subst hkn; exact isIso_hmap_meridian_self q
  have hX := isZero_hobj_sph (n := q + 2) (k := k) (by omega) hkn
  have hY := isZero_hobj_loop (n := q + 2) (k := k) (by omega) fun ⟨c, hc⟩ ↦ by
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  exact ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

/-- **The meridian `Sⁿ → ΩSⁿ⁺¹` is `(2n − 1)`-connected** (`n = q + 2`). -/
theorem sphereMeridian_isNConnected (q : ℕ) :
    (sphereMeridian (q + 2)).IsNConnected (2 * q + 3) := by
  have := simplyConnectedSpace_sph (n := q + 2) (by omega)
  have := simplyConnectedSpace_loop_sph (n := q + 2) (by omega)
  refine (ContinuousMap.isNConnected_iff_singularHomologyMap_int _ (by omega)).2
    ⟨fun k hk ↦ (ConcreteCategory.isIso_iff_bijective _).1 (isIso_hmap_meridian q (by omega)),
      ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_hmap_meridian q le_rfl)).2⟩

end TopComb.Freudenthal
