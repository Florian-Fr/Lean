module

public import TopComb.AdditiveInvariant.PointedClassesLie.FreeOrbitSpheres
public import TopComb.AdditiveInvariant.ProjectiveInjectivity.WedgeClasses

/-!
# The classes of free complexes of finite type for topological groups

Let `G` be a locally compact group and `𝔄_G(1)` the class of the pointed `G`-complexes of finite
type which are free outside the base point. The statements of `ProjectiveInjectivity.FreeClass` on
suspensions, mapping cones and acyclic complexes hold for these groups; they contain the statements
for discrete groups.

* `IsFreeFiniteTypeGComplex.susp_lie`, `freeClass_susp_lie`: suspensions;
* `exists_freeClass_cone_lie`: mapping cones;
* `exists_freeClass_eq_lie`: every element of `K(𝔄_G(1))` is the class of one object;
* `freeClass_eq_zero_of_acyclic_lie`: acyclic complexes have the class `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval
open scoped Topology.Homotopy

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : PointedGSpace.{0} G}

variable [LocallyCompactSpace G]

/-- **Mapping cones**: for `f : X → Y` between objects of `𝔄_G(1)` the mapping cone has the homotopy
type of an object `C` of `𝔄_G(1)` with `k(C) = k(Y) - k(X)`. If the skeleton `X_{n-1}` is `X` and
`Y_n = Y`, then `C_n = C`. -/
theorem exists_freeClass_cone_lie [IsTopologicalGroup G] (hX : IsFreeFiniteTypeGComplex X)
    (hY : IsFreeFiniteTypeGComplex Y)
    (K : RelGCWComplex G (univ : Set X) {X.pt}) (KY : RelGCWComplex G (univ : Set Y) {Y.pt}) {n : ℕ}
    (hK : K.skeletonLT n = univ) (hKY : KY.skeletonLT (n + 1) = univ) (f : X ⟶ Y) :
    ∃ (C : PointedGSpace.{0} G) (hC : IsFreeFiniteTypeGComplex C), HomotopyEquivalent (cone f) C ∧
      freeClass hC = freeClass hY - freeClass hX ∧
        ∃ KC : RelGCWComplex G (univ : Set C) {C.pt}, KC.skeletonLT (n + 1) = univ := by
  have := hX.1.continuousSMul
  have := hY.1.continuousSMul
  obtain ⟨f', hf, hc⟩ := exists_cellular K KY f
  have hC : IsFreeFiniteTypeGComplex (cone f') := ⟨hX.1.cone hY.1 K KY hK hKY f' hc, fun x hx ↦
    orbitTypeOf_eq_iff.2 (stabilizer_cone f' hX.stabilizer hY.stabilizer x hx)⟩
  refine ⟨cone f', hC, homotopyEquivalent_cone_of_homotopic hf, ?_,
    PointedGSpace.coneComplex K KY hc, coneComplex_skeletonLT_succ_eq_univ hc hK hKY⟩
  have h := (ConeGroup.univ (IsFreeFiniteTypeGComplex (G := G))).k_sequence (X := ⟨X, hX⟩)
    (Y := ⟨Y, hY⟩) (Z := ⟨_, hC⟩) f' _ (isCofibrationSequence_coneIncl f')
  change freeClass hX - freeClass hY + freeClass hC = 0 at h
  rw [← sub_eq_zero, ← h]
  abel

/-- Suspensions of objects of `𝔄_G(1)` belong to `𝔄_G(1)`. -/
theorem IsFreeFiniteTypeGComplex.susp_lie (hX : IsFreeFiniteTypeGComplex X) :
    IsFreeFiniteTypeGComplex (coneSusp.obj X) :=
  ⟨hX.1.susp, fun x hx ↦ orbitTypeOf_eq_iff.2 (stabilizer_cone _ hX.stabilizer
    (fun _ hy ↦ absurd (Subsingleton.elim (α := point.{0} G) _ _) hy) x hx)⟩

/-- `k(ΣX) = -k(X)`. -/
theorem freeClass_susp_lie (hX : IsFreeFiniteTypeGComplex X) :
    freeClass hX.susp_lie = -freeClass hX := by
  have hp := isFreeFiniteTypeGComplex_of_subsingleton (point.{0} G)
  have h := (ConeGroup.univ (IsFreeFiniteTypeGComplex (G := G))).k_sequence (X := ⟨X, hX⟩)
    (Y := ⟨_, hp⟩) (Z := ⟨_, hX.susp_lie⟩) _ _
      (isCofibrationSequence_coneIncl (constHom X (point G)))
  change freeClass hX - freeClass hp + freeClass hX.susp_lie = 0 at h
  rw [freeClass_of_subsingleton hp, sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `k(Σ²X) = k(X)`. -/
theorem freeClass_susp_susp_lie (hX : IsFreeFiniteTypeGComplex X) :
    freeClass hX.susp_lie.susp_lie = freeClass hX := by
  rw [freeClass_susp_lie hX.susp_lie, freeClass_susp_lie hX, neg_neg]

/-- **Every element of `K(𝔄_G(1))` is the class of one object.** -/
theorem exists_freeClass_eq_lie [IsTopologicalGroup G]
    (x : ConeGroup (IsFreeFiniteTypeGComplex (G := G))) :
    ∃ (X : PointedGSpace.{0} G) (hX : IsFreeFiniteTypeGComplex X), freeClass hX = x := by
  have hs {X Y : PointedGSpace.{0} G} (hX : IsFreeFiniteTypeGComplex X)
      (hY : IsFreeFiniteTypeGComplex Y) :
      ∃ (Z : PointedGSpace.{0} G) (hZ : IsFreeFiniteTypeGComplex Z),
        freeClass hZ = freeClass hY - freeClass hX := by
    obtain ⟨K, m, hK⟩ := hX.1.exists_complex
    obtain ⟨KY, n, hKY⟩ := hY.1.exists_complex
    obtain ⟨C, hC, -, h, -⟩ := exists_freeClass_cone_lie hX hY K KY (n := max m n)
      (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left m n))))
      (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia)))) (constHom X Y)
    exact ⟨C, hC, h⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction a using FreeAbelianGroup.induction_on with
  | zero =>
    exact ⟨point G, isFreeFiniteTypeGComplex_of_subsingleton _, freeClass_of_subsingleton _⟩
  | of X => exact ⟨X.obj, X.property, rfl⟩
  | neg X h =>
    obtain ⟨X, hX, h⟩ := h
    exact ⟨_, hX.susp_lie, (freeClass_susp_lie hX).trans (congrArg Neg.neg h)⟩
  | add x y hx hy =>
    obtain ⟨X, hX, hx⟩ := hx
    obtain ⟨Y, hY, hy⟩ := hy
    obtain ⟨Z, hZ, h⟩ := hs hX.susp_lie hY
    refine ⟨Z, hZ, h.trans ?_⟩
    rw [freeClass_susp_lie hX, sub_neg_eq_add, add_comm, hx, hy]
    rfl

/-- The double suspension of an object of `𝔄_G(1)` is simply connected. -/
theorem IsFreeFiniteTypeGComplex.simplyConnected_lie [T1Space G] (hX : IsFreeFiniteTypeGComplex X) :
    SimplyConnectedSpace (coneSusp.obj (coneSusp.obj X)) :=
  have := (isSuspensionClass_isFiniteTypeGComplex.susp_susp hX.1).2 ⊥ isClosed_singleton
  (Cech.fixedPointsBotHomeomorph G _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The homology of the double suspension: `H̃_{q+2}(Σ²X) ≅ H̃_q(X)` as modules over the group
ring. -/
theorem nonempty_reducedHomology_susp_susp_lie [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) (q : ℕ) :
    Nonempty (reducedHomology (coneSusp.obj (coneSusp.obj X)) (q + 2) ≃ₗ[ℤ[G]]
      reducedHomology X q) := by
  obtain ⟨e₁⟩ := nonempty_reducedHomology_susp hX.1.isGComplex q
  obtain ⟨e₂⟩ := nonempty_reducedHomology_susp hX.susp_lie.1.isGComplex (q + 1)
  exact ⟨e₂ ≪≫ₗ e₁⟩

/-- The group `H̃_q(Σ²X)` vanishes if `H̃_p(X) = 0` for `p + 2 = q`. -/
theorem subsingleton_reducedHomology_susp_susp_lie [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) {q : ℕ}
    (h : ∀ p, p + 2 = q → Subsingleton (reducedHomology X p)) :
    Subsingleton (reducedHomology (coneSusp.obj (coneSusp.obj X)) q) := by
  rcases q with _ | _ | p
  · exact subsingleton_reducedHomology_susp_zero hX.susp_lie.1.isGComplex
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.susp_lie.1.isGComplex 0
    have := subsingleton_reducedHomology_susp_zero hX.1.isGComplex
    exact e.injective.subsingleton
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp_susp_lie hX p
    have := h p rfl
    exact e.injective.subsingleton

/-- **Acyclic complexes**: if all groups `H̃_q(X)` vanish, then `k(X) = 0`. -/
theorem freeClass_eq_zero_of_acyclic_lie [T1Space G] [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X)
    (h : ∀ q, Subsingleton (reducedHomology X q)) : freeClass hX = 0 := by
  have := hX.simplyConnected_lie
  obtain ⟨K, N, hN⟩ := hX.susp_lie.susp_lie.1.exists_complex
  have hz (q : ℕ) := subsingleton_reducedHomology_susp_susp_lie hX (q := q) fun p _ ↦ h p
  rw [← freeClass_susp_susp_lie hX, freeClass_congr hX.susp_lie.susp_lie
    (isFreeFiniteTypeGComplex_of_subsingleton (point.{0} G))
      (homotopyEquivalent_point_of_free K hN hX.susp_lie.susp_lie.stabilizer fun k x ↦
        subsingleton_homotopyGroup_of_reducedHomology (n := k + 1) (fun q _ ↦ hz q) k (by lia) x),
    freeClass_of_subsingleton]

end TopComb
