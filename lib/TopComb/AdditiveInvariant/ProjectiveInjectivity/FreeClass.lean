module

public import TopComb.AdditiveInvariant.PointedClasses.SuspensionClass
public import TopComb.AdditiveInvariant.ProjectiveInjectivity.ConeExtension
public import TopComb.Cech.ProductFiberOrbits
public import TopComb.Cohomology.OpenCodimOne
public import TopComb.GCW.FreeExtension

/-!
# The universal additive invariant of free complexes of finite type

Let `G` be a discrete group and `𝔄_G(1)` the class of the pointed `G`-complexes of finite type which
are free away from the base point (`IsFreeFiniteTypeGComplex`). This file has general properties of
the class `k(X) ∈ K(𝔄_G(1))` (`freeClass`).

* `IsFreeFiniteTypeGComplex.susp`, `freeClass_susp`: suspensions, `k(ΣX) = -k(X)`.
* `exists_freeClass_cone`: for `f : X → Y` the mapping cone has the homotopy type of an object `C`
  of `𝔄_G(1)` with `k(C) = k(Y) - k(X)`; if `dim X < n` and `dim Y ≤ n`, then `dim C ≤ n`.
* `exists_freeClass_eq`: every element of `K(𝔄_G(1))` is the class of one object.
* `PointedGSpace.subsingleton_homotopyGroup_of_reducedHomology`: the theorem of Hurewicz for the
  reduced homology modules.
* `freeClass_eq_zero_of_acyclic`: if all groups `H̃_q(X)` vanish, then `k(X) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory unitInterval
open scoped Topology.Homotopy

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

namespace PointedGSpace

variable {X Y : PointedGSpace.{0} G}

/-! ### The dimension of a mapping cone -/

/-- If `dim X < n` and `dim Y ≤ n`, then the mapping cone of a cellular map `X → Y` has dimension
at most `n`. -/
theorem coneComplex_skeletonLT_succ_eq_univ [ContinuousSMul G X]
    {K : RelGCWComplex G (univ : Set X) {X.pt}}
    {KY : RelGCWComplex G (univ : Set Y) {Y.pt}} {f : X ⟶ Y} (hf : IsCellular K KY f) {n : ℕ}
    (hK : K.skeletonLT n = univ) (hY : KY.skeletonLT (n + 1) = univ) :
    (coneComplex K KY hf).skeletonLT (n + 1) = univ :=
  AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ (n := n + 1)
    (ConeCylinder.isEquivariantGluing (map f) X.smul_pt)
    (ConeCylinder.continuous_glue K.isClosed_base (map f)) (coneCylinderCells K)
    (coneCylinderCells_mem hf) (eq_univ_of_forall fun _ ↦ .inr (hK.symm.subset (mem_univ _))) hY

/-! ### Weakly contractible free complexes -/

/-- **The theorem of Hurewicz**: if `X` is simply connected and `H̃_q(X) = 0` for `q < n`, then the
homotopy groups of `X` vanish in the degrees less than `n`. -/
theorem subsingleton_homotopyGroup_of_reducedHomology [ContinuousSMul G X] [SimplyConnectedSpace X]
    {n : ℕ} (h : ∀ q < n, Subsingleton (reducedHomology X q)) (k : ℕ) (hk : k < n) (x : X) :
    Subsingleton (HomotopyGroup (Fin k) X x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · exact CodimOne.subsingleton_homotopyGroup_of_le_one x (by lia)
    · exact CodimOne.subsingleton_homotopyGroup_of_le_one x (by lia)
    · have := h (m + 2) hk
      have h₁ := (absoluteEquiv X (m + 1)).symm.injective.subsingleton
      have h₂ := (HomotopyGroup.hurewiczAddEquiv (n := m) (x := x)
        fun j hj ↦ ih j hj (hj.trans hk)).injective.subsingleton
      exact Additive.ofMul.injective.subsingleton

/-- **The equivariant theorem of Whitehead** for the map to the point: a finite-dimensional free
pointed `G`-complex with trivial homotopy groups is pointed `G`-homotopy equivalent to the point. -/
theorem homotopyEquivalent_point_of_free [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) {N : ℕ} (hN : K.skeletonLT N = univ)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥)
    (hX : ∀ k, ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) :
    HomotopyEquivalent X (point G) := by
  classical
  have : ContinuousSMul G (ConeCylinder X) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  have : Nonempty X := ⟨X.pt⟩
  let κ (p : ConeCylinder X) : X := if p.2 = 1 then p.1 else X.pt
  have hκ : ContinuousOn κ (ConeCylinder.ends X.pt) :=
    continuousOn_iff_continuous_domRestrict.2
      (ConeCylinder.continuous_glue K.isClosed_base (map (𝟙 X)))
  obtain ⟨L, hL, hLG, hLκ⟩ := (coneCylinderComplex K).exists_extend_of_free (m := N)
    (fun p _ hp ↦ by
      rw [← hfree p.1 fun h ↦ hp (.inl h)]
      ext g
      exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩)
    (eq_univ_of_forall fun p ↦ .inr (hN.symm.subset (mem_univ _))) (fun k _ y ↦ hX k y) κ hκ
    (fun g p _ ↦ by
      change (if p.2 = 1 then g • p.1 else X.pt) = g • (if p.2 = 1 then p.1 else X.pt)
      split_ifs
      · rfl
      · exact (X.smul_pt g).symm)
  have hLc : Continuous L := continuousOn_univ.1 hL
  refine ⟨constHom X (point G), constHom (point G) X, ⟨⟨⟨⟨fun p ↦ L (p.2, p.1), ?_⟩, fun x ↦ ?_,
    fun x ↦ ?_⟩, fun t g x ↦ hLG g (x, t) (mem_univ _)⟩, fun t ↦ ?_⟩, .of_eq (hom_ext_apply
      fun _ ↦ Subsingleton.elim (α := point G) _ _)⟩
  · exact hLc.comp (continuous_snd.prodMk continuous_fst)
  · exact (hLκ (x, 0) (.inr (.inl rfl))).trans (ite_eq_right (by simp))
  · exact (hLκ (x, 1) (.inr (.inr rfl))).trans (ite_eq_left rfl)
  · exact (hLκ (X.pt, t) (.inl rfl)).trans (ite_self _)

end PointedGSpace

variable {X Y : PointedGSpace.{0} G}

/-! ### Properties of the class -/

theorem IsFreeFiniteTypeGComplex.stabilizer (hX : IsFreeFiniteTypeGComplex X) (x : X)
    (hx : x ≠ X.pt) : MulAction.stabilizer G x = ⊥ :=
  stabilizer_eq_bot_of_orbitTypeOf (hX.2 x hx)

theorem isFreeFiniteTypeGComplex_of_subsingleton (X : PointedGSpace.{0} G) [Subsingleton X] :
    IsFreeFiniteTypeGComplex X :=
  ⟨isFiniteTypeGComplex_of_subsingleton X, fun _ hx ↦ absurd (Subsingleton.elim (α := X) _ _) hx⟩

/-- **The class `k(X)`** of an object `X` of `𝔄_G(1)` in the universal group `K(𝔄_G(1))`. -/
def freeClass (hX : IsFreeFiniteTypeGComplex X) :
    ConeGroup (IsFreeFiniteTypeGComplex (G := G)) :=
  (ConeGroup.univ _).k ⟨X, hX⟩

theorem freeClass_congr (hX : IsFreeFiniteTypeGComplex X) (hY : IsFreeFiniteTypeGComplex Y)
    (h : HomotopyEquivalent X Y) : freeClass hX = freeClass hY :=
  (ConeGroup.univ _).k_congr (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) h

theorem freeClass_of_subsingleton (hX : IsFreeFiniteTypeGComplex X) [Subsingleton X] :
    freeClass hX = 0 :=
  (ConeGroup.univ _).k_of_subsingleton ⟨X, hX⟩

/-- The suspension of a complex of dimension at most `n` has dimension at most `n + 1`. -/
theorem exists_complex_susp [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) {X.pt}) {n : ℕ}
    (hK : K.skeletonLT n = univ) :
    ∃ K' : RelGCWComplex G (univ : Set (coneSusp.obj X)) {(coneSusp.obj X).pt},
      K'.skeletonLT (n + 1) = univ := by
  obtain ⟨KY, m, hKY⟩ := (isFiniteTypeGComplex_of_subsingleton (point.{0} G)).exists_complex
  have hc : IsCellular K KY (constHom X (point G)) := fun n _ _ ↦
    KY.base_subset_skeletonLT n rfl
  refine ⟨coneComplex K KY hc, coneComplex_skeletonLT_succ_eq_univ hc hK ?_⟩
  exact eq_univ_of_forall fun y ↦ KY.base_subset_skeletonLT _ (Subsingleton.elim (α := point G) _ _)

variable [DiscreteTopology G]

/-- **Mapping cones**: for `f : X → Y` between objects of `𝔄_G(1)` the mapping cone has the homotopy
type of an object `C` of `𝔄_G(1)` with `k(C) = k(Y) - k(X)`. If the skeleton `X_{n-1}` is `X` and
`Y_n = Y`, then `C_n = C`. -/
theorem exists_freeClass_cone (hX : IsFreeFiniteTypeGComplex X) (hY : IsFreeFiniteTypeGComplex Y)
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
  refine ⟨cone f', hC, homotopyEquivalent_cone_of_homotopic hf, ?_, coneComplex K KY hc,
    coneComplex_skeletonLT_succ_eq_univ hc hK hKY⟩
  have h := (ConeGroup.univ (IsFreeFiniteTypeGComplex (G := G))).k_sequence (X := ⟨X, hX⟩)
    (Y := ⟨Y, hY⟩) (Z := ⟨_, hC⟩) f' _ (isCofibrationSequence_coneIncl f')
  change freeClass hX - freeClass hY + freeClass hC = 0 at h
  rw [← sub_eq_zero, ← h]
  abel

theorem IsFreeFiniteTypeGComplex.susp (hX : IsFreeFiniteTypeGComplex X) :
    IsFreeFiniteTypeGComplex (coneSusp.obj X) :=
  ⟨hX.1.susp, fun x hx ↦ orbitTypeOf_eq_iff.2 (stabilizer_cone _ hX.stabilizer
    (fun _ hy ↦ absurd (Subsingleton.elim (α := point.{0} G) _ _) hy) x hx)⟩

/-- `k(ΣX) = -k(X)`. -/
theorem freeClass_susp (hX : IsFreeFiniteTypeGComplex X) : freeClass hX.susp = -freeClass hX := by
  have hp := isFreeFiniteTypeGComplex_of_subsingleton (point.{0} G)
  have h := (ConeGroup.univ (IsFreeFiniteTypeGComplex (G := G))).k_sequence (X := ⟨X, hX⟩)
    (Y := ⟨_, hp⟩) (Z := ⟨_, hX.susp⟩) _ _ (isCofibrationSequence_coneIncl (constHom X (point G)))
  change freeClass hX - freeClass hp + freeClass hX.susp = 0 at h
  rw [freeClass_of_subsingleton hp, sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `k(Σ²X) = k(X)`. -/
theorem freeClass_susp_susp (hX : IsFreeFiniteTypeGComplex X) :
    freeClass hX.susp.susp = freeClass hX := by
  rw [freeClass_susp hX.susp, freeClass_susp hX, neg_neg]

/-- **Every element of `K(𝔄_G(1))` is the class of one object.** -/
theorem exists_freeClass_eq (x : ConeGroup (IsFreeFiniteTypeGComplex (G := G))) :
    ∃ (X : PointedGSpace.{0} G) (hX : IsFreeFiniteTypeGComplex X), freeClass hX = x := by
  have hs {X Y : PointedGSpace.{0} G} (hX : IsFreeFiniteTypeGComplex X)
      (hY : IsFreeFiniteTypeGComplex Y) :
      ∃ (Z : PointedGSpace.{0} G) (hZ : IsFreeFiniteTypeGComplex Z),
        freeClass hZ = freeClass hY - freeClass hX := by
    obtain ⟨K, m, hK⟩ := hX.1.exists_complex
    obtain ⟨KY, n, hKY⟩ := hY.1.exists_complex
    obtain ⟨C, hC, -, h, -⟩ := exists_freeClass_cone hX hY K KY (n := max m n)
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
    exact ⟨_, hX.susp, (freeClass_susp hX).trans (congrArg Neg.neg h)⟩
  | add x y hx hy =>
    obtain ⟨X, hX, hx⟩ := hx
    obtain ⟨Y, hY, hy⟩ := hy
    obtain ⟨Z, hZ, h⟩ := hs hX.susp hY
    refine ⟨Z, hZ, h.trans ?_⟩
    rw [freeClass_susp hX, sub_neg_eq_add, add_comm, hx, hy]
    rfl

/-- The double suspension of an object of `𝔄_G(1)` is simply connected. -/
theorem IsFreeFiniteTypeGComplex.simplyConnected (hX : IsFreeFiniteTypeGComplex X) :
    SimplyConnectedSpace (coneSusp.obj (coneSusp.obj X)) :=
  have := (isSuspensionClass_isFiniteTypeGComplex.susp_susp hX.1).2 ⊥ (isClosed_discrete _)
  (Cech.fixedPointsBotHomeomorph G _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The homology of the double suspension: `H̃_{q+2}(Σ²X) ≅ H̃_q(X)` as modules over the group
ring. -/
theorem nonempty_reducedHomology_susp_susp [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X)
    (q : ℕ) : Nonempty (reducedHomology (coneSusp.obj (coneSusp.obj X)) (q + 2) ≃ₗ[ℤ[G]]
      reducedHomology X q) := by
  obtain ⟨e₁⟩ := nonempty_reducedHomology_susp hX.1.isGComplex q
  obtain ⟨e₂⟩ := nonempty_reducedHomology_susp hX.susp.1.isGComplex (q + 1)
  exact ⟨e₂ ≪≫ₗ e₁⟩

theorem subsingleton_reducedHomology_susp_susp [ContinuousSMul G X]
    (hX : IsFreeFiniteTypeGComplex X) {q : ℕ}
    (h : ∀ p, p + 2 = q → Subsingleton (reducedHomology X p)) :
    Subsingleton (reducedHomology (coneSusp.obj (coneSusp.obj X)) q) := by
  rcases q with _ | _ | p
  · exact subsingleton_reducedHomology_susp_zero hX.susp.1.isGComplex
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.susp.1.isGComplex 0
    have := subsingleton_reducedHomology_susp_zero hX.1.isGComplex
    exact e.injective.subsingleton
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp_susp hX p
    have := h p rfl
    exact e.injective.subsingleton

/-- **Acyclic complexes**: if all groups `H̃_q(X)` vanish, then `k(X) = 0`. -/
theorem freeClass_eq_zero_of_acyclic [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X)
    (h : ∀ q, Subsingleton (reducedHomology X q)) : freeClass hX = 0 := by
  have := hX.simplyConnected
  obtain ⟨K, N, hN⟩ := hX.susp.susp.1.exists_complex
  have hz (q : ℕ) := subsingleton_reducedHomology_susp_susp hX (q := q) fun p _ ↦ h p
  rw [← freeClass_susp_susp hX, freeClass_congr hX.susp.susp
    (isFreeFiniteTypeGComplex_of_subsingleton (point.{0} G))
      (homotopyEquivalent_point_of_free K hN hX.susp.susp.stabilizer fun k x ↦
        subsingleton_homotopyGroup_of_reducedHomology (n := k + 1) (fun q _ ↦ hz q) k (by lia) x),
    freeClass_of_subsingleton]

end TopComb
