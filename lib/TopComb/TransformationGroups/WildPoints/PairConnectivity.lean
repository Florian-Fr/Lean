module

public import TopComb.GCW.Lifting
public import TopComb.TransformationGroups.SigmaHomology.Integral
public import TopComb.TransformationGroups.WildPoints.EndEngulfing
import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead

/-!
# Simply connected neighbourhoods of infinity

Let the space `V` with `H₂(V; ℤ) = 0` be the union of two open sets `X` and `P` such that `X` and
`X ∩ P` are simply connected. Then `H₂(X ∩ P) → H₂(X)` is surjective by the Mayer–Vietoris sequence,
and by the theorem of Hurewicz the pair `(X, X ∩ P)` is 2-connected
(`TopComb.newmanConnectivity_two_of_simplyConnected`). With
`TopComb.nonempty_homeomorph_euclideanSpace_of_ends` this gives the characterization of `ℝⁿ`:

* `TopComb.nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends`: a contractible `n`-manifold
  `V`, `n ≥ 5`, with neighbourhoods of infinity `P r ⊆ C r` such that `V - C s` and `P r - C s` are
  simply connected for `s < r` is homeomorphic to `ℝⁿ`.

The connectivity of pairs in the engulfing theorem is stated for round disks and membranes
(`DifferentialGeometry.Topology.Engulfing.DiskMembrane`), and it follows from the disk lifting
property of `n`-connected maps (`TopComb.HasDiskLifting`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology unitInterval TauCeti
open scoped ContinuousMap

namespace TopComb

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Engulfing

/-! ### Membranes -/

section Membrane

variable {X : Type*} [TopologicalSpace X]

/-- **Membranes from homotopies**: a homotopy relative to the boundary from `f : Dᵏ⁺¹ → X` to a map
into `U` gives a map of `Dᵏ⁺²` which is `f` on the lower and has values in `U` on the upper
hemisphere. -/
theorem nonempty_diskMembrane_of_homotopy {k : ℕ} {f : C(Disk (k + 1), X)} {U : Set X}
    (L : C(I × Disk (k + 1), X)) (h₀ : ∀ x, L (0, x) = f x) (h₁ : ∀ x, L (1, x) ∈ U)
    (hL : ∀ t, ∀ x ∈ diskSphere (k + 1), L (t, x) = f x) : Nonempty (DiskMembrane f U) := by
  -- the maps `f ∪ L_t` of the sphere, as a map of the sphere to paths in `X`
  obtain ⟨b, hb₀, hb₁⟩ := exists_sphere_map_of_disk_pair (M := C(I, X))
    ((⟨fun p => f p.1, by fun_prop⟩ : C(Disk (k + 1) × I, X)).curry)
    ((⟨fun p => L (p.2, p.1), by fun_prop⟩ : C(Disk (k + 1) × I, X)).curry)
    fun x hx => ContinuousMap.ext fun t => (hL t x hx).symm
  -- the projection of the sphere to the disk
  obtain ⟨π, hπ₀, hπ₁⟩ := exists_sphere_map_of_disk_pair (.id (Disk (k + 1)))
    (.id (Disk (k + 1))) fun _ _ => rfl
  have hcov (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) :
      y ∈ range (lowerHemisphere k) ∪ range (upperHemisphere k) :=
    (range_lowerHemisphere_union_range_upperHemisphere k).symm ▸ mem_univ y
  let b' (t : I) : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, X) :=
    ⟨fun y => b y t, by fun_prop⟩
  have hb' : b' 0 = f.comp π := by
    refine ContinuousMap.ext fun y => ?_
    rcases hcov y with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (DFunLike.congr_fun (hb₀ x) 0).trans (congrArg f (hπ₀ x)).symm
    · exact (DFunLike.congr_fun (hb₁ x) 0).trans ((h₀ x).trans (congrArg f (hπ₁ x)).symm)
  have : ContractibleSpace (Disk (k + 1)) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨c, hc⟩ : (b' 0).Nullhomotopic := by
    rw [hb', ← ContinuousMap.comp_id f, ContinuousMap.comp_assoc]
    exact ((id_nullhomotopic (Disk (k + 1))).comp_left π).comp_right f
  have hh : (b' 0).Homotopic (b' 1) :=
    ⟨⟨⟨fun p => b p.2 p.1, by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨F, hF⟩ := exists_disk_extension_of_nullhomotopic (b' 1) ⟨c, hh.symm.trans hc⟩
  refine ⟨⟨F, fun x => ?_, fun x => ?_⟩⟩
  · exact (hF ⟨sphereToDisk (k + 2) (lowerHemisphere k x), (lowerHemisphere k x).2⟩).trans
      (DFunLike.congr_fun (hb₀ x) 1)
  · have h := (hF ⟨sphereToDisk (k + 2) (upperHemisphere k x), (upperHemisphere k x).2⟩).trans
      (DFunLike.congr_fun (hb₁ x) 1)
    exact h.symm ▸ h₁ x

/-- The round disk is homeomorphic to the cube, by a homeomorphism that preserves the boundary. -/
theorem exists_homeomorph_disk_cubeDisk (q : ℕ) : ∃ d : Disk (q + 1) ≃ₜ CubeDisk (q + 1),
    ∀ x, x ∈ diskSphere (q + 1) ↔ d x ∈ CubeDisk.boundary (q + 1) := by
  let e : EuclideanSpace ℝ (Fin (q + 1)) ≃L[ℝ] (Fin (q + 1) → ℝ) := EuclideanSpace.equiv _ ℝ
  let C : Set (EuclideanSpace ℝ (Fin (q + 1))) := e ⁻¹' closedBall 0 1
  have hi : interior C = e ⁻¹' ball 0 1 := by
    rw [← interior_closedBall _ one_ne_zero]
    exact (e.toHomeomorph.preimage_interior _).symm
  obtain ⟨d, hd⟩ := exists_disk_homeomorph_convex_body (C := C)
    (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    ((convex_closedBall _ _).linear_preimage e.toLinearEquiv.toLinearMap)
    ⟨0, by rw [hi]; simp⟩
  refine ⟨d.trans (e.toHomeomorph.subtype fun _ => Iff.rfl), fun x => ?_⟩
  have h : frontier C = e ⁻¹' sphere 0 1 := by
    rw [← frontier_closedBall _ one_ne_zero]
    exact (e.toHomeomorph.preimage_frontier _).symm
  rw [hd, h, mem_preimage, mem_sphere_zero_iff_norm]
  rfl

/-- **Connectivity of pairs from connectivity of the inclusion**: if the inclusion `U → X` is
`p`-connected, then the pair `(X, U)` is `p`-connected in the form used in the engulfing theorem. -/
theorem newmanConnectivity_of_isNConnected {U : Set X} (hne : U.Nonempty) {p : ℕ}
    (h : (ContinuousMap.subtypeVal U).IsNConnected p) : NewmanConnectivity X U p := by
  refine ⟨hne, fun x => ?_, fun k hk f hf => ?_⟩
  · obtain ⟨y, hy⟩ := h.exists_joined x
    exact ⟨y, y.2, hy.symm⟩
  · obtain ⟨d, hd⟩ := exists_homeomorph_disk_cubeDisk k
    have hd' (x : CubeDisk.boundary (k + 1)) : d.symm x ∈ diskSphere (k + 1) :=
      (hd _).2 (by rw [d.apply_symm_apply]; exact x.2)
    obtain ⟨a', -, L, hL₀, hL₁, hL⟩ := h.hasDiskLifting hk
      ⟨fun x : CubeDisk.boundary (k + 1) => ⟨f (d.symm x), hf _ (hd' x)⟩, by fun_prop⟩
      (f.comp ⟨d.symm, d.symm.continuous⟩) fun _ => rfl
    refine nonempty_diskMembrane_of_homotopy ⟨fun p => L (p.1, d p.2), by fun_prop⟩
      (fun x => ?_) (fun x => ?_) fun t x hx => ?_
    · exact (hL₀ _).trans (congrArg f (d.symm_apply_apply x))
    · exact (hL₁ (d x)).symm ▸ (a' (d x)).2
    · exact (hL t ⟨d x, (hd x).1 hx⟩).trans (congrArg f (d.symm_apply_apply x))

end Membrane

/-! ### The theorem of Hurewicz -/

/-- The first homology group of a simply connected space is zero. -/
theorem subsingleton_integralHomology_one (X : Type) [TopologicalSpace X]
    [SimplyConnectedSpace X] : Subsingleton (IntegralHomology 1 X) :=
  ModuleCat.subsingleton_of_isZero
    ((TopologicalSpace.isNConnected_one_iff_simplyConnectedSpace.2 ‹_›).isZero_singularHomology
      ℤ le_rfl le_rfl)

/-- **2-connected pairs by the theorem of Hurewicz**: let `V` with `H₂(V; ℤ) = 0` be the union of
the open sets `X` and `P`, and let `X` and `X ∩ P` be simply connected. Then the pair `(X, X ∩ P)`
is 2-connected. -/
theorem newmanConnectivity_two_of_simplyConnected {V : Type} [TopologicalSpace V]
    (hV : Subsingleton (IntegralHomology 2 V)) {X P : Set V} (hX : IsOpen X) (hP : IsOpen P)
    (hXP : X ∪ P = univ) [SimplyConnectedSpace X] [SimplyConnectedSpace (X ∩ P : Set V)] :
    NewmanConnectivity X (Subtype.val ⁻¹' P) 2 := by
  let e : (X ∩ P : Set V) ≃ₜ (Subtype.val ⁻¹' P : Set X) :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : SimplyConnectedSpace (Subtype.val ⁻¹' P : Set X) :=
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x₀⟩ : Nonempty (Subtype.val ⁻¹' P : Set X) := inferInstance
  refine newmanConnectivity_of_isNConnected ⟨_, x₀.2⟩
    ((ContinuousMap.isNConnected_iff_singularHomologyMap_int _ le_rfl).2 ⟨fun k hk => ?_, ?_⟩)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact IntegralHomology.bijective_push_zero (ContinuousMap.subtypeVal _)
    · have h₁ := subsingleton_integralHomology_one X
      have h₂ := subsingleton_integralHomology_one (Subtype.val ⁻¹' P : Set X)
      exact ⟨fun _ _ _ => h₂.elim _ _, fun y => ⟨0, h₁.elim _ _⟩⟩
  · intro (x : IntegralHomology 2 X)
    obtain ⟨a, ha, -⟩ := (IntegralHomology.push_eq_push_iff_of_cover hX hP hXP 2 x 0).1
      (Subsingleton.elim _ _)
    let e' : C((X ∩ P : Set V), (Subtype.val ⁻¹' P : Set X)) := ⟨e, e.continuous⟩
    refine ⟨IntegralHomology.push 2 e' a, Eq.trans ?_ ha⟩
    have h := IntegralHomology.push_comp 2 (.subtypeVal (Subtype.val ⁻¹' P : Set X)) e' a
    exact h.symm

/-- **Contractible manifolds simply connected at infinity are Euclidean spaces.** Let `V` be a
contractible `n`-manifold, `n ≥ 5`, with neighbourhoods of infinity `P r ⊆ C r`, `0 < r < r₀`, such
that `V - C s` and `P r - C s` are simply connected for `s < r`. Then `V` is homeomorphic to `ℝⁿ`.
For topological manifolds that are simply connected at infinity this is due to L. C. Siebenmann,
*On detecting Euclidean space homotopically among topological manifolds*, Invent. Math. 6
(1968). -/
theorem nonempty_homeomorph_euclideanSpace_of_simplyConnected_ends {V : Type} [TopologicalSpace V]
    [T2Space V] [SecondCountableTopology V] [ContractibleSpace V] {n : ℕ} (hn : 5 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) V] {P C : ℝ → Set V} {r₀ : ℝ}
    (hP : IsEndFamily P C r₀)
    (h₁ : ∀ s ∈ Ioo 0 r₀, SimplyConnectedSpace ((C s)ᶜ : Set V))
    (h₂ : ∀ s r, 0 < s → s < r → r < r₀ →
      SimplyConnectedSpace ((C s)ᶜ ∩ P r : Set V)) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ V) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) V
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have hV : Subsingleton (IntegralHomology 2 V) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit V
    refine (IntegralHomology.equivOfHomotopyEquiv 2 e).toEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩
    have h (z : IntegralHomology 2 Unit) : z = 0 :=
      (IntegralHomology.push_id 2 z).symm.trans (IntegralHomology.push_const two_ne_zero () z)
    rw [h a, h b]
  refine nonempty_homeomorph_euclideanSpace_of_ends hn hP fun s r hs hsr hr => ?_
  have := h₁ s ⟨hs, hsr.trans hr⟩
  have := h₂ s r hs hsr hr
  refine newmanConnectivity_two_of_simplyConnected hV
    (hP.isClosed s ⟨hs, hsr.trans hr⟩).isOpen_compl
    (hP.isOpen r ⟨hs.trans hsr, hr⟩) (eq_univ_of_forall fun x => ?_)
  by_cases hx : x ∈ C s
  exacts [.inr (hP.subset_of_lt s r hs hsr hr hx), .inl hx]

end TopComb
