import SphericalRips.RipsAttHomPair
import SphericalRips.RipsMonoFrame

/-!
# The low-degree homology of an abstract attachment to `Q_d` (`prop:Yhom`)

Let `Y` be obtained from a closed subspace `Q ≅ Q_d` by attaching the rank-two disk bundle
`D = G ×_H P` along its boundary circle bundle `S` (`SphericalRips.AttHom.IsAttachment`, with
`finrank F = 2`). This module computes `H₁(Y)` and `H₂(Y)` from the long exact sequence of
`(Y, Q)` (module `RipsAttHomPair`) and the homology of `Q_d` (`lem:Qhom`, library), as in the
proof of `prop:Yhom`.

Scope. `prop:Yhom` is proved here for such an abstract attachment `Y`, not for the space
`Y_d = Q_d ∪_f D_*` of the manuscript: `Y_d` and its attaching map `f` are constructed only in
later modules, and the attachment (`IsAttachment`), the identification `eQ : Q ≃ₜ Q_d`, the
pentagon loop hypothesis `PentagonLoop` (`d = 3`) and the orientation hypotheses `hor` (`d = 3`)
and `hnor` (`d = 4`, `d ≥ 7`) are hypotheses here. The geometric content of `lem:monodromy` (the
attaching map on a fibre boundary has three-cycle frame monodromy) is the hypothesis
`PentagonLoop`; here only its combinatorial core is proved (`pentagon_transport`, module
`RipsMonoFrame`; `pentLoop`, module `RipsMonoLoop`). The orientation character of `G⁺` on the
pentagon (module `RipsMonoOrient`) and the relative homology `H₂(Y, Q)` (modules `RipsAttHom*`)
are proved separately and are not combined here: the fibre representation `ρ` is arbitrary and
is not identified with `pentPlus`. The cases `d = 5, 6` (`H₂ ≅ ℤ/2`) are covered in the modules
`RipsTorus*`, for the same abstract attachment under the further hypotheses `ApexTorus` (or
`PentagonLoop` and the apex data, module `RipsTorusLoop`) and `hnor`. For the concrete `Y_d` these
hypotheses are discharged: its frame data are `Yd.pentagonFrameData` (module `RipsYdHom`), the
orientation hypotheses are proved in module `RipsAttachCrit`, and `prop:Yhom` for `Y_d` is
`Yd.secondModelHomology_Yd_uncond`.

In this setting:

* `pathConnectedSpace_attach`: `Y` is path-connected.
* `isZero_attach_one_of_forall`: if the boundary `∂[fibre] ∈ H₁(Q)` of the fibre class generates
  `H₁(Q)`, then `H₁(Y) = 0`; `isZero_attach_one_of_isZero`: the same when `H₁(Q) = 0`.
* `attach_π_injective`, `attach_π_surjective`: `H₂(Y) → H₂(Y, Q)` is injective when `H₂(Q) = 0`,
  and surjective when `H₁(Q) = 0`.

For `Q ≅ Q_d` (`eQ : Q ≃ₜ Q_d`):

* `d ≥ 4`: `H₁(Y) = 0` and `H₂(Y) → H₂(Y, Q)` is onto (`isZero_attach_one_of_four_le`,
  `attach_π_surjective_of_four_le`); for `d = 4` and `d ≥ 7` and non-orientable fibres (`hnor`)
  it is an isomorphism onto `H₂(Y, Q) ≅ ℤ/2`, so `H₂(Y) ≅ ℤ/2` (`attachHTwoEquivZModTwo`).
* `d = 3`, under the **pentagon loop hypothesis** `PentagonLoop`: some loop in the boundary
  circle of the fibre over `1` is carried by the attaching map to a loop in `Q₃` with
  three-cycle frame monodromy (the geometric content of `lem:monodromy`, assumed here; proved for
  `Y_d` as `Yd.pentagonLoop_Yd`, module `RipsYdHom`). Then the
  boundary of the fibre class generates `H₁(Q₃) ≅ ℤ/3` and has order three
  (`exists_zsmul_fibreBdry`, `zsmul_fibreBdry_eq_zero_iff`), `H₁(Y) = 0`
  (`isZero_attach_one_of_pentagonLoop`), and for orientable fibres (`hor`) `H₂(Y) ≅ ℤ` with image
  `3ℤ` in `H₂(Y, Q) ≅ ℤ` (`exists_attachHTwoEquivInt`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti TauCeti.HurewiczOne Topology Set
open TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
open SphericalRips.AttHom

namespace SphericalRips.Mono

/-- Integral singular homology of a space. -/
abbrev Hs (X : TopCat.{0}) (m : ℕ) : ModuleCat.{0} ℤ := ((singularChains ℤ).obj X).homology m

/-- A homeomorphism induces an additive isomorphism on singular homology. -/
def homologyAddEquivOfHomeo {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') (m : ℕ) : Hs (TopCat.of X) m ≃+ Hs (TopCat.of X') m :=
  ((singularChains ℤ ⋙ HomologicalComplex.homologyFunctor _ _ m).mapIso
    (TopCat.isoOfHomeo e)).toLinearEquiv.toAddEquiv

theorem homologyAddEquivOfHomeo_apply {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (e : X ≃ₜ X') (m : ℕ) (x : Hs (TopCat.of X) m) :
    homologyAddEquivOfHomeo e m x = ContinuousMap.singularHomologyMap ℤ m ⟨e, e.continuous⟩ x :=
  rfl

/-! ### Elements of a group of order three -/

/-- In a group isomorphic to `ℤ/3`, a nonzero element generates. -/
theorem exists_zsmul_of_addEquiv_zmod_three {A : Type*} [AddCommGroup A] (e : A ≃+ ZMod 3)
    {a : A} (ha : a ≠ 0) (x : A) : ∃ k : ℤ, x = k • a := by
  have hne : e a ≠ 0 := by rw [map_ne_zero_iff _ e.injective]; exact ha
  have key : ∀ y z : ZMod 3, z ≠ 0 → ∃ k : Fin 3, y = (k : ℕ) • z := by decide
  obtain ⟨k, hk⟩ := key (e x) _ hne
  exact ⟨(k : ℕ), e.injective (by rw [map_zsmul, hk, natCast_zsmul])⟩

/-- In a group isomorphic to `ℤ/3`, a nonzero element has order three. -/
theorem zsmul_eq_zero_iff_of_addEquiv_zmod_three {A : Type*} [AddCommGroup A] (e : A ≃+ ZMod 3)
    {a : A} (ha : a ≠ 0) (k : ℤ) : k • a = 0 ↔ (3 : ℤ) ∣ k := by
  have hne : e a ≠ 0 := by rw [map_ne_zero_iff _ e.injective]; exact ha
  have h3 : ((3 : ℕ) : ℤ) ∣ k ↔ ((k : ZMod 3) = 0) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).symm
  rw [← map_eq_zero_iff _ e.injective, map_zsmul, zsmul_eq_mul,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, h3]
  generalize e a = z at hne
  generalize (k : ZMod 3) = w
  revert w z; decide

variable {G : Type} [Group G] (H : Subgroup G) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
  [TopologicalSpace G] (hμ : IsDiskGauge μ)

/-! ### Path-connectedness -/

section Connected

variable {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  (hA : IsAttachment (attSphere H ρ hρ) Q Φ)

omit [TopologicalSpace G] in
include hμ in
/-- The boundary sphere of the disk of a nonzero space is nonempty. -/
theorem nonempty_sphereIn [Nontrivial F] : (sphereIn μ).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h1 := hμ.radial_eq_one hv
  exact ⟨⟨(μ v)⁻¹ • v, le_of_eq h1⟩, h1⟩

omit [TopologicalSpace G] in
include hμ in
theorem nonempty_attSphere [Nontrivial F] [Nonempty G] : (attSphere H ρ hρ).Nonempty := by
  obtain ⟨v, hv⟩ := nonempty_sphereIn hμ
  exact ⟨attMk H ρ hρ ((Classical.arbitrary G, v) : G × Disk μ), hv⟩

include hμ hA in
/-- **`Y` is path-connected** when `Q` and `G` are and the fibre is nonzero. -/
theorem pathConnectedSpace_attach [Nontrivial F] [PathConnectedSpace G]
    [PathConnectedSpace Q] : PathConnectedSpace Y := by
  have : PathConnectedSpace (Disk μ) := by
    have := contractibleSpace_disk hμ; infer_instance
  have : PathConnectedSpace (AttTot H ρ hρ) := inferInstanceAs (PathConnectedSpace (G × Disk μ))
  have : PathConnectedSpace (AttDisk H ρ hρ) :=
    (isQuotientMap_quotient_mk').surjective.pathConnectedSpace continuous_quotient_mk'
  obtain ⟨s, hs⟩ := nonempty_attSphere H ρ hρ hμ
  have hΦ : Continuous Φ := Φ.hom.continuous
  let q₀ : Q := ⟨Φ s, hA.mapsTo hs⟩
  have hQ : ∀ q : Q, Joined (q : Y) (q₀ : Y) := fun q =>
    (PathConnectedSpace.joined q q₀).map continuous_subtype_val
  have hY : ∀ y : Y, Joined y (q₀ : Y) := by
    intro y
    by_cases hy : y ∈ Q
    · exact hQ ⟨y, hy⟩
    · obtain ⟨x, rfl⟩ := hA.cover y hy
      exact ((PathConnectedSpace.joined x s).map hΦ).trans (Joined.refl _)
  have : Nonempty Y := ⟨(q₀ : Y)⟩
  exact ⟨inferInstance, fun y y' => (hY y).trans (hY y').symm⟩

end Connected

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [FiniteDimensional ℝ F] [PathConnectedSpace G]
  {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  (hA : IsAttachment (attSphere H ρ hρ) Q Φ) (hF : 1 + 1 = finrank ℝ F)

/-! ### The long exact sequence in degrees one and two -/

/-- The boundary `∂[fibre] ∈ H₁(Q)` of the fibre class of `H₂(Y, Q)`. -/
def fibreBdry : Hs (TopCat.of Q) 1 :=
  (TopPair.ofSubset Q).singularHomologyδ Rz (finrank ℝ F) 1 hF (attachFibreClass H ρ hρ hμ hA)

/-- The map `Hₘ(Q) → Hₘ(Y)` induced by the inclusion. -/
abbrev subMap (m : ℕ) : Hs (TopCat.of Q) m →ₗ[ℤ] Hs Y m :=
  (SSet.homologyMap (_root_.TopCat.toSSet.map (TopPair.ofSubset Q).map) Rz m).hom

/-- The map `H₂(Y) → H₂(Y, Q)` (in the degree `finrank F = 2` of the fibre). -/
abbrev attachRelMap : Hs Y (finrank ℝ F) →ₗ[ℤ] Hr (TopPair.ofSubset Q) (finrank ℝ F) :=
  ((TopPair.ofSubset Q).singularHomologyπ Rz (finrank ℝ F)).hom

include hA hμ in
/-- **`H₁(Y) = 0` when the boundary of the fibre class generates `H₁(Q)`**: `H₁(Q) → H₁(Y)` is
onto because `H₁(Y, Q) = 0`, and its kernel is generated by `∂[fibre]`. -/
theorem isZero_attach_one_of_forall
    (hgen : ∀ x : Hs (TopCat.of Q) 1, ∃ k : ℤ, x = k • fibreBdry H ρ hρ hμ hA hF) :
    IsZero (Hs Y 1) := by
  have hsurj := attach_subspace_surjective H ρ hρ hμ hA (j := 1) (by omega)
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun y y' => ?_⟩
  have h0 : ∀ y : Hs Y 1, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (attach_subspace_ker H ρ hρ hμ hA 1 hF x).mpr (hgen x)
  rw [h0 y, h0 y']

include hA hμ hF in
/-- `H₁(Y) = 0` when `H₁(Q) = 0`. -/
theorem isZero_attach_one_of_isZero (hQ : IsZero (Hs (TopCat.of Q) 1)) : IsZero (Hs Y 1) :=
  isZero_attach_one_of_forall H ρ hρ hμ hA hF fun x =>
    ⟨0, by rw [zero_smul]; exact (ModuleCat.isZero_iff_subsingleton.mp hQ).elim _ _⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [FiniteDimensional ℝ F] [PathConnectedSpace G] in
/-- `H₂(Y) → H₂(Y, Q)` is injective when `H₂(Q) = 0`. -/
theorem attach_π_injective (hQ : IsZero (Hs (TopCat.of Q) (finrank ℝ F))) :
    Function.Injective (attachRelMap (F := F) (Q := Q)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hex := TopPair.singularHomology_exact_space (TopPair.ofSubset Q) Rz (finrank ℝ F)
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  obtain ⟨x, rfl⟩ := hex hy
  have : x = 0 := (ModuleCat.isZero_iff_subsingleton.mp hQ).elim _ _
  rw [this]
  exact map_zero _

include hA hμ hF in
/-- `H₂(Y) → H₂(Y, Q)` is surjective when `H₁(Q) = 0`. -/
theorem attach_π_surjective (hQ : IsZero (Hs (TopCat.of Q) 1)) :
    Function.Surjective (attachRelMap (F := F) (Q := Q)) := by
  intro x
  obtain ⟨k, rfl⟩ := attach_eq_zsmul H ρ hρ hμ hA x
  exact (attach_range_iff H ρ hρ hμ hA 1 hF k).mpr
    ((ModuleCat.isZero_iff_subsingleton.mp hQ).elim _ _)

/-- The identification of `H_{finrank F}` with `H₂`. -/
def degreeEquiv (hF : 1 + 1 = finrank ℝ F) (X : TopCat.{0}) :
    Hs X 2 ≃+ Hs X (finrank ℝ F) :=
  (eqToIso (congrArg (Hs X) hF)).toLinearEquiv.toAddEquiv

/-! ### `Q ≅ Q_d` -/

variable {n : ℕ}

include hA hμ hF in
/-- **`H₁(Y_d) = 0` for `d ≥ 4`** (`prop:Yhom`), since `H₁(Q_d) = 0`. -/
theorem isZero_attach_one_of_four_le (eQ : Q ≃ₜ Qd n) (hn : 3 ≤ n) : IsZero (Hs Y 1) :=
  isZero_attach_one_of_isZero H ρ hρ hμ hA hF
    ((isZero_rotationQuotientFirstHomology n hn).of_iso
      (AddEquiv.toIntLinearEquiv (homologyAddEquivOfHomeo eQ 1)).toModuleIso)

include hA hμ hF in
/-- **For `d ≥ 4`, `H₂(Y_d) → H₂(Y_d, Q_d)` is surjective** (`prop:Yhom`). -/
theorem attach_π_surjective_of_four_le (eQ : Q ≃ₜ Qd n) (hn : 3 ≤ n) :
    Function.Surjective (attachRelMap (F := F) (Q := Q)) :=
  attach_π_surjective H ρ hρ hμ hA hF
    ((isZero_rotationQuotientFirstHomology n hn).of_iso
      (AddEquiv.toIntLinearEquiv (homologyAddEquivOfHomeo eQ 1)).toModuleIso)

omit [FiniteDimensional ℝ F] in
include hF in
theorem isZero_sub_two (eQ : Q ≃ₜ Qd n) (hn : n = 2 ∨ n = 3 ∨ 6 ≤ n) :
    IsZero (Hs (TopCat.of Q) (finrank ℝ F)) :=
  (isZero_rotationQuotientSecondHomology n hn).of_iso
    ((AddEquiv.toIntLinearEquiv ((degreeEquiv hF (TopCat.of Q)).symm.trans
      (homologyAddEquivOfHomeo eQ 2))).toModuleIso)

/-- **`H₂(Y_d) ≅ ℤ/2` for `d = 4` and `d ≥ 7`** (`prop:Yhom`): the fibres are not coherently
orientable, `H₁(Q_d) = H₂(Q_d) = 0`, and `H₂(Y_d) → H₂(Y_d, Q_d) ≅ ℤ/2` is an isomorphism that
sends the preimage of the fibre class to `1`. -/
def attachHTwoEquivZModTwo (eQ : Q ≃ₜ Qd n) (hn : n = 3 ∨ 6 ≤ n)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) : Hs Y 2 ≃+ ZMod 2 :=
  (degreeEquiv hF Y).trans
    (((AddEquiv.ofBijective (attachRelMap (F := F) (Q := Q)).toAddMonoidHom
      ⟨attach_π_injective (isZero_sub_two hF eQ (by omega)),
        attach_π_surjective_of_four_le H ρ hρ hμ hA hF eQ (by omega)⟩)).trans
      (attachTopEquivZModTwo H ρ hρ hμ hA hnor))

theorem attachHTwoEquivZModTwo_apply (eQ : Q ≃ₜ Qd n) (hn : n = 3 ∨ 6 ≤ n)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) (y : Hs Y 2) :
    attachHTwoEquivZModTwo H ρ hρ hμ hA hF eQ hn hnor y =
      attachTopEquivZModTwo H ρ hρ hμ hA hnor (attachRelMap (degreeEquiv hF Y y)) := rfl

/-! ### `d = 3`: the pentagon loop -/

/-- The attaching map on the boundary circle of the fibre over `1`: `v ↦ Φ [1, v] ∈ Q`. -/
def attachBoundary : C(sphereIn μ, Q) := (TopPair.Hom.snd (attachFibreIncl H ρ hρ hA)).hom

/-- **The pentagon loop hypothesis**: the geometric content of `lem:monodromy`, taken here as a
hypothesis for an abstract attachment (for the concrete `Y_d` it is constructed as the `loop`
field of `Yd.pentagonFrameData`, module `RipsYdHom`). A loop `loop` in the boundary circle `∂P`
of the fibre over `1` is carried by the attaching map `f` and the identification `eQ : Q ≃ Q_d`
to a loop of regular simplices that lifts to a path of rotations `frame` whose frame monodromy
`mono` is a three-cycle: `frame 1 = frame 0 · a(mono)`. -/
structure PentagonLoop (eQ : Q ≃ₜ Qd n) where
  /-- The base point of the loop in `∂P`. -/
  base : sphereIn μ
  /-- The loop in `∂P`. -/
  loop : Path base base
  /-- The lift of its image to a path of rotations (ordered positively oriented frames). -/
  frame : C(unitInterval, Rotation n)
  /-- The frame monodromy. -/
  mono : alternatingGroup (Vertices n)
  isThreeCycle : (mono : Equiv.Perm (Vertices n)).IsThreeCycle
  lifts : ∀ t, qmk n (frame t) = eQ (attachBoundary H ρ hρ hA (loop t))
  endpoint : frame 1 = frame 0 * alternatingRotation n mono

variable {H ρ hρ hA} {eQ : Q ≃ₜ Qd n}

/-- The image of the pentagon loop in `Q_d`. -/
def PentagonLoop.imageLoop (L : PentagonLoop H ρ hρ hA eQ) :
    Path (eQ (attachBoundary H ρ hρ hA L.base)) (eQ (attachBoundary H ρ hρ hA L.base)) :=
  (L.loop.map (attachBoundary H ρ hρ hA).continuous).map eQ.continuous

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [FiniteDimensional ℝ F] [PathConnectedSpace G] in
theorem PentagonLoop.isFrameLift (L : PentagonLoop H ρ hρ hA eQ) :
    IsFrameLift L.imageLoop L.frame L.mono := ⟨L.lifts, L.endpoint⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
include hμ in
/-- The boundary of the fibre generator in `H₁(∂P)`. -/
def bdryGen : Hs (TopCat.of (sphereIn μ)) 1 :=
  (fibrePair μ).singularHomologyδ Rz (finrank ℝ F) 1 hF (fibreGen hμ)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
/-- Every class of `H₁(∂P)` is a multiple of the boundary of the fibre generator. -/
theorem exists_zsmul_bdryGen (x : Hs (TopCat.of (sphereIn μ)) 1) :
    ∃ k : ℤ, x = k • bdryGen hμ hF := by
  have hsurj : ∀ (r : ℕ) (hr : 1 + 1 = r),
      Function.Surjective ((fibrePair μ).singularHomologyδ Rz r 1 hr) := by
    intro r hr; subst hr; exact (fibre_δ_bijective hμ 1 le_rfl).2
  obtain ⟨w, rfl⟩ := hsurj _ hF x
  rw [eq_zsmul_fibreGen hμ w, map_zsmul]
  exact ⟨_, rfl⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
/-- The boundary of the fibre class is the image of the boundary of the fibre generator under
the attaching map `∂P → Q`. -/
theorem fibreBdry_eq :
    fibreBdry H ρ hρ hμ hA hF = ContinuousMap.singularHomologyMap ℤ 1
      (attachBoundary H ρ hρ hA) (bdryGen hμ hF) := by
  rw [fibreBdry, attachFibreClass_eq]
  exact singularHomologyδ_attachFibreClass H ρ hρ hμ hA 1 hF

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
/-- **`d = 3`: the boundary of the fibre class is nonzero in `H₁(Q₃)`**, because a multiple of
it is the class of the pentagon loop, whose frame monodromy is a three-cycle. -/
theorem fibreBdry_ne_zero {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) :
    fibreBdry H ρ hρ hμ hA hF ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := exists_zsmul_bdryGen hμ hF
    (H₁AddEquivHomology (TopCat.of (sphereIn μ)) (loopClass (X := TopCat.of (sphereIn μ)) L.loop))
  have h1 := congrArg (ContinuousMap.singularHomologyMap ℤ 1 (attachBoundary H ρ hρ hA)) hk
  rw [ContinuousMap.singularHomologyMap_loopClass, map_zsmul, ← fibreBdry_eq, h0] at h1
  replace h1 := h1.trans (zsmul_zero k)
  have h2 := congrArg (ContinuousMap.singularHomologyMap ℤ 1 ⟨eQ, eQ.continuous⟩) h1
  rw [ContinuousMap.singularHomologyMap_loopClass, map_zero] at h2
  exact loopClass_ne_zero_of_isThreeCycle L.isFrameLift L.isThreeCycle h2

/-- For `d = 3`, `H₁(Q) ≅ H₁(Q₃) ≅ ℤ/3`. -/
def subOneEquivZModThree (eQ : Q ≃ₜ Qd 2) : Hs (TopCat.of Q) 1 ≃+ ZMod 3 :=
  (homologyAddEquivOfHomeo eQ 1).trans tetrahedralRotationQuotientFirstHomologyAddEquiv

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
/-- **`d = 3`: the boundary map sends the fibre class onto `H₁(Q₃) ≅ ℤ/3`** (`prop:Yhom`). -/
theorem exists_zsmul_fibreBdry {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ)
    (x : Hs (TopCat.of Q) 1) : ∃ k : ℤ, x = k • fibreBdry H ρ hρ hμ hA hF :=
  exists_zsmul_of_addEquiv_zmod_three (subOneEquivZModThree eQ) (fibreBdry_ne_zero hμ hF L) x

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [Finite H]
  [PathConnectedSpace G] in
/-- `d = 3`: the boundary of the fibre class has order three. -/
theorem zsmul_fibreBdry_eq_zero_iff {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) (k : ℤ) :
    k • fibreBdry H ρ hρ hμ hA hF = 0 ↔ (3 : ℤ) ∣ k :=
  zsmul_eq_zero_iff_of_addEquiv_zmod_three (subOneEquivZModThree eQ) (fibreBdry_ne_zero hμ hF L) k

include hμ hF in
/-- **`H₁(Y₃) = 0`** (`prop:Yhom`). -/
theorem isZero_attach_one_of_pentagonLoop {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ) :
    IsZero (Hs Y 1) :=
  isZero_attach_one_of_forall H ρ hρ hμ hA hF (exists_zsmul_fibreBdry hμ hF L)

include hF in
/-- **`d = 3`: the image of `H₂(Y₃)` in `H₂(Y₃, Q₃) ≅ ℤ` is `3ℤ`.** -/
theorem attach_range_three {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ)
    (hor : ∀ h : H, 0 < ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det) (k : ℤ) :
    (∃ y, attachTopEquivInt H ρ hρ hμ hA hor (attachRelMap y) = k) ↔ (3 : ℤ) ∣ k := by
  rw [← zsmul_fibreBdry_eq_zero_iff hμ hF L]
  have he : ∀ y, attachTopEquivInt H ρ hρ hμ hA hor (attachRelMap y) = k ↔
      attachRelMap y = k • attachFibreClass H ρ hρ hμ hA := fun y => by
    rw [← (attachTopEquivInt H ρ hρ hμ hA hor).injective.eq_iff, map_zsmul,
      attachTopEquivInt_fibreClass, smul_eq_mul, mul_one]
  simp_rw [he]
  exact attach_range_iff H ρ hρ hμ hA 1 hF k

/-- **`H₂(Y₃) ≅ ℤ`, with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`** (`prop:Yhom`): there is an isomorphism
`e : H₂(Y₃) ≅ ℤ` such that the image of `y` in `H₂(Y₃, Q₃) ≅ ℤ` is `3 · e y`. -/
theorem exists_attachHTwoEquivInt {eQ : Q ≃ₜ Qd 2} (L : PentagonLoop H ρ hρ hA eQ)
    (hor : ∀ h : H, 0 < ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det) :
    ∃ e : Hs Y 2 ≃+ ℤ, ∀ y, attachTopEquivInt H ρ hρ hμ hA hor (attachRelMap (degreeEquiv hF Y y)) =
      3 * e y := by
  set ψ : Hs Y (finrank ℝ F) →+ ℤ :=
    (attachTopEquivInt H ρ hρ hμ hA hor).toAddMonoidHom.comp
      (attachRelMap (F := F) (Q := Q)).toAddMonoidHom with hψ
  have hinj : Function.Injective ψ :=
    (attachTopEquivInt H ρ hρ hμ hA hor).injective.comp
      (attach_π_injective (isZero_sub_two hF eQ (by omega)))
  have hdvd : ∀ y, (3 : ℤ) ∣ ψ y := fun y =>
    (attach_range_three hμ hF L hor (ψ y)).mp ⟨y, rfl⟩
  let χ : Hs Y (finrank ℝ F) →+ ℤ :=
    { toFun := fun y => ψ y / 3
      map_zero' := by simp
      map_add' := fun y y' => by
        rw [map_add, Int.add_ediv_of_dvd_left (hdvd y)] }
  have hχ : ∀ y, ψ y = 3 * χ y := fun y => (Int.mul_ediv_cancel' (hdvd y)).symm
  have hbij : Function.Bijective χ := by
    refine ⟨fun y y' h => hinj ?_, fun k => ?_⟩
    · rw [hχ, hχ, h]
    · obtain ⟨y, hy⟩ := (attach_range_three hμ hF L hor (3 * k)).mpr (dvd_mul_right 3 k)
      refine ⟨y, ?_⟩
      have : ψ y = 3 * k := hy
      rw [hχ] at this
      omega
  exact ⟨(degreeEquiv hF Y).trans (AddEquiv.ofBijective χ hbij), fun y => hχ _⟩

end SphericalRips.Mono
