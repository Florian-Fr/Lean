import SphericalRips.RipsTorusMap
import SphericalRips.RipsMonoYhom

/-!
# The solid torus in the second model for `d = 5, 6`

Let `Y` be obtained from a closed subspace `Q ≅ Q_d` (`eQ : Q ≃ₜ Q_d`, `d = n + 1`) by attaching
the rank-two disk bundle `D = SO(d) ×_H P` along its boundary circle bundle `S` through `Φ`
(`SphericalRips.AttHom.IsAttachment`), as in the module `RipsMonoYhom`. This file proves, for
`d ∈ {5, 6}`, the part of Proposition `prop:Yhom` of the manuscript in which `H₂(Q_d) ≅ ℤ/3` is
killed by a solid torus in `D`.

The hypothesis `ApexTorus` records the geometric input of the proof:

* a rotation `g ∈ H` (the three-cycle of three apices of `X*_d`) acting trivially on `P`, and a
  path of rotations `g_t` from `g_0` to `g_0 g` (extended by `g_{t+1} = g_t g`);
* a periodic parametrization `β` of the boundary circle `∂P` of the fibre;
* orthogonal equivariance of the attaching map: `f [k g, v] = k · f [g, v]`;
* a frame lift of `y ↦ f [1, β y]` with frame monodromy a three-cycle `σ'` (Lemma
  `lem:monodromy`), and the frame monodromy `σ` of `g`, a three-cycle disjoint from `σ'`.

Then `(s, y) ↦ [g_s, β y]` is a map of the solid torus `S¹ × P` into `D` whose boundary torus is
carried by `f` to a torus in `Q_d` with frame monodromies `σ` and `σ'`. Its class generates
`H₂(Q_d) ≅ ℤ/3` (`hmap_torusClass_ne_zero_of_frame`). Since the torus bounds the solid torus in `Y`:

* `subMap_eq_zero_of_apexTorus`: the map `H₂(Q) → H₂(Y)` is zero;
* `exists_δ_eq_of_apexTorus`: `H₃(Y, Q) → H₂(Q)` is surjective (from exactness and
  `subMap = 0`; the solid-torus class itself is not constructed);
* `attach_π_injective_of_apexTorus` and `attachHTwoEquivZModTwoOfApexTorus`: `H₂(Y) → H₂(Y, Q)`
  is an isomorphism and `H₂(Y) ≅ ℤ/2` when the fibres are not coherently orientable (`hnor`).

Scope. These results are proved for such an abstract attachment `Y`, not for the space
`Y_d = Q_d ∪_f D_*` of the manuscript: `Y_d` and its attaching map `f` are constructed only in
later modules. The attachment (`IsAttachment`), the identification `eQ : Q ≃ₜ Q_d`, the apex
torus data `ApexTorus` (in the module `RipsTorusLoop`: the pentagon loop `PentagonLoop` together
with `rot`, `rotPath`, `equivariant` and `apex`) and the orientation hypothesis `hnor` are
hypotheses here. For the concrete `Y_d` they are discharged: the frame data by
`Yd.pentagonFrameData` (module `RipsYdHom`), and `hnor` in module `RipsAttachCrit`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Module TauCeti TopologicalSpace
  TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame SphericalRips.AttHom SphericalRips.Mono
open scoped ContinuousMap

namespace SphericalRips.Torus

/-! ### Maps out of the torus -/

section TorusMaps

variable {Z : Type} [TopologicalSpace Z]

/-- A lattice-invariant map on `ℝ²` descends to the torus. -/
def torusLift (g : C(ℝ × ℝ, Z)) (hg : ∀ p w, g (intLattice p + w) = g w) : C(StdTorus, Z) where
  toFun := Quotient.lift g fun a b h => by
    obtain ⟨⟨l, p, rfl⟩, hl⟩ := show a ∈ AddAction.orbit lattice b from h
    rw [← hl]
    exact hg p b
  continuous_toFun := g.continuous.quotient_lift _

theorem torusLift_mk (g : C(ℝ × ℝ, Z)) (hg : ∀ p w, g (intLattice p + w) = g w) (w : ℝ × ℝ) :
    torusLift g hg (torusMk w) = g w := rfl

/-- A lattice-invariant homotopy on `ℝ²` descends to the torus. -/
def torusHomotopyLift (g : C(unitInterval × (ℝ × ℝ), Z))
    (hg : ∀ t p w, g (t, intLattice p + w) = g (t, w)) :
    ContinuousMap.Homotopy
      (torusLift (g.comp ⟨fun w => (0, w), by fun_prop⟩) fun p w => hg 0 p w)
      (torusLift (g.comp ⟨fun w => (1, w), by fun_prop⟩) fun p w => hg 1 p w) where
  toFun x := torusLift (g.comp ⟨fun w => (x.1, w), by fun_prop⟩) (fun p w => hg x.1 p w) x.2
  continuous_toFun := by
    have hq := isQuotientMap_quotient_mk' (s := AddAction.orbitRel lattice (ℝ × ℝ))
    exact hq.continuous_lift_prod_right g.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl

end TorusMaps

/-- The projection of the torus onto its first circle, `[x, y] ↦ [x, 0]`. -/
def torusFst : C(StdTorus, StdTorus) :=
  torusLift ⟨fun w => torusMk (w.1, 0),
    continuous_quotient_mk'.comp (continuous_fst.prodMk continuous_const)⟩ fun p w => by
    apply Quotient.sound
    refine ⟨⟨intLattice (p.1, 0), (p.1, 0), rfl⟩, ?_⟩
    change intLattice (p.1, 0) + (w.1, 0) = ((intLattice p + w).1, 0)
    ext <;> simp [intLattice_apply]

theorem toAdd_latticeGen₁_zpow (m : ℤ) :
    ((Multiplicative.toAdd (latticeGen₁ ^ m) : lattice) : ℝ × ℝ) = ((m : ℝ), 0) := by
  rw [toAdd_zpow, AddSubgroup.coe_zsmul, latticeGen₁, toAdd_ofAdd, coe_latticeEquiv,
    intLattice_apply]
  ext <;> simp

/-- **The torus class dies on the first circle**: `(torusFst)_* [T] = 0`. -/
theorem hmap_torusFst_torusClass : hmap ℤ 2 (TopCat.ofHom torusFst) torusClass = 0 := by
  have hc : Commute latticeGen₁ (1 : Multiplicative lattice) := Commute.one_right _
  let φ := latticeHom hc
  let F₁ : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun w => (w.1, 0), by fun_prop⟩
  have hF : ∀ (l : Multiplicative lattice) (w : ℝ × ℝ), F₁ (l • w) = φ l • F₁ w := by
    intro l w
    obtain ⟨p, hp⟩ := latticeEquiv.surjective (Multiplicative.toAdd l)
    obtain rfl : l = Multiplicative.ofAdd (latticeEquiv p) := by rw [hp]; rfl
    have hφ : φ (Multiplicative.ofAdd (latticeEquiv p)) = latticeGen₁ ^ p.1 := by
      rw [latticeHom_apply, one_zpow, mul_one]
    rw [hφ, lattice_smul, lattice_smul, toAdd_latticeGen₁_zpow, toAdd_ofAdd, coe_latticeEquiv]
    ext <;> simp [F₁, intLattice_apply]
  have hnat := coverHomologyIso_naturality torusCovering torusCovering φ F₁ hF torusFst
    (fun _ => rfl) ℤ isNConnected_plane le_rfl isNConnected_plane le_rfl
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) torusClass
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  change (coverHomologyIso torusCovering ℤ _ _).hom
    (hmap ℤ 2 (TopCat.ofHom torusFst) torusClass) = _ at h1
  rw [torusClass, Iso.inv_hom_id_apply, map_commClass] at h1
  have key : ∀ {a b a' b' : Multiplicative lattice} (h : a * b = b * a)
      (h' : a' * b' = b' * a'), a = a' → b = b' → commClass h = commClass h' := by
    rintro a b a' b' h h' rfl rfl
    rfl
  rw [key _ (show latticeGen₁ * 1 = 1 * latticeGen₁ by group) (latticeHom_gen₁ hc)
    (latticeHom_gen₂ hc), commClass_one_right] at h1
  apply (coverHomologyIso torusCovering ℤ isNConnected_plane le_rfl).toLinearEquiv.injective
  rw [map_zero]
  exact h1

/-! ### The attached space -/

variable {n : ℕ} [NeZero (n + 1)] (H : Subgroup (Rotation n)) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
  (hμ : IsDiskGauge μ) {Y : TopCat.{0}} {Q : Set Y} {Φ : TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  (hA : IsAttachment (attSphere H ρ hρ) Q Φ)

/-- The attaching map `S → Q`, `(g, v) ↦ Φ [g, v]`, on `SO(d) × ∂P`. -/
def attachSphereMap : C(Rotation n × sphereIn μ, Q) where
  toFun x := ⟨Φ (attMk H ρ hρ ((x.1, (x.2 : Disk μ)) : Rotation n × Disk μ)), hA.mapsTo x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Φ.hom.continuous.comp (continuous_quotient_mk'.comp ?_)) _
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

omit [NeZero (n + 1)] in
theorem attachSphereMap_one (v : sphereIn μ) :
    attachSphereMap H ρ hρ hA (1, v) = attachBoundary H ρ hρ hA v := rfl

omit [NeZero (n + 1)] in
/-- An element of `H` acting trivially on the fibre can be moved across `[·, ·]`. -/
theorem attMk_mul_of_fix (g : Rotation n) (h : H) (hh : ∀ v, ρ h v = v) (v : Disk μ) :
    attMk H ρ hρ ((g * h, v) : Rotation n × Disk μ) =
      attMk H ρ hρ ((g, v) : Rotation n × Disk μ) := by
  let x : AttTot H ρ hρ := ((g * h, v) : Rotation n × Disk μ)
  let y : AttTot H ρ hρ := ((g, v) : Rotation n × Disk μ)
  have e : h • x = y := by
    rw [smul_def]
    exact Prod.ext (by simp [x, y]) (Subtype.ext (hh _))
  exact (attMk_smul H ρ hρ h x).symm.trans (congrArg (attMk H ρ hρ) e)

omit [NeZero (n + 1)] in
theorem attachSphereMap_mul_of_fix (g : Rotation n) (h : H) (hh : ∀ v, ρ h v = v)
    (v : sphereIn μ) :
    attachSphereMap H ρ hρ hA (g * h, v) = attachSphereMap H ρ hρ hA (g, v) :=
  Subtype.ext (congrArg (fun x => Φ x) (attMk_mul_of_fix H ρ hρ g h hh v))

/-- **The data of the apex torus** (proof of Proposition `prop:Yhom`, `d = 5, 6`):

* `rot ∈ H` acts trivially on the fibre (the three-cycle of three apices fixes `P_*`
  pointwise);
* `path` is a path of rotations with `path (t + 1) = path t · rot`;
* `bdry` is a periodic parametrization of the boundary circle `∂P` of the fibre;
* the attaching map is equivariant: `f [k g, v] = k · f [g, v]` (orthogonal equivariance of the
  recovery map);
* `frame` is a frame lift of the loop `y ↦ f [1, bdry y]` in `Q_d`, with frame monodromy the
  three-cycle `ringMono` (Lemma `lem:monodromy`);
* at the start of the frame, `rot` relabels the frame by the three-cycle `apexMono`, disjoint
  from `ringMono`. -/
structure ApexTorus (eQ : Q ≃ₜ Qd n) where
  /-- The rotation permuting three apices. -/
  rot : H
  rot_fix : ∀ v, ρ rot v = v
  /-- The path of rotations from `path 0` to `path 0 · rot`. -/
  path : C(ℝ, Rotation n)
  path_add_one : ∀ t, path (t + 1) = path t * rot
  /-- The boundary loop of the fibre. -/
  bdry : C(ℝ, sphereIn μ)
  bdry_add_one : ∀ y, bdry (y + 1) = bdry y
  equivariant : ∀ (k g : Rotation n) (v : sphereIn μ),
    eQ (attachSphereMap H ρ hρ hA (k * g, v)) = k • eQ (attachSphereMap H ρ hρ hA (g, v))
  /-- The frame lift of the image of the boundary loop. -/
  frame : C(ℝ, Rotation n)
  /-- The frame monodromy of the boundary loop. -/
  ringMono : alternatingGroup (Vertices n)
  /-- The frame monodromy of the path. -/
  apexMono : alternatingGroup (Vertices n)
  frame_lifts : ∀ y, qmk n (frame y) = eQ (attachBoundary H ρ hρ hA (bdry y))
  frame_add_one : ∀ y, frame (y + 1) = frame y * alternatingRotation n ringMono
  apex : (rot : Rotation n) * frame 0 = frame 0 * alternatingRotation n apexMono
  ringMono_isThreeCycle : (ringMono : Equiv.Perm (Vertices n)).IsThreeCycle
  apexMono_isThreeCycle : (apexMono : Equiv.Perm (Vertices n)).IsThreeCycle
  disjoint : (apexMono : Equiv.Perm (Vertices n)).Disjoint ringMono

variable {H ρ hρ hA} {eQ : Q ≃ₜ Qd n}

/-- Iterating a twisted periodicity on `ℝ` along the integers. -/
theorem apply_add_int {K : Type} [Group K] (f : ℝ → K) (g : K) (h : ∀ t, f (t + 1) = f t * g)
    (m : ℤ) (t : ℝ) : f (t + m) = f t * g ^ m := by
  have := apply_add_zsmul (fun w : ℝ × ℝ => f w.1) (1, 0) g (fun w => h w.1) m (t, 0)
  simpa using this

namespace ApexTorus

variable (T : ApexTorus H ρ hρ hA eQ)

omit [NeZero (n + 1)] in
theorem bdry_add_int (k : ℤ) (y : ℝ) : T.bdry (y + k) = T.bdry y := by
  have h : Function.Periodic T.bdry 1 := T.bdry_add_one
  simpa using (h.int_mul k) y

omit [NeZero (n + 1)] in
theorem rot_zpow_fix (m : ℤ) (v : F) : ρ (T.rot ^ m) v = v := by
  have h1 : ρ T.rot = 1 := ContinuousLinearEquiv.ext (funext T.rot_fix)
  rw [map_zpow, h1, one_zpow]
  rfl

omit [NeZero (n + 1)] in
theorem path_add_int_attMk (m : ℤ) (s : ℝ) (v : Disk μ) :
    attMk H ρ hρ ((T.path (m + s), v) : Rotation n × Disk μ) =
      attMk H ρ hρ ((T.path s, v) : Rotation n × Disk μ) := by
  have e : T.path (m + s) = T.path s * ((T.rot ^ m : H) : Rotation n) := by
    rw [add_comm (m : ℝ) s, apply_add_int T.path _ T.path_add_one, SubgroupClass.coe_zpow]
  exact (congrArg (fun g => attMk H ρ hρ ((g, v) : Rotation n × Disk μ)) e).trans
    (attMk_mul_of_fix H ρ hρ _ _ (T.rot_zpow_fix m) v)

/-- The solid-torus map `ℝ² → Q`, `(s, y) ↦ f [path s, bdry y]`. -/
def planeMap : C(ℝ × ℝ, Q) :=
  (attachSphereMap H ρ hρ hA).comp ⟨fun w => (T.path w.1, T.bdry w.2), by fun_prop⟩

omit [NeZero (n + 1)] in
theorem planeMap_lattice (p : ℤ × ℤ) (w : ℝ × ℝ) :
    T.planeMap (intLattice p + w) = T.planeMap w := by
  change attachSphereMap H ρ hρ hA (T.path (p.1 + w.1), T.bdry (p.2 + w.2)) =
    attachSphereMap H ρ hρ hA (T.path w.1, T.bdry w.2)
  have hfix := T.rot_zpow_fix p.1
  rw [add_comm (p.1 : ℝ), add_comm (p.2 : ℝ), apply_add_int T.path _ T.path_add_one, bdry_add_int,
    show (T.rot : Rotation n) ^ p.1 = ((T.rot ^ p.1 : H) : Rotation n) from
      (SubgroupClass.coe_zpow _ _).symm]
  exact attachSphereMap_mul_of_fix H ρ hρ hA _ _ hfix _

/-- The boundary torus `T → Q` of the solid torus. -/
def torusMap : C(StdTorus, Q) := torusLift T.planeMap T.planeMap_lattice

/-- The frame lift of the boundary torus: `(s, y) ↦ path s · frame y`. -/
def torusFrame : C(ℝ × ℝ, Rotation n) :=
  ⟨fun w => T.path w.1 * T.frame w.2, by fun_prop⟩

omit [NeZero (n + 1)] in
/-- The rotation `rot` relabels every frame of the boundary loop by `apexMono`. -/
theorem rot_mul_frame (y : ℝ) :
    (T.rot : Rotation n) * T.frame y = T.frame y * alternatingRotation n T.apexMono := by
  have hmem : ∀ y, (T.frame y)⁻¹ * ((T.rot : Rotation n) * T.frame y) ∈
      (simplexRotationGroup n : Set (Rotation n)) := by
    intro y
    have h1 : qmk n ((T.rot : Rotation n) * T.frame y) = qmk n (T.frame y) := by
      change (T.rot : Rotation n) • qmk n (T.frame y) = _
      rw [T.frame_lifts, ← attachSphereMap_one, ← T.equivariant, mul_one,
        show (T.rot : Rotation n) = 1 * T.rot from (one_mul _).symm,
        attachSphereMap_mul_of_fix H ρ hρ hA 1 T.rot T.rot_fix]
    exact QuotientGroup.eq.1 h1.symm
  have hk : Continuous fun y => (T.frame y)⁻¹ * ((T.rot : Rotation n) * T.frame y) := by
    fun_prop
  have hc := isPreconnected_univ.constant_of_mapsTo (isDiscrete_simplexRotationGroup n)
    hk.continuousOn (fun y _ => hmem y) (Set.mem_univ y) (Set.mem_univ 0)
  have h0 : (T.frame 0)⁻¹ * ((T.rot : Rotation n) * T.frame 0) =
      alternatingRotation n T.apexMono := by
    rw [T.apex, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [h0] at hc
  rw [← hc]
  group

omit [NeZero (n + 1)] in
theorem torusFrame_add₁ (w : ℝ × ℝ) :
    T.torusFrame (w + (1, 0)) = T.torusFrame w * alternatingRotation n T.apexMono := by
  change T.path (w.1 + 1) * T.frame (w.2 + 0) = T.path w.1 * T.frame w.2 * _
  rw [add_zero, T.path_add_one, mul_assoc, T.rot_mul_frame, mul_assoc]

omit [NeZero (n + 1)] in
theorem torusFrame_add₂ (w : ℝ × ℝ) :
    T.torusFrame (w + (0, 1)) = T.torusFrame w * alternatingRotation n T.ringMono := by
  change T.path (w.1 + 0) * T.frame (w.2 + 1) = T.path w.1 * T.frame w.2 * _
  rw [add_zero, T.frame_add_one, mul_assoc]

omit [NeZero (n + 1)] in
theorem eQ_torusMap (w : ℝ × ℝ) :
    eQ (T.torusMap (torusMk w)) = qmk n (T.torusFrame w) := by
  change eQ (attachSphereMap H ρ hρ hA (T.path w.1, T.bdry w.2)) = _
  rw [← mul_one (T.path w.1), T.equivariant, attachSphereMap_one, ← T.frame_lifts]
  rfl

/-- **The boundary torus of the solid torus generates `H₂(Q) ≅ H₂(Q_d) ≅ ℤ/3`** for
`d ∈ {5, 6}`. -/
theorem hmap_torusMap_ne_zero (hn : n = 4 ∨ n = 5) :
    hmap ℤ 2 (TopCat.ofHom T.torusMap) torusClass ≠ 0 := by
  intro h0
  have h := hmap_torusClass_ne_zero_of_frame hn T.torusFrame T.apexMono_isThreeCycle
    T.ringMono_isThreeCycle T.disjoint T.torusFrame_add₁ T.torusFrame_add₂
    ((⟨eQ, eQ.continuous⟩ : C(Q, Qd n)).comp T.torusMap) T.eQ_torusMap
  apply h
  rw [TopCat.ofHom_comp, hmap_comp]
  change (hmap ℤ 2 (TopCat.ofHom (⟨eQ, eQ.continuous⟩ : C(Q, Qd n)))).hom
    ((hmap ℤ 2 (TopCat.ofHom T.torusMap)).hom torusClass) = 0
  rw [h0, map_zero]

omit [NeZero (n + 1)] in
theorem exists_zsmul_torusMap (hn : n = 4 ∨ n = 5) (x : Hs (TopCat.of Q) 2) :
    ∃ k : ℤ, x = k • hmap ℤ 2 (TopCat.ofHom T.torusMap) torusClass := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  obtain ⟨e⟩ := nonempty_rotationQuotientSecondHomology_addEquiv n hn
  exact exists_zsmul_of_addEquiv_zmod_three ((homologyAddEquivOfHomeo eQ 2).trans e)
    (T.hmap_torusMap_ne_zero hn) x

/-- The solid-torus map `I × T → Y` contracting the fibre coordinate to the centre of `P`. -/
def solidHomotopyFun : C(unitInterval × (ℝ × ℝ), Y) where
  toFun x := Φ (attMk H ρ hρ ((T.path x.2.1,
    ⟨(1 - (x.1 : ℝ)) • ((T.bdry x.2.2 : Disk μ) : F), by
      change μ _ ≤ 1
      rw [hμ.smul (by linarith [x.1.2.2]), (T.bdry x.2.2).2]
      linarith [x.1.2.1]⟩) : Rotation n × Disk μ))
  continuous_toFun := by
    refine Φ.hom.continuous.comp (continuous_quotient_mk'.comp ?_)
    refine (T.path.continuous.comp (continuous_fst.comp continuous_snd)).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ?_)
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (T.bdry.continuous.comp (continuous_snd.comp continuous_snd)))

omit [NeZero (n + 1)] in
theorem solidHomotopyFun_lattice (t : unitInterval) (p : ℤ × ℤ) (w : ℝ × ℝ) :
    T.solidHomotopyFun hμ (t, intLattice p + w) = T.solidHomotopyFun hμ (t, w) := by
  change Φ (attMk H ρ hρ ((T.path (p.1 + w.1), _) : Rotation n × Disk μ)) =
    Φ (attMk H ρ hρ ((T.path w.1, _) : Rotation n × Disk μ))
  rw [T.path_add_int_attMk]
  congr 3
  apply Subtype.ext
  change (1 - (t : ℝ)) • ((T.bdry (p.2 + w.2) : Disk μ) : F) =
    (1 - (t : ℝ)) • ((T.bdry w.2 : Disk μ) : F)
  rw [add_comm, T.bdry_add_int]

/-- The contraction of the solid torus onto its core circle, on the torus. -/
def solidHomotopy := torusHomotopyLift (T.solidHomotopyFun hμ) (T.solidHomotopyFun_lattice hμ)

omit [NeZero (n + 1)] in
theorem solidHomotopy_zero :
    torusLift ((T.solidHomotopyFun hμ).comp ⟨fun w => (0, w), by fun_prop⟩)
      (fun p w => T.solidHomotopyFun_lattice hμ 0 p w) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, Y)).comp T.torusMap := by
  ext x
  induction x using Quotient.ind with
  | _ w =>
    change Φ (attMk H ρ hρ ((T.path w.1, _) : Rotation n × Disk μ)) =
      Φ (attMk H ρ hρ ((T.path w.1, _) : Rotation n × Disk μ))
    congr 3
    apply Subtype.ext
    change (1 - ((0 : unitInterval) : ℝ)) • ((T.bdry w.2 : Disk μ) : F) =
      ((T.bdry w.2 : Disk μ) : F)
    simp

omit [NeZero (n + 1)] in
theorem solidHomotopy_one :
    torusLift ((T.solidHomotopyFun hμ).comp ⟨fun w => (1, w), by fun_prop⟩)
      (fun p w => T.solidHomotopyFun_lattice hμ 1 p w) =
      (torusLift ((T.solidHomotopyFun hμ).comp ⟨fun w => (1, w), by fun_prop⟩)
        (fun p w => T.solidHomotopyFun_lattice hμ 1 p w)).comp torusFst := by
  ext x
  induction x using Quotient.ind with
  | _ w =>
    change Φ (attMk H ρ hρ ((T.path w.1, _) : Rotation n × Disk μ)) =
      Φ (attMk H ρ hρ ((T.path w.1, _) : Rotation n × Disk μ))
    congr 3
    apply Subtype.ext
    change (1 - ((1 : unitInterval) : ℝ)) • ((T.bdry w.2 : Disk μ) : F) =
      (1 - ((1 : unitInterval) : ℝ)) • ((T.bdry 0 : Disk μ) : F)
    simp

include hμ in
omit [NeZero (n + 1)] in
/-- **The boundary torus bounds in `Y`**: the torus class dies in `H₂(Y)`. -/
theorem subMap_hmap_torusMap :
    subMap (Y := Y) (Q := Q) 2 (hmap ℤ 2 (TopCat.ofHom T.torusMap) torusClass) = 0 := by
  let val : C(Q, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let L₁ := torusLift ((T.solidHomotopyFun hμ).comp ⟨fun w => (1, w), by fun_prop⟩)
    (fun p w => T.solidHomotopyFun_lattice hμ 1 p w)
  have hH := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (val.comp T.torusMap)) (g := TopCat.ofHom L₁)
    (by
      have H := T.solidHomotopy hμ
      rw [T.solidHomotopy_zero hμ] at H
      exact H) (ModuleCat.of ℤ ℤ) 2
  have e1 : subMap (Y := Y) (Q := Q) 2 (hmap ℤ 2 (TopCat.ofHom T.torusMap) torusClass) =
      hmap ℤ 2 (TopCat.ofHom (val.comp T.torusMap)) torusClass := by
    rw [TopCat.ofHom_comp, hmap_comp]
    rfl
  have e2 : hmap ℤ 2 (TopCat.ofHom (val.comp T.torusMap)) = hmap ℤ 2 (TopCat.ofHom L₁) := hH
  rw [e1, e2, show L₁ = L₁.comp torusFst from T.solidHomotopy_one hμ, TopCat.ofHom_comp, hmap_comp]
  change (hmap ℤ 2 (TopCat.ofHom L₁)).hom ((hmap ℤ 2 (TopCat.ofHom torusFst)).hom torusClass) = 0
  rw [hmap_torusFst_torusClass, map_zero]

end ApexTorus

/-! ### The homology of the attached space -/

section Homology

omit [NeZero (n + 1)] in
include hμ in
/-- **For an attachment to `Q ≅ Q_d`, `d ∈ {5, 6}`, under `ApexTorus`, the map `H₂(Q) → H₂(Y)` is
zero** (`prop:Yhom`): `H₂(Q) ≅ ℤ/3` is generated by the boundary torus of a solid torus in the disk
bundle. -/
theorem subMap_eq_zero_of_apexTorus (hn : n = 4 ∨ n = 5) (T : ApexTorus H ρ hρ hA eQ)
    (x : Hs (TopCat.of Q) 2) : subMap (Y := Y) (Q := Q) 2 x = 0 := by
  obtain ⟨k, rfl⟩ := T.exists_zsmul_torusMap hn x
  rw [map_zsmul, T.subMap_hmap_torusMap hμ, zsmul_zero]

omit [NeZero (n + 1)] in
include hμ in
/-- **The boundary map `H₃(Y, Q) → H₂(Q)` is surjective** (`prop:Yhom`, `d ∈ {5, 6}`, under
`ApexTorus`), from exactness and `subMap = 0`; the solid-torus class itself is not constructed. -/
theorem exists_δ_eq_of_apexTorus (hn : n = 4 ∨ n = 5) (T : ApexTorus H ρ hρ hA eQ)
    (x : Hs (TopCat.of Q) 2) :
    ∃ z : Hr (TopPair.ofSubset Q) 3, (TopPair.ofSubset Q).singularHomologyδ Rz 3 2 rfl z = x := by
  have hex := TopPair.singularHomology_exact_subspace (TopPair.ofSubset Q) Rz 3 2 rfl
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  exact hex (subMap_eq_zero_of_apexTorus hμ hn T x)

omit [NeZero (n + 1)] in
include hμ in
/-- For `d ∈ {5, 6}`, `H₂(Y) → H₂(Y, Q)` is injective. -/
theorem attach_π_injective_of_apexTorus (hn : n = 4 ∨ n = 5) (T : ApexTorus H ρ hρ hA eQ)
    (hF : 1 + 1 = finrank ℝ F) : Function.Injective (attachRelMap (F := F) (Q := Q)) := by
  have key : ∀ m, m = 2 → ∀ x : Hs (TopCat.of Q) m, subMap (Y := Y) (Q := Q) m x = 0 := by
    rintro m rfl x
    exact subMap_eq_zero_of_apexTorus hμ hn T x
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hex := TopPair.singularHomology_exact_space (TopPair.ofSubset Q) Rz (finrank ℝ F)
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  obtain ⟨x, rfl⟩ := hex hy
  exact key _ (by omega) x

variable [Finite H] [FiniteDimensional ℝ F]

/-- **`H₂(Y) ≅ ℤ/2` for an attachment to `Q ≅ Q_d`, `d ∈ {5, 6}`, under `ApexTorus` and `hnor`**
(`prop:Yhom`): given the apex torus and fibres that are not coherently orientable (`hnor`),
`H₂(Y) → H₂(Y, Q) ≅ ℤ/2` is an isomorphism. -/
def attachHTwoEquivZModTwoOfApexTorus (hn : n = 4 ∨ n = 5) (T : ApexTorus H ρ hρ hA eQ)
    (hF : 1 + 1 = finrank ℝ F) (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) :
    Hs Y 2 ≃+ ZMod 2 :=
  (degreeEquiv hF Y).trans
    (((AddEquiv.ofBijective (attachRelMap (F := F) (Q := Q)).toAddMonoidHom
      ⟨attach_π_injective_of_apexTorus hμ hn T hF,
        attach_π_surjective_of_four_le H ρ hρ hμ hA hF eQ (by omega)⟩)).trans
      (attachTopEquivZModTwo H ρ hρ hμ hA hnor))

omit [NeZero (n + 1)] in
theorem attachHTwoEquivZModTwoOfApexTorus_apply (hn : n = 4 ∨ n = 5)
    (T : ApexTorus H ρ hρ hA eQ) (hF : 1 + 1 = finrank ℝ F)
    (hnor : ∃ h : H, ((ρ h : F ≃L[ℝ] F) : F →L[ℝ] F).det < 0) (y : Hs Y 2) :
    attachHTwoEquivZModTwoOfApexTorus hμ hn T hF hnor y =
      attachTopEquivZModTwo H ρ hρ hμ hA hnor (attachRelMap (degreeEquiv hF Y y)) := rfl

end Homology

end SphericalRips.Torus
