module

public import TopComb.TransformationGroups.FundamentalOrbitFibration
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalMonoid

/-!
# The boundary maps of the Borel fibration and of the universal bundle

Let `W` be a topological group which acts on a space `Z` from the left, `E W → B W` the universal
principal bundle in Milnor's join model, `v ∈ E W` the chosen vertex and `z ∈ Z`. The Borel
fibration `Z → E W ×_W Z → B W` with fibre inclusion `y ↦ [v, y]`, and the bundle
`W → E W → B W` with fibre inclusion `w ↦ w v`, have boundary maps

`π_{n+1}(B W) → π_n(Z, z)`, `∂ : π_{n+1}(B W) → π_n(W, 1)`.

Since `[w v, z] = [v, w⁻¹ z]`, the map `E W → E W ×_W Z`, `e ↦ [e, z]`, of spaces over `B W` is
`w ↦ w⁻¹ z` on the fibres. So the first boundary map is `a ↦ (w ↦ w z)_* (∂ a)⁻¹`. This is the
comparison which belongs to the proof of I.(10.12) in T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 76, with its sign.

* `TopComb.OrbitLoops.proj_fibration`: `E W → B W` is a Hurewicz fibration;
* `TopComb.OrbitLoops.borelBoundary`, `TopComb.OrbitLoops.universalBoundary`: the boundary maps;
* `TopComb.OrbitLoops.borelBoundary_eq_map_inv`: the comparison, for `n ≥ 1`;
* `TopComb.OrbitLoops.bijective_universalBoundary`: `∂` is bijective for `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti MulAction
open scoped unitInterval Topology.Homotopy

universe u

namespace TopComb.OrbitLoops

/-- The inversion of a topological group induces the inversion of its homotopy groups. -/
theorem homotopyGroup_map_inv {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {N : Type*} [DecidableEq N] [Nonempty N] (a : HomotopyGroup N M 1) :
    HomotopyGroup.map (⟨fun m ↦ m⁻¹, continuous_inv⟩ : C(M, M)) inv_one a = a⁻¹ := by
  let i : C(M, M) := ⟨fun m ↦ m⁻¹, continuous_inv⟩
  let D : C(M, M × M) := (ContinuousMap.id M).prodMk (ContinuousMap.id M)
  have hD : D 1 = (1, 1) := rfl
  have hid : ContinuousMap.id M 1 = 1 := rfl
  have h1 := HomotopyGroup.map_mul_prod (ContinuousMap.id M) i hid inv_one a a
  have h2 : HomotopyGroup.prod a a = HomotopyGroup.map D hD a := by
    induction a using Quotient.inductionOn with
    | h p =>
      rw [HomotopyGroup.prod_mk, HomotopyGroup.map_mk]
      refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
      rw [GenLoop.prod_apply, GenLoop.map_apply]
      rfl
  rw [h2, HomotopyGroup.map_comp_apply,
    show HomotopyGroup.map (ContinuousMap.id M) hid a = a from HomotopyGroup.map_id_apply a] at h1
  refine eq_inv_of_mul_eq_one_right (h1.symm.trans ?_)
  refine (HomotopyGroup.map_congr (f₂ := ContinuousMap.const M 1) (ContinuousMap.ext fun m ↦ ?_)
    _ rfl a).trans (HomotopyGroup.map_continuousMap_const_apply_eq_one _ _ _)
  exact mul_inv_cancel m

variable {W Z : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [TopologicalSpace Z] [MulAction W Z] [ContinuousSMul W Z]

/-! ### The universal bundle as a fibration -/

variable (W) in
/-- The homeomorphism `E W ≅ E W ×_W W`, `e ↦ [e, 1]`, over `B W`. -/
def joinHomeomorphBorel : MilnorJoin W ≃ₜ Borel W W where
  toFun e := proj W (e, 1)
  invFun := Quotient.lift (fun p : MilnorJoin W × W ↦ p.2⁻¹ • p.1) (by
    rintro _ ⟨e, w⟩ ⟨g, rfl⟩
    change (g * w)⁻¹ • g • e = w⁻¹ • e
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right])
  left_inv e := by
    change (1 : W)⁻¹ • e = e
    rw [inv_one, one_smul]
  right_inv := by
    rintro ⟨e, w⟩
    refine (proj_smul W w (w⁻¹ • e, (1 : W))).symm.trans (congrArg (proj W) ?_)
    exact Prod.ext (smul_inv_smul w e) (mul_one w)
  continuous_toFun := (proj W).continuous.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := continuous_quot_lift _ (continuous_snd.inv.smul continuous_fst)

variable (W) in
/-- **The universal principal bundle `E W → B W` is a Hurewicz fibration.** -/
theorem proj_fibration : IsHurewiczFibration.{u} (proj W : C(MilnorJoin W, MilnorJoin.Base W)) :=
  (bundle_fibration W W).comp (joinHomeomorphBorel W).isHurewiczFibration

variable (W) in
/-- The map `w ↦ w v` is a homeomorphism from `W` to the fibre of `E W → B W`. -/
def orbitHomeomorph : W ≃ₜ (proj W : C(MilnorJoin W, _)) ⁻¹' {proj W (vertex W)} :=
  ((Homeomorph.inv W).trans (fibreHomeomorph W W)).trans
    ((joinHomeomorphBorel W).symm.subtype fun x ↦ by
      obtain ⟨e, rfl⟩ := (joinHomeomorphBorel W).surjective x
      rw [Homeomorph.symm_apply_apply]
      rfl)

theorem orbitHomeomorph_apply (w : W) : (orbitHomeomorph W w : MilnorJoin W) = w • vertex W := by
  change (w⁻¹)⁻¹ • vertex W = w • vertex W
  rw [inv_inv]

/-! ### The boundary maps -/

variable (W Z) in
/-- The Borel fibration as a morphism of topological spaces. -/
abbrev bundleHom : TopCat.of (Borel W Z) ⟶ TopCat.of (MilnorJoin.Base W) :=
  TopCat.ofHom (bundle W Z)

variable (W) in
/-- The universal bundle as a morphism of topological spaces. -/
abbrev projHom : TopCat.of (MilnorJoin W) ⟶ TopCat.of (MilnorJoin.Base W) :=
  TopCat.ofHom (proj W)

theorem serre_bundle : TopCat.serreFibrations (bundleHom W Z) :=
  IsHurewiczFibration.mem_serreFibrations (bundle_fibration.{u, u} W Z)

theorem serre_proj : TopCat.serreFibrations (projHom W) :=
  IsHurewiczFibration.mem_serreFibrations (proj_fibration W)

variable {N : Type*} [Finite N] [Nonempty N] [DecidableEq N]

variable (W N) in
/-- The boundary map `π_{n+1}(B W) → π_n(Z, z)` of the Borel fibration, for `n = |N| ≥ 1`. -/
def borelBoundary (z : Z) : HomotopyGroup (Option N) (MilnorJoin.Base W) (proj W (vertex W)) →*
    HomotopyGroup N Z z :=
  TopCat.fibrationBoundaryOfHomeomorphHom N (p := bundleHom W Z) (b := proj W (vertex W))
    (e := fibreHomeomorph W Z z) serre_bundle (fibreHomeomorph W Z).symm
    ((fibreHomeomorph W Z).symm_apply_apply z)

variable (W N) in
/-- The boundary map `∂ : π_{n+1}(B W) → π_n(W, 1)` of the universal bundle, for `n = |N| ≥ 1`. -/
def universalBoundary : HomotopyGroup (Option N) (MilnorJoin.Base W) (proj W (vertex W)) →*
    HomotopyGroup N W 1 :=
  TopCat.fibrationBoundaryOfHomeomorphHom N (p := projHom W) (b := proj W (vertex W))
    (e := orbitHomeomorph W 1) serre_proj (orbitHomeomorph W).symm
    ((orbitHomeomorph W).symm_apply_apply 1)

theorem borelBoundary_apply (z : Z)
    (a : HomotopyGroup (Option N) (MilnorJoin.Base W) (proj W (vertex W))) :
    borelBoundary W N z a = HomotopyGroup.homeomorphEquivOfEq (fibreHomeomorph W Z).symm
      ((fibreHomeomorph W Z).symm_apply_apply z)
      (TopCat.fibrationBoundary (p := bundleHom W Z) serre_bundle (fibreHomeomorph W Z z) a) := by
  rw [borelBoundary, TopCat.coe_fibrationBoundaryOfHomeomorphHom,
    TopCat.fibrationBoundaryOfHomeomorph_apply]

theorem universalBoundary_apply
    (a : HomotopyGroup (Option N) (MilnorJoin.Base W) (proj W (vertex W))) :
    universalBoundary W N a = HomotopyGroup.homeomorphEquivOfEq (orbitHomeomorph W).symm
      ((orbitHomeomorph W).symm_apply_apply 1)
      (TopCat.fibrationBoundary (p := projHom W) serre_proj (orbitHomeomorph W 1) a) := by
  rw [universalBoundary, TopCat.coe_fibrationBoundaryOfHomeomorphHom,
    TopCat.fibrationBoundaryOfHomeomorph_apply]

variable (W) in
/-- The orbit map `w ↦ w z`. -/
def orbitMap (z : Z) : C(W, Z) := ⟨fun w ↦ w • z, continuous_id.smul continuous_const⟩

omit [IsTopologicalGroup W] in
theorem orbitMap_one (z : Z) : orbitMap W z 1 = z := one_smul W z

/-- **The comparison of the boundary maps**: `∂_Z a = (w ↦ w z)_* (∂_W a)⁻¹`. -/
theorem borelBoundary_eq_map_inv (z : Z)
    (a : HomotopyGroup (Option N) (MilnorJoin.Base W) (proj W (vertex W))) :
    borelBoundary W N z a =
      HomotopyGroup.map (orbitMap W z) (orbitMap_one z) (universalBoundary W N a)⁻¹ := by
  let f : C(MilnorJoin W, Borel W Z) :=
    (proj W).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ z))
  have hf (w : W) : f (w • vertex W) = fibreHomeomorph W Z (w⁻¹ • z) := by
    change proj W (w • vertex W, z) = proj W (vertex W, w⁻¹ • z)
    rw [← proj_smul W w (vertex W, w⁻¹ • z)]
    exact congrArg (proj W) (Prod.ext rfl (smul_inv_smul w z).symm)
  induction a using Quotient.inductionOn with
  | h γ =>
    obtain ⟨G, hG⟩ := TopCat.exists_isBoundaryLift (p := projHom W) serre_proj
      (orbitHomeomorph W 1) γ
    have h1 : f (orbitHomeomorph W 1 : MilnorJoin W) = fibreHomeomorph W Z z := by
      rw [orbitHomeomorph_apply, hf, inv_one, one_smul]
    have hG' : TopCat.IsBoundaryLift (bundleHom W Z) (fibreHomeomorph W Z z) γ (f.comp G) :=
      { proj_apply := hG.proj_apply
        apply_zero := fun t ↦ (congrArg f (hG.apply_zero t)).trans h1
        apply_of_mem_boundary := fun s t ht ↦
          (congrArg f (hG.apply_of_mem_boundary s ht)).trans h1 }
    let ω : Ω^ N W 1 := GenLoop.map
      (⟨(orbitHomeomorph W).symm, (orbitHomeomorph W).symm.continuous⟩ : C(_, W))
      ((orbitHomeomorph W).symm_apply_apply 1) hG.endLoop
    let ζ : Ω^ N Z z := GenLoop.map
      (⟨(fibreHomeomorph W Z).symm, (fibreHomeomorph W Z).symm.continuous⟩ : C(_, Z))
      ((fibreHomeomorph W Z).symm_apply_apply z) hG'.endLoop
    have hω (t) : ω t = (orbitHomeomorph W).symm (hG.endLoop t) := GenLoop.map_apply _ _ _ t
    have hζ (t) : ζ t = (fibreHomeomorph W Z).symm (hG'.endLoop t) := GenLoop.map_apply _ _ _ t
    have hu : universalBoundary W N ⟦γ⟧ = ⟦ω⟧ :=
      (universalBoundary_apply _).trans
        (congrArg _ (TopCat.fibrationBoundary_mk serre_proj hG))
    have hb : borelBoundary W N z ⟦γ⟧ = ⟦ζ⟧ :=
      (borelBoundary_apply z _).trans
        (congrArg _ (TopCat.fibrationBoundary_mk serre_bundle hG'))
    have key : ζ = GenLoop.map (orbitMap W z) (orbitMap_one z)
        (GenLoop.map (⟨fun m ↦ m⁻¹, continuous_inv⟩ : C(W, W)) inv_one ω) := by
      refine GenLoop.ext _ _ fun t ↦ ?_
      have h2 : GenLoop.map (orbitMap W z) (orbitMap_one z)
          (GenLoop.map (⟨fun m ↦ m⁻¹, continuous_inv⟩ : C(W, W)) inv_one ω) t = (ω t)⁻¹ • z :=
        (GenLoop.map_apply _ _ _ t).trans (congrArg (orbitMap W z) (GenLoop.map_apply _ _ _ t))
      refine (hζ t).trans (Eq.trans ?_ h2.symm)
      rw [hω]
      obtain ⟨w, hw⟩ := (orbitHomeomorph W).surjective (hG.endLoop t)
      rw [← hw, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq]
      refine Subtype.ext ((hG'.endLoop_apply_coe t).trans (Eq.trans ?_ (hf w)))
      exact congrArg f ((hG.endLoop_apply_coe t).symm.trans
        ((congrArg Subtype.val hw).symm.trans (orbitHomeomorph_apply w)))
    refine hb.trans (Eq.trans ?_ (congrArg (HomotopyGroup.map (orbitMap W z) (orbitMap_one z))
      ((homotopyGroup_map_inv _).symm.trans (congrArg _ hu)).symm))
    exact congrArg (Quotient.mk _) key

/-- **The boundary map `π_{n+1}(B W) → π_n(W, 1)` of the universal bundle is bijective**, for
`n ≥ 1`, because `E W` is contractible. -/
theorem bijective_universalBoundary : Function.Bijective (universalBoundary W N) := by
  have := contractible W
  have : ContractibleSpace (TopCat.of (MilnorJoin W)) := contractible W
  rw [show ⇑(universalBoundary W N) = _ ∘ _ from funext universalBoundary_apply]
  refine (HomotopyGroup.homeomorphEquivOfEq (orbitHomeomorph W).symm
    ((orbitHomeomorph W).symm_apply_apply 1)).bijective.comp ⟨?_, ?_⟩
  · rw [← TopCat.coe_fibrationBoundaryHom]
    refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
    rw [TopCat.coe_fibrationBoundaryHom] at ha
    exact (TopCat.fibrationBoundary_eq_const_iff_of_subsingleton (p := projHom W)
      serre_proj).1 ha
  · exact TopCat.surjective_fibrationBoundary_of_subsingleton serre_proj

/-- **Exactness at `π_n(Z, z)`**: a class of `π_n(Z, z)` is a boundary if and only if it becomes
trivial in `E W ×_W Z`. -/
theorem mem_range_borelBoundary_iff (z : Z) (c : HomotopyGroup N Z z) :
    c ∈ (borelBoundary W N z).range ↔
      HomotopyGroup.map (includeFibre W Z) (rfl : _ = basepoint W z) c = 1 := by
  rw [← SetLike.mem_coe, MonoidHom.coe_range, borelBoundary,
    TopCat.coe_fibrationBoundaryOfHomeomorphHom]
  exact TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff (p := bundleHom W Z) serre_bundle
    ((fibreHomeomorph W Z).symm_apply_apply z) (i := includeFibre W Z) (fun _ ↦ rfl) rfl

end TopComb.OrbitLoops
