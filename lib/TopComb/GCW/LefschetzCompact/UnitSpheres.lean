module

public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.GCW.Lefschetz.RepresentationSphereClass
public import TopComb.EquivariantRetracts.Basic
public import TopComb.EulerCharacteristicBundles.ProductFormula
public import TopComb.TransformationGroups.Mostow
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous

@[expose] public section

/-!
# Unit spheres of representations of compact Lie groups

Let `V` be a finite-dimensional orthogonal representation of the compact group `G`.

* `isGENR_unitSphere`: the unit sphere `S(V)` is a compact `G`-ENR;
* `cech_eulerChar_fixed_unitSphere`: `χ(S(V)^H) = 1 - (-1)^(dim V^H)`, in Čech cohomology;
* `sphereUnit ρ`: the function `H ↦ 1 - χ(S(V)^H) = (-1)^(dim V^H)` on the closed subgroups of `G`,
  the values at `H` of the element `e(V) = 1 - [S(V)]`; it satisfies `e(V)² = 1` and
  `e(V ⊕ W) = e(V) e(W)` (`sphereUnit_sq`, `sphereUnit_eq_mul`);
* `signHom`: the resulting homomorphism from the additive group of the real representation ring of
  `G` to the functions on the closed subgroups with the values `1` and `-1`.

See T. tom Dieck, *Transformation Groups*, IV (2.10), pp. 242–243.
-/

noncomputable section

open Set Topology MulAction Module TauCeti CategoryTheory Limits

universe u v

namespace TopComb

section FixedSpaces

variable {G : Type v} [Group G] {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
  [Module ℝ V] [AddCommGroup W] [Module ℝ W] {τ : Representation ℝ G U} {ρ : Representation ℝ G V}
  {σ : Representation ℝ G W}

/-- Equivalent representations have fixed spaces of the same dimension. -/
theorem finrank_repFixedSpace_of_equiv (e : V ≃ₗ[ℝ] W) (he : ∀ g v, e (ρ g v) = σ g (e v))
    (H : Subgroup G) : finrank ℝ (repFixedSpace ρ H) = finrank ℝ (repFixedSpace σ H) := by
  refine LinearEquiv.finrank_eq (e.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ ?_))
  ext w
  rw [Submodule.mem_map, mem_repFixedSpace]
  constructor
  · rintro ⟨v, hv, rfl⟩ g hg
    exact (he g v).symm.trans (congrArg e ((mem_repFixedSpace ρ).1 hv g hg))
  · intro hw
    refine ⟨e.symm w, (mem_repFixedSpace ρ).2 fun g hg => e.injective ?_, e.apply_symm_apply w⟩
    rw [he, e.apply_symm_apply, hw g hg]

/-- `dim U^H = dim V^H + dim W^H` if `U` is equivalent to `V ⊕ W`. -/
theorem finrank_repFixedSpace_of_equiv_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : U ≃ₗ[ℝ] V × W) (he : ∀ g u, e (τ g u) = (ρ g (e u).1, σ g (e u).2)) (H : Subgroup G) :
    finrank ℝ (repFixedSpace τ H) =
      finrank ℝ (repFixedSpace ρ H) + finrank ℝ (repFixedSpace σ H) := by
  rw [finrank_repFixedSpace_of_equiv (σ := ρ.prod σ) e he, ← finrank_prod]
  have hmem : ∀ z : V × W, z ∈ repFixedSpace (ρ.prod σ) H ↔
      z.1 ∈ repFixedSpace ρ H ∧ z.2 ∈ repFixedSpace σ H := by
    intro z
    simp only [mem_repFixedSpace, ← forall₂_and]
    exact forall₂_congr fun g _ => Prod.ext_iff
  exact LinearEquiv.finrank_eq
    { toFun := fun z => (⟨z.1.1, ((hmem z.1).1 z.2).1⟩, ⟨z.1.2, ((hmem z.1).1 z.2).2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), (hmem _).2 ⟨z.1.2, z.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end FixedSpaces

section Sphere

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Euler characteristic of the unit sphere in Čech cohomology**: `χ(S(V)) = 1 - (-1)^(dim V)`
for a finite-dimensional real inner product space `V`. -/
theorem cech_eulerChar_unitSphere (hS : IsENR (Metric.sphere (0 : V) 1)) :
    Cech.eulerChar (Metric.sphere (0 : V) 1) ∅ = 1 - (-1) ^ finrank ℝ V := by
  -- a model in the lowest universe
  let E := EuclideanSpace ℝ (Fin (finrank ℝ V))
  have hE : finrank ℝ E = finrank ℝ V := finrank_euclideanSpace_fin
  let e : Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : E) 1 := sphereHomeomorphOfFinrankEq hE.symm
  have hSE : IsENR (Metric.sphere (0 : E) 1) := hS.of_homeomorph e
  have := hSE.metrizableSpace
  rw [Cech.eulerChar_eq_of_homeomorph_univ e (A := ∅) preimage_empty]
  let _ : MulAction Unit (Metric.sphere (0 : E) 1) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Unit (Metric.sphere (0 : E) 1) := ⟨fun _ => continuous_id⟩
  have h1 := Cech.lefschetzNumber_smul_one (G := Unit) (A := (∅ : Set (Metric.sphere (0 : E) 1)))
    (fun _ => by simp) hSE.cohomologyFG
  have h2 : (Cech.smulMap (1 : Unit) : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1)) =
      ContinuousMap.id _ := rfl
  have h3 := hSE.lefschetzNumber_rat_eq_cech (ContinuousMap.id (Metric.sphere (0 : E) 1))
  rw [ContinuousMap.lefschetzNumber_id, eulerChar_sphere_eq_one_sub, hE] at h3
  have h4 := h3.trans h1
  exact_mod_cast h4.symm

variable {G : Type v} [Group G] [TopologicalSpace G] (ρ : Representation ℝ G V)
  (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (hc : Continuous fun p : G × V => ρ p.1 p.2)

include hc in
/-- **The unit sphere `S(V)` of an orthogonal representation of a compact group is a `G`-ENR**, an
equivariant neighbourhood retract of `V` by `v ↦ v / ‖v‖`. -/
theorem isGENR_unitSphere [IsTopologicalGroup G] [CompactSpace G] :
    letI := unitSphereAction ρ hρ
    IsGENR G (Metric.sphere (0 : V) 1) := by
  let _ := unitSphereAction ρ hρ
  let π : ContRepresentation ℝ G V := ⟨
    { toFun := fun g => LinearMap.toContinuousLinearMap (ρ g)
      map_one' := by
        ext v
        change ρ 1 v = v
        rw [map_one, one_apply_eq_self]
      map_mul' := fun g h => by
        ext v
        change ρ (g * h) v = ρ g (ρ h v)
        rw [map_mul, mul_apply_eq_comp] }⟩
  have hπ : Continuous π := continuous_clm_apply.2 fun v =>
    hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨m, σ, e, hσ, he⟩ := exists_orthogonalOp_of_contRepresentation π hπ
  have he' : ∀ (g : G) (v : V), e (ρ g v) = orthogonalOp σ g (e v) := he
  have hsymm : ∀ (g : G) w, e.symm (orthogonalOp σ g w) = ρ g (e.symm w) := fun g w => by
    rw [e.symm_apply_eq, he', e.apply_symm_apply]
  rcases isEmpty_or_nonempty (Metric.sphere (0 : V) 1) with h0 | ⟨⟨x₀⟩⟩
  · exact Or.inl h0
  classical
  let r : EuclideanSpace ℝ (Fin m) → Metric.sphere (0 : V) 1 := fun w =>
    if h : e.symm w = 0 then x₀ else ⟨‖e.symm w‖⁻¹ • e.symm w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩
  have hr : ∀ w, e.symm w ≠ 0 → (r w : V) = ‖e.symm w‖⁻¹ • e.symm w := fun w hw =>
    congrArg Subtype.val (dite_eq_right hw)
  refine Or.inr ⟨m, σ, fun x => e x, {w | e.symm w ≠ 0}, r, hσ,
    e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal, fun g x => he' g x,
    isOpen_ne_fun e.symm.continuous continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change e.symm (e x) ≠ 0
    rw [e.symm_apply_apply]
    exact ne_zero_of_mem_unit_sphere x
  · intro g w hw
    change e.symm (orthogonalOp σ g w) ≠ 0
    rw [hsymm, ← norm_ne_zero_iff, hρ]
    exact norm_ne_zero_iff.2 hw
  · rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun w => ‖e.symm w‖⁻¹ • e.symm w) ?_ fun w hw => hr w hw
    exact (e.symm.continuous.norm.continuousOn.inv₀ fun w hw => norm_ne_zero_iff.2 hw).smul
      e.symm.continuous.continuousOn
  · intro x
    refine Subtype.ext ?_
    have hx : e.symm (e x) = (x : V) := e.symm_apply_apply _
    rw [hr _ (by rw [hx]; exact ne_zero_of_mem_unit_sphere x), hx, norm_eq_of_mem_sphere, inv_one,
      one_smul]
  · intro g w hw
    refine Subtype.ext ?_
    have hw' : e.symm (orthogonalOp σ g w) ≠ 0 := by
      rw [hsymm, ← norm_ne_zero_iff, hρ]
      exact norm_ne_zero_iff.2 hw
    rw [hr _ hw', hsymm, hρ]
    change _ = ρ g (r w)
    rw [hr w hw, map_smul]

include hc in
/-- **`χ(S(V)^H) = 1 - (-1)^(dim V^H)`** (T. tom Dieck, *Transformation Groups*, p. 242), in Čech
cohomology, for an orthogonal representation `V` of a compact group `G` and a subgroup `H`. -/
theorem cech_eulerChar_fixed_unitSphere [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) :
    letI := unitSphereAction ρ hρ
    Cech.eulerChar (fixedSubMulAction H (Metric.sphere (0 : V) 1)) ∅ =
      1 - (-1) ^ finrank ℝ (repFixedSpace ρ H) := by
  let _ := unitSphereAction ρ hρ
  have h := ((isGENR_unitSphere ρ hρ hc).fixedPoints H).isENR.of_homeomorph
    (fixedUnitSphereHomeomorph ρ hρ H)
  exact (Cech.eulerChar_eq_of_homeomorph (fixedUnitSphereHomeomorph ρ hρ H) (B := ∅)
    preimage_empty).trans (cech_eulerChar_unitSphere h)

/-- **The function `e(V)`** on the closed subgroups of `G`: `H ↦ 1 - χ(S(V)^H)`, for an orthogonal
representation `V` of `G`. These are the values of the element `1 - [S(V)]` of the ring of compact
`G`-ENRs under the homomorphisms `X ↦ χ(X^H)`. -/
def sphereUnit : {H : Subgroup G // IsClosed (H : Set G)} → ℤ := fun H =>
  letI := unitSphereAction ρ hρ
  1 - Cech.eulerChar (fixedSubMulAction H.1 (Metric.sphere (0 : V) 1)) ∅

variable [IsTopologicalGroup G] [CompactSpace G]

include hc in
/-- `e(V)(H) = (-1)^(dim V^H)`. -/
theorem sphereUnit_apply (H : {H : Subgroup G // IsClosed (H : Set G)}) :
    sphereUnit ρ hρ H = (-1) ^ finrank ℝ (repFixedSpace ρ H.1) := by
  rw [sphereUnit, cech_eulerChar_fixed_unitSphere ρ hρ hc, sub_sub_cancel]

include hc in
/-- **`e(V)² = 1`.** -/
theorem sphereUnit_sq : sphereUnit ρ hρ ^ 2 = 1 := by
  funext H
  rw [Pi.pow_apply, sphereUnit_apply ρ hρ hc, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rfl

include hc in
/-- **`e(V ⊕ W) = e(V) e(W)`**, for an orthogonal representation `U` equivalent to `V ⊕ W`. -/
theorem sphereUnit_eq_mul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (σ : Representation ℝ G W) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖)
    (hcσ : Continuous fun p : G × W => σ p.1 p.2) {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (τ : Representation ℝ G U)
    (hτ : ∀ g v, ‖τ g v‖ = ‖v‖) (hcτ : Continuous fun p : G × U => τ p.1 p.2)
    (e : U ≃ₗ[ℝ] V × W) (he : ∀ g u, e (τ g u) = (ρ g (e u).1, σ g (e u).2)) :
    sphereUnit τ hτ = sphereUnit ρ hρ * sphereUnit σ hσ := by
  funext H
  rw [Pi.mul_apply, sphereUnit_apply τ hτ hcτ, sphereUnit_apply ρ hρ hc, sphereUnit_apply σ hσ hcσ,
    finrank_repFixedSpace_of_equiv_prod e he, pow_add]

end Sphere

section DirectSum

variable {G : Type v} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ρ : Representation ℝ G V)
  (σ : Representation ℝ G W)

/-- **The orthogonal direct sum** `V ⊕ W` of two representations, on the Hilbert sum. -/
def hilbertSum : Representation ℝ G (WithLp 2 (V × W)) :=
  ((WithLp.linearEquiv 2 ℝ (V × W)).symm.conjAlgEquiv ℝ : _ →* _).comp (ρ.prod σ)

/-- The action on `V ⊕ W` is the action on the two components. -/
theorem hilbertSum_apply (g : G) (u : WithLp 2 (V × W)) :
    WithLp.linearEquiv 2 ℝ (V × W) (hilbertSum ρ σ g u) = (ρ g u.fst, σ g u.snd) :=
  rfl

/-- The direct sum of orthogonal representations is orthogonal. -/
theorem norm_hilbertSum (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖) (g : G)
    (u : WithLp 2 (V × W)) : ‖hilbertSum ρ σ g u‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2 u]
  change √(‖ρ g u.fst‖ ^ 2 + ‖σ g u.snd‖ ^ 2) = _
  rw [hρ, hσ]

/-- The direct sum of continuous representations is continuous. -/
theorem continuous_hilbertSum [TopologicalSpace G] (hc : Continuous fun p : G × V => ρ p.1 p.2)
    (hcσ : Continuous fun p : G × W => σ p.1 p.2) :
    Continuous fun p : G × WithLp 2 (V × W) => hilbertSum ρ σ p.1 p.2 := by
  refine (WithLp.prod_continuous_toLp 2 V W).comp (Continuous.prodMk ?_ ?_)
  · exact hc.comp (continuous_fst.prodMk
      (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd)))
  · exact hcσ.comp (continuous_fst.prodMk
      (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 V W).comp continuous_snd)))

end DirectSum

/-! ### The homomorphism on the real representation ring -/

section SignHom

variable (G : Type v) [Group G] [TopologicalSpace G]

variable {G} in
/-- The underlying vector space of a direct sum in the category of continuous representations is the
product of the underlying vector spaces. -/
def biprodLinearEquiv (V W : ContFDRep ℝ G) : (V ⊞ W).obj ≃ₗ[ℝ] V.obj × W.obj where
  toLinearMap := (biprod.fst : V ⊞ W ⟶ V).hom.hom.hom.hom.prod
    (biprod.snd : V ⊞ W ⟶ W).hom.hom.hom.hom
  invFun z := (biprod.inl : V ⟶ V ⊞ W).hom.hom.hom.hom z.1 +
    (biprod.inr : W ⟶ V ⊞ W).hom.hom.hom.hom z.2
  left_inv u := LinearMap.congr_fun (congrArg (fun f : V ⊞ W ⟶ V ⊞ W => f.hom.hom.hom.hom)
    (biprod.total : (biprod.fst : V ⊞ W ⟶ V) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)) u
  right_inv z := by
    have h₁ : ∀ x, (biprod.fst : V ⊞ W ⟶ V).hom.hom.hom.hom
        ((biprod.inl : V ⟶ V ⊞ W).hom.hom.hom.hom x) = x := LinearMap.congr_fun
      (congrArg (fun f : V ⟶ V => f.hom.hom.hom.hom) (biprod.inl_fst : _ = 𝟙 V))
    have h₂ : ∀ x, (biprod.snd : V ⊞ W ⟶ W).hom.hom.hom.hom
        ((biprod.inl : V ⟶ V ⊞ W).hom.hom.hom.hom x) = 0 := LinearMap.congr_fun
      (congrArg (fun f : V ⟶ W => f.hom.hom.hom.hom) (biprod.inl_snd : _ = (0 : V ⟶ W)))
    have h₃ : ∀ x, (biprod.fst : V ⊞ W ⟶ V).hom.hom.hom.hom
        ((biprod.inr : W ⟶ V ⊞ W).hom.hom.hom.hom x) = 0 := LinearMap.congr_fun
      (congrArg (fun f : W ⟶ V => f.hom.hom.hom.hom) (biprod.inr_fst : _ = (0 : W ⟶ V)))
    have h₄ : ∀ x, (biprod.snd : V ⊞ W ⟶ W).hom.hom.hom.hom
        ((biprod.inr : W ⟶ V ⊞ W).hom.hom.hom.hom x) = x := LinearMap.congr_fun
      (congrArg (fun f : W ⟶ W => f.hom.hom.hom.hom) (biprod.inr_snd : _ = 𝟙 W))
    refine Prod.ext ((map_add _ _ _).trans ?_) ((map_add _ _ _).trans ?_)
    · rw [h₁, h₃, add_zero]
    · rw [h₂, h₄, zero_add]

/-- `V ↦ (H ↦ (-1)^(dim V^H))` as an additive invariant of the continuous real representations. -/
def signInvariant : SplitK0.AdditiveInvariant (ContFDRep ℝ G)
    (Additive ({H : Subgroup G // IsClosed (H : Set G)} → ℤˣ)) where
  obj V := Additive.ofMul fun H => (-1) ^ finrank ℝ (repFixedSpace V.obj.ρ H.1)
  map_iso V W e := by
    refine congrArg Additive.ofMul (funext fun H => ?_)
    let f : V.obj ≅ W.obj := (FDRep.isContinuous ℝ G).ι.mapIso e
    rw [finrank_repFixedSpace_of_equiv (σ := W.obj.ρ) (FDRep.isoToLinearEquiv f) fun g v => ?_]
    exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm f.hom g) v
  map_biprod V W := by
    refine congrArg Additive.ofMul (funext fun H => ?_)
    change (-1 : ℤˣ) ^ finrank ℝ (repFixedSpace (V ⊞ W).obj.ρ H.1) =
      (-1) ^ finrank ℝ (repFixedSpace V.obj.ρ H.1) * (-1) ^ finrank ℝ (repFixedSpace W.obj.ρ H.1)
    rw [finrank_repFixedSpace_of_equiv_prod (ρ := V.obj.ρ) (σ := W.obj.ρ) (biprodLinearEquiv V W)
      fun g u => Prod.ext
        (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : V ⊞ W ⟶ V).hom g) u)
        (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : V ⊞ W ⟶ W).hom g) u), pow_add]

/-- **The homomorphism `ν`** from the additive group of the ring of continuous real representations
of `G` to the functions with values `1`, `-1` on the closed subgroups: `ν([V])(H) = (-1)^(dim V^H)`
(T. tom Dieck, *Transformation Groups*, IV (2.10)). -/
def signHom : contRepRing ℝ G →+ Additive ({H : Subgroup G // IsClosed (H : Set G)} → ℤˣ) :=
  SplitK0.lift (signInvariant G)

/-- `ν([V])(H) = (-1)^(dim V^H)`. -/
theorem signHom_of (V : ContFDRep ℝ G) (H : {H : Subgroup G // IsClosed (H : Set G)}) :
    Additive.toMul (signHom G (SplitK0.of V)) H =
      (-1) ^ finrank ℝ (repFixedSpace V.obj.ρ H.1) :=
  congrFun (congrArg Additive.toMul (SplitK0.lift_of (signInvariant G) V)) H

/-- The homomorphism `ν` is determined by its values on the classes of representations. -/
theorem signHom_unique
    (ν : contRepRing ℝ G →+ Additive ({H : Subgroup G // IsClosed (H : Set G)} → ℤˣ))
    (h : ∀ (V : ContFDRep ℝ G) H, Additive.toMul (ν (SplitK0.of V)) H =
      (-1) ^ finrank ℝ (repFixedSpace V.obj.ρ H.1)) : ν = signHom G :=
  SplitK0.hom_ext fun V => Additive.toMul.injective (funext fun H =>
    (h V H).trans (signHom_of G V H).symm)

end SignHom

end TopComb
