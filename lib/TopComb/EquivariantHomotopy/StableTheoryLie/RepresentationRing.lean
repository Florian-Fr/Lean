module

public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationGroup

/-!
# The representation ring of a topological group

Let `G` be a topological group. The degrees of a stable equivariant homology theory of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (6.8), p. 144–145, use a homomorphism `R(G) → A` on the
representation ring `R(G)`. This module shows that the Grothendieck group
`(AdmissibleReps.continuous G).RepGroup` of the isomorphism classes of continuous complex
representations is the additive group of `R(G)`, where `R(G)` is `TauCeti.contRepRing ℂ G`, the
split Grothendieck ring of the category of continuous representations of finite dimension:
`TopComb.AdmissibleReps.contRepRingEquiv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v

namespace TopComb

open ComplexRep

namespace AdmissibleReps

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The linear map of a morphism of continuous representations. -/
def contLinearMap {X Y : ContFDRep ℂ G} (φ : X ⟶ Y) : X.obj →ₗ[ℂ] Y.obj := φ.hom.hom.hom.hom

theorem contLinearMap_smul {X Y : ContFDRep ℂ G} (φ : X ⟶ Y) (g : G) (x : X.obj) :
    contLinearMap φ (X.obj.ρ g x) = Y.obj.ρ g (contLinearMap φ x) :=
  LinearMap.congr_fun (FDRep.hom_hom_hom_comm φ.hom g) x

theorem contLinearMap_comp {X Y Z : ContFDRep ℂ G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.obj) :
    contLinearMap (φ ≫ ψ) x = contLinearMap ψ (contLinearMap φ x) := rfl

/-- The linear isomorphism of an isomorphism of continuous representations. -/
def contIsoEquiv {X Y : ContFDRep ℂ G} (i : X ≅ Y) : X.obj ≃ₗ[ℂ] Y.obj :=
  .ofLinearMap (contLinearMap i.hom) (contLinearMap i.inv)
    (LinearMap.ext fun y ↦ (contLinearMap_comp i.inv i.hom y).symm.trans
      (by rw [i.inv_hom_id]; rfl))
    (LinearMap.ext fun x ↦ (contLinearMap_comp i.hom i.inv x).symm.trans
      (by rw [i.hom_inv_id]; rfl))

/-- The direct sum of two continuous representations as the product of the vector spaces. -/
def contBiprodEquiv (X Y : ContFDRep ℂ G) : (X ⊞ Y).obj ≃ₗ[ℂ] X.obj × Y.obj :=
  .ofLinearMap ((contLinearMap (biprod.fst : X ⊞ Y ⟶ X)).prod (contLinearMap biprod.snd))
    ((contLinearMap (biprod.inl : X ⟶ X ⊞ Y)).coprod (contLinearMap biprod.inr))
    (LinearMap.ext fun p ↦ by
      have h1 : contLinearMap ((biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.fst) p.1 = p.1 := by
        rw [biprod.inl_fst]; rfl
      have h2 : contLinearMap ((biprod.inr : Y ⟶ X ⊞ Y) ≫ biprod.fst) p.2 = 0 := by
        rw [biprod.inr_fst]; rfl
      have h3 : contLinearMap ((biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.snd) p.1 = 0 := by
        rw [biprod.inl_snd]; rfl
      have h4 : contLinearMap ((biprod.inr : Y ⟶ X ⊞ Y) ≫ biprod.snd) p.2 = p.2 := by
        rw [biprod.inr_snd]; rfl
      rw [contLinearMap_comp] at h1 h2 h3 h4
      refine Prod.ext ?_ ?_
      · exact ((contLinearMap _).map_add _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (add_zero _))
      · exact ((contLinearMap _).map_add _ _).trans ((congrArg₂ (· + ·) h3 h4).trans (zero_add _)))
    (LinearMap.ext fun z ↦ by
      have h : contLinearMap (biprod.fst ≫ (biprod.inl : X ⟶ X ⊞ Y) + biprod.snd ≫ biprod.inr) z =
          z := by
        rw [biprod.total]; rfl
      exact h)

theorem contBiprodEquiv_smul (X Y : ContFDRep ℂ G) (g : G) (z : (X ⊞ Y).obj) :
    contBiprodEquiv X Y ((X ⊞ Y).obj.ρ g z) =
      (X.obj.ρ g (contBiprodEquiv X Y z).1, Y.obj.ρ g (contBiprodEquiv X Y z).2) :=
  Prod.ext (contLinearMap_smul biprod.fst g z) (contLinearMap_smul biprod.snd g z)

/-- A continuous representation in the sense of `TopComb.ComplexRep` as an object of the category of
continuous representations. -/
def toContFDRep {V : ComplexRep G} (hV : V ∈ continuous G) : ContFDRep ℂ G :=
  ⟨FDRep.of (Representation.ofDistribMulAction ℂ G V), FDRep.isContinuous_iff.2 fun f _ ↦
    have := mem_continuous_iff.1 hV
    (LinearMap.continuous_of_finiteDimensional f).comp (continuous_id.fun_smul continuous_const)⟩

/-- Each continuous representation is isomorphic to a representation in the sense of
`TopComb.ComplexRep`, which is continuous. -/
theorem exists_contModel (X : ContFDRep ℂ G) : ∃ V : ComplexRep G, V ∈ continuous G ∧
    ∃ e : X.obj ≃ₗ[ℂ] V, ∀ g x, e (X.obj.ρ g x) = g • e x := by
  let _ : DistribMulAction G X.obj :=
    { smul := fun g v ↦ X.obj.ρ g v
      one_smul := fun v ↦ congrArg (fun f : Module.End ℂ X.obj ↦ f v) X.obj.ρ.map_one
      mul_smul := fun g h v ↦ congrArg (fun f : Module.End ℂ X.obj ↦ f v) (X.obj.ρ.map_mul g h)
      smul_zero := fun g ↦ (X.obj.ρ g).map_zero
      smul_add := fun g ↦ (X.obj.ρ g).map_add }
  have : SMulCommClass G ℂ X.obj := ⟨fun g z v ↦ (X.obj.ρ g).map_smul z v⟩
  obtain ⟨M, e, he⟩ := exists_complexModule G X.obj
  refine ⟨⟨M.Space⟩, mem_continuous_iff.2 ⟨?_⟩, e, he⟩
  let b := Module.finBasis ℂ M.Space
  have h1 : ∀ v : M.Space, Continuous fun g : G ↦ g • v := fun v ↦ by
    have h : (fun g : G ↦ g • v) = fun g ↦ ∑ i, b.repr (g • v) i • b i :=
      funext fun g ↦ (b.sum_repr _).symm
    rw [h]
    refine continuous_finsetSum _ fun i _ ↦ Continuous.fun_smul ?_ continuous_const
    refine (FDRep.isContinuous_iff.1 X.property (b.coord i ∘ₗ e.toLinearMap)
        (e.symm v)).congr fun g ↦ ?_
    change b.coord i (e (g • e.symm v)) = b.repr (g • v) i
    rw [he, e.apply_symm_apply]
    rfl
  have h2 : (fun p : G × M.Space ↦ p.1 • p.2) = fun p ↦ ∑ i, b.coord i p.2 • p.1 • b i := by
    refine funext fun p ↦ ?_
    conv_lhs => rw [← b.sum_repr p.2]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  change Continuous fun p : G × M.Space ↦ p.1 • p.2
  rw [h2]
  exact continuous_finsetSum _ fun i _ ↦ ((LinearMap.continuous_of_finiteDimensional _).comp
    continuous_snd).fun_smul ((h1 (b i)).comp continuous_fst)

/-- The class of a continuous representation in the Grothendieck group. -/
def contClass (X : ContFDRep ℂ G) : (continuous G).RepGroup :=
  classOf (exists_contModel X).choose_spec.1

theorem contClass_eq (X : ContFDRep ℂ G) {V : ComplexRep G} (hV : V ∈ continuous G)
    (e : X.obj ≃ₗ[ℂ] V) (he : ∀ g x, e (X.obj.ρ g x) = g • e x) : contClass X = classOf hV := by
  obtain ⟨e', he'⟩ := (exists_contModel X).choose_spec.2
  refine classOf_congr ⟨e'.symm.trans e, fun g u ↦ ?_⟩ _ _
  have h : e'.symm (g • u) = X.obj.ρ g (e'.symm u) := by
    rw [LinearEquiv.symm_apply_eq, he', LinearEquiv.apply_symm_apply]
  exact (congrArg e h).trans (he g _)

/-- The homomorphism from the representation ring to the Grothendieck group of the isomorphism
classes of continuous representations. -/
def contRepRingHom : contRepRing ℂ G →+ (continuous G).RepGroup :=
  SplitK0.lift
    { obj := contClass
      map_iso := fun X Y i ↦ by
        obtain ⟨V, hV, e, he⟩ := exists_contModel Y
        rw [contClass_eq Y hV e he]
        exact contClass_eq X hV ((contIsoEquiv i).trans e) fun g x ↦
          (congrArg e (contLinearMap_smul i.hom g x)).trans (he g _)
      map_biprod := fun X Y ↦ by
        obtain ⟨U, hU, e, he⟩ := exists_contModel X
        obtain ⟨V, hV, e', he'⟩ := exists_contModel Y
        rw [contClass_eq X hU e he, contClass_eq Y hV e' he', ← classOf_prod hU hV (prod_mem hU hV)]
        exact contClass_eq _ (V := U.prod V) _ ((contBiprodEquiv X Y).trans (e.prodCongr e'))
          fun g z ↦ (congrArg (e.prodCongr e') (contBiprodEquiv_smul X Y g z)).trans
            (Prod.ext (he g _) (he' g _)) }

@[simp]
theorem contRepRingHom_of (X : ContFDRep ℂ G) : contRepRingHom (SplitK0.of X) = contClass X :=
  SplitK0.lift_of _ X

theorem contClass_toContFDRep {V : ComplexRep G} (hV : V ∈ continuous G) :
    contClass (toContFDRep hV) = classOf hV :=
  contClass_eq _ hV (LinearEquiv.refl ℂ V) fun _ _ ↦ rfl

theorem bijective_contRepRingHom : Function.Bijective (contRepRingHom (G := G)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have : HasZeroObject (ContFDRep ℂ G) := ⟨⟨_, ContFDRep.isZero_ofContRepresentation
        (V := PUnit.{1})
      (.ofMonoidHom (1 : G →* (PUnit.{1} →L[ℂ] PUnit.{1}))) continuous_const⟩⟩
    obtain ⟨X, Y, rfl⟩ := SplitK0.exists_eq_sub x
    obtain ⟨U, hU, e, he⟩ := exists_contModel X
    obtain ⟨V, hV, e', he'⟩ := exists_contModel Y
    rw [map_sub, contRepRingHom_of, contRepRingHom_of, sub_eq_zero, contClass_eq X hU e he,
      contClass_eq Y hV e' he', classOf_eq_iff] at hx
    obtain ⟨W, hW, k, hk⟩ := hx
    let Z := toContFDRep hW
    let a : (Z ⊞ X).obj ≃ₗ[ℂ] W × U := (contBiprodEquiv Z X).trans
        ((LinearEquiv.refl ℂ W).prodCongr e)
    let b : (Z ⊞ Y).obj ≃ₗ[ℂ] W × V := (contBiprodEquiv Z Y).trans
        ((LinearEquiv.refl ℂ W).prodCongr e')
    have ha : ∀ g z, a ((Z ⊞ X).obj.ρ g z) = g • a z := fun g z ↦
      (congrArg ((LinearEquiv.refl ℂ W).prodCongr e) (contBiprodEquiv_smul Z X g z)).trans
        (Prod.ext rfl (he g _))
    have hb : ∀ g z, b ((Z ⊞ Y).obj.ρ g z) = g • b z := fun g z ↦
      (congrArg ((LinearEquiv.refl ℂ W).prodCongr e') (contBiprodEquiv_smul Z Y g z)).trans
        (Prod.ext rfl (he' g _))
    let k' : (W × U) ≃ₗ[ℂ] W × V := k
    have hi : Nonempty (Z ⊞ X ≅ Z ⊞ Y) :=
      ⟨ObjectProperty.isoMk _ (LinearEquiv.toFDRepIso (a.trans (k'.trans b.symm)) fun g z ↦ by
        change b.symm (k' (a _)) = _
        rw [ha, LinearEquiv.symm_apply_eq]
        refine (hk g (a z)).trans (Eq.trans ?_ (hb g _).symm)
        exact congrArg (g • ·) (b.apply_symm_apply _).symm)⟩
    have h := SplitK0.of_congr hi.some
    rw [SplitK0.of_biprod, SplitK0.of_biprod] at h
    exact sub_eq_zero.2 (add_left_cancel h)
  · intro x
    obtain ⟨U, V, hU, hV, rfl⟩ := exists_eq_classOf_sub x
    refine ⟨SplitK0.of (toContFDRep hU) - SplitK0.of (toContFDRep hV), ?_⟩
    rw [map_sub, contRepRingHom_of, contRepRingHom_of, contClass_toContFDRep, contClass_toContFDRep]

/-- **The representation ring `R(G)` of a topological group**, in particular of a compact Lie group:
its additive group is the Grothendieck group of the isomorphism classes of continuous complex
representations. -/
def contRepRingEquiv : contRepRing ℂ G ≃+ (continuous G).RepGroup :=
  .ofBijective contRepRingHom bijective_contRepRingHom

/-- The isomorphism carries the class of a representation to its class. -/
theorem contRepRingEquiv_of_toContFDRep {V : ComplexRep G} (hV : V ∈ continuous G) :
    contRepRingEquiv (SplitK0.of (toContFDRep hV)) = classOf hV :=
  (contRepRingHom_of _).trans (contClass_toContFDRep hV)

end AdmissibleReps

end TopComb
