module

public import TopComb.KTheory.EquivariantThom.ThomIsomorphism

/-!
# Naturality of the line bundles over spaces of lines

Let `φ : H → G` be a homomorphism of groups, let `W` and `W'` be unitary representations of `H` and
`G`, and let `e : W → W'` be a linear isometric isomorphism which is equivariant along `φ`. The
pullback of the `i`-th line bundle over the space of the lines in `W'` along the induced map of the
spaces of lines is the `i`-th line bundle over the space of the lines in `W`
(`TopComb.EquivariantThom.nonempty_iso_resPull_lineBundle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical MonoidalCategory ComplexConjugate InnerProductSpace

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization UnitSphere

universe u u'

/-! ### The operators between the spaces of monomials -/

section Operators

variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℂ W''] [FiniteDimensional ℂ W'']

/-- The operator `v ↦ ⟨dᵢ(s), v⟩ mᵢ(t)` for unit vectors `s` and `t` of two hermitian spaces. -/
def crossOp (i : ℕ) (s : UnitSphere W) (t : UnitSphere W') :
    (Exponents W i → ℂ) →L[ℂ] (Exponents W' i → ℂ) := lineMap i t ∘L lineForm i s

theorem crossOp_comp (i : ℕ) (s : UnitSphere W) (t t' : UnitSphere W') (r : UnitSphere W'') :
    crossOp i t r ∘L crossOp i s t' = ⟪(t' : W'), (t : W')⟫_ℂ ^ i • crossOp i s r := by
  calc _ = lineMap i r ∘L (lineForm i t ∘L lineMap i t') ∘L lineForm i s := rfl
    _ = _ := by
      rw [lineForm_comp_lineMap]
      ext1 v
      exact (lineMap i r).map_smul _ _

theorem crossOp_comp_self (i : ℕ) (s : UnitSphere W) (t : UnitSphere W') (r : UnitSphere W'') :
    crossOp i t r ∘L crossOp i s t = crossOp i s r := by
  rw [crossOp_comp, inner_coe_self, one_pow, one_smul]

theorem crossOp_of_eq_smul {s s' : UnitSphere W} {t t' : UnitSphere W'} {c : ℂ} (hc : ‖c‖ = 1)
    (h : (s : W) = c • (s' : W)) (h' : (t : W') = c • (t' : W')) (i : ℕ) :
    crossOp i s t = crossOp i s' t' := by
  ext1 v
  have h2 : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    simp
  change lineForm i s v • lineVec i t = lineForm i s' v • lineVec i t'
  rw [lineVec_of_eq_smul h', lineForm_of_eq_smul h, _root_.smul_apply, smul_smul, smul_eq_mul,
    mul_right_comm, ← mul_pow, mul_comm c, h2, one_pow, one_mul]

variable [Nontrivial W] [Nontrivial W']

theorem continuous_crossOp (i : ℕ) :
    Continuous fun p : UnitSphere W × UnitSphere W' ↦ crossOp i p.1 p.2 :=
  ((continuous_lineMap i).comp continuous_snd).clm_comp
    ((continuous_lineForm i).comp continuous_fst)

end Operators

/-! ### Isomorphisms given by matrix families -/

theorem comp_three_naturality {C : Type*} [Category* C] {A B D E : C} {a : A ⟶ A} {b : B ⟶ B}
    {c : D ⟶ D} {d : E ⟶ E} {p p' : A ⟶ B} {q q' : B ⟶ D} {r r' : D ⟶ E} (h1 : a ≫ p' = p ≫ b)
    (h2 : b ≫ q' = q ≫ c) (h3 : c ≫ r' = r ≫ d) :
    a ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ d := by
  rw [reassoc_of% h1, reassoc_of% h2, h3]
  simp only [Category.assoc]

theorem comp_eq_of_retract {C : Type*} [Category* C] {A B M M' : C} {pi : A ⟶ M'} {pr : M' ⟶ A}
    {qi : B ⟶ M} {qr : M ⟶ B} {t : M' ⟶ M} {t' : M ⟶ M'} {u : A ⟶ A} (h1 : pi ≫ pr = u)
    (h2 : t ≫ (qr ≫ qi) ≫ t' = pr ≫ pi) (h3 : u ≫ u = u) :
    (pi ≫ t ≫ qr) ≫ qi ≫ t' ≫ pr = u := by
  calc _ = pi ≫ (t ≫ (qr ≫ qi) ≫ t') ≫ pr := by simp only [Category.assoc]
    _ = (pi ≫ pr) ≫ pi ≫ pr := by rw [h2]; simp only [Category.assoc]
    _ = u := by rw [h1, h3]

theorem idem_comp_three {C : Type*} [Category* C] {A B D E : C} {a : A ⟶ A} {p : A ⟶ B} {q : B ⟶ D}
    {r : D ⟶ E} (h : a ≫ p = p) : a ≫ p ≫ q ≫ r = p ≫ q ≫ r := by rw [reassoc_of% h]

theorem three_comp_idem {C : Type*} [Category* C] {A B D E : C} {a : E ⟶ E} {p : A ⟶ B} {q : B ⟶ D}
    {r : D ⟶ E} (h : r ≫ a = r) : (p ≫ q ≫ r) ≫ a = p ≫ q ≫ r := by
  rw [Category.assoc, Category.assoc, h]

/-- Two bundles are isomorphic if there are mutually inverse equivariant matrix families. -/
theorem nonempty_iso_of_matrices {G : Type u} [Group G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] {E F : ContinuousBundle G X} (f : X → (E.ambient.V ⟶ F.ambient.V))
    (f' : X → (F.ambient.V ⟶ E.ambient.V))
    (hf : ∀ g x, actionHom E.ambient g ≫ f (g • x) = f x ≫ actionHom F.ambient g)
    (hf' : ∀ g x, actionHom F.ambient g ≫ f' (g • x) = f' x ≫ actionHom E.ambient g)
    (hc : MatrixContinuous f) (hc' : MatrixContinuous f') (h1 : ∀ x, idemFun E x ≫ f x = f x)
    (h2 : ∀ x, f x ≫ idemFun F x = f x) (h3 : ∀ x, idemFun F x ≫ f' x = f' x)
    (h4 : ∀ x, f' x ≫ idemFun E x = f' x) (h5 : ∀ x, f x ≫ f' x = idemFun E x)
    (h6 : ∀ x, f' x ≫ f x = idemFun F x) : Nonempty (E ≅ F) := by
  let a : E ⟶ F := homOfAmbientFun f hf hc
  let a' : F ⟶ E := homOfAmbientFun f' hf' hc'
  have ha (y) : ambientFun a y = f y := ambientFun_homOfAmbientFun _ hf _ h1 h2 y
  have ha' (y) : ambientFun a' y = f' y := ambientFun_homOfAmbientFun _ hf' _ h3 h4 y
  refine ⟨⟨a, a', ambientFun_injective fun y ↦ ?_, ambientFun_injective fun y ↦ ?_⟩⟩
  · rw [ambientFun_comp_apply, ha, ha', h5]
    rfl
  · rw [ambientFun_comp_apply, ha, ha', h6]
    rfl

/-! ### The induced map of the spaces of lines -/

section Lines

variable {G : Type u} [Group G] {H : Type u'} [Group H] {φ : H →* G} {W W' : Type}
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (e : W ≃ₗᵢ[ℂ] W')

/-- The map of the unit spheres given by an isometry. -/
def isoSphere (s : UnitSphere W) : UnitSphere W' := UnitSphere.mk (e s) (by
  rw [e.norm_map, norm_coe])

theorem coe_isoSphere (s : UnitSphere W) : (isoSphere e s : W') = e s := rfl

theorem continuous_isoSphere : Continuous (isoSphere e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

theorem mk_isoSphere_eq {s t : UnitSphere W} (h : ProjSpace.mk s = ProjSpace.mk t) :
    ProjSpace.mk (isoSphere e s) = ProjSpace.mk (isoSphere e t) := by
  obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 (ProjSpace.mk_eq_iff.1 h)
  exact ProjSpace.mk_eq_iff.2 (lineProjection_eq_iff_smul.2 ⟨c, hc, by
    rw [coe_isoSphere, coe_isoSphere, h1, map_smul]⟩)

/-- The map of the spaces of lines given by an isometry. -/
def isoProj : ProjSpace W → ProjSpace W' :=
  Quotient.lift (fun s ↦ ProjSpace.mk (isoSphere e s)) fun _ _ h ↦
    mk_isoSphere_eq e (Quotient.sound h)

theorem isoProj_mk (s : UnitSphere W) :
    isoProj e (ProjSpace.mk s) = ProjSpace.mk (isoSphere e s) := rfl

theorem continuous_isoProj : Continuous (isoProj e) :=
  (ProjSpace.continuous_mk.comp (continuous_isoSphere e)).quotient_lift _

variable [DistribMulAction H W] [SMulCommClass H ℂ W] [IsIsometricSMul H W]
  [DistribMulAction G W'] [SMulCommClass G ℂ W'] [IsIsometricSMul G W']
  (he : ∀ (h : H) (w : W), e (h • w) = φ h • e w)

include he in
theorem isoSphere_smul (h : H) (s : UnitSphere W) :
    isoSphere e (h • s) = φ h • isoSphere e s := UnitSphere.ext (he h s)

/-- The equivariant map of the spaces of lines. -/
def projMap : ProjSpace W →ₑ[φ] ProjSpace W' := ⟨isoProj e, fun h x ↦ by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
  exact congrArg ProjSpace.mk (isoSphere_smul e he h s)⟩

theorem continuous_projMap : Continuous (projMap e he) := continuous_isoProj e

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']

/-- The operators from the monomials on `W` to the monomials on `W'` over the space of lines. -/
def isoOp (i : ℕ) : ProjSpace W → (Exponents W i → ℂ) →L[ℂ] (Exponents W' i → ℂ) :=
  Quotient.lift (fun s ↦ crossOp i s (isoSphere e s)) fun s t h ↦ by
    obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 h
    exact crossOp_of_eq_smul hc h1 (by rw [coe_isoSphere, coe_isoSphere, h1, map_smul]) i

/-- The operators from the monomials on `W'` to the monomials on `W` over the space of lines. -/
def isoOpInv (i : ℕ) : ProjSpace W → (Exponents W' i → ℂ) →L[ℂ] (Exponents W i → ℂ) :=
  Quotient.lift (fun s ↦ crossOp i (isoSphere e s) s) fun s t h ↦ by
    obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 h
    exact crossOp_of_eq_smul hc (by rw [coe_isoSphere, coe_isoSphere, h1, map_smul]) h1 i

theorem isoOpInv_comp_isoOp (i : ℕ) (y : ProjSpace W) :
    isoOpInv e i y ∘L isoOp e i y = lineIdem i y := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact crossOp_comp_self i s (isoSphere e s) s

theorem isoOp_comp_isoOpInv (i : ℕ) (y : ProjSpace W) :
    isoOp e i y ∘L isoOpInv e i y = lineIdem i (isoProj e y) := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact crossOp_comp_self i (isoSphere e s) s (isoSphere e s)

theorem isoOp_comp_lineIdem (i : ℕ) (y : ProjSpace W) :
    isoOp e i y ∘L lineIdem i y = isoOp e i y := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact crossOp_comp_self i s s (isoSphere e s)

theorem lineIdem_comp_isoOpInv (i : ℕ) (y : ProjSpace W) :
    lineIdem i y ∘L isoOpInv e i y = isoOpInv e i y := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  exact crossOp_comp_self i (isoSphere e s) s s

variable [Nontrivial W] [Nontrivial W']

theorem continuous_isoOp (i : ℕ) : Continuous (isoOp e i) :=
  ((continuous_crossOp i).comp (continuous_id.prodMk (continuous_isoSphere e))).quotient_lift _

theorem continuous_isoOpInv (i : ℕ) : Continuous (isoOpInv e i) :=
  ((continuous_crossOp i).comp ((continuous_isoSphere e).prodMk continuous_id)).quotient_lift _

include he in
theorem actionHom_isoOp (i : ℕ) (h : H) (y : ProjSpace W) :
    actionHom (dualRep H (UnitSphere W) i) h ≫ ofOp (isoOp e i (h • y)) =
      ofOp (isoOp e i y) ≫ actionHom (dualRep G (UnitSphere W') i) (φ h) := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  change _ ≫ ofOp (lineForm i (h • s)) ≫ ofOp (lineMap i (isoSphere e (h • s))) =
    (ofOp (lineForm i s) ≫ ofOp (lineMap i (isoSphere e s))) ≫ _
  rw [isoSphere_smul e he]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (actionHom_lineForm i h s)).trans ?_)
  exact (congrArg (_ ≫ ·) (lineMap_actionHom i (φ h) _).symm).trans (Category.assoc _ _ _).symm

include he in
theorem actionHom_isoOpInv (i : ℕ) (h : H) (y : ProjSpace W) :
    actionHom (dualRep G (UnitSphere W') i) (φ h) ≫ ofOp (isoOpInv e i (h • y)) =
      ofOp (isoOpInv e i y) ≫ actionHom (dualRep H (UnitSphere W) i) h := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
  change _ ≫ ofOp (lineForm i (isoSphere e (h • s))) ≫ ofOp (lineMap i (h • s)) =
    (ofOp (lineForm i (isoSphere e s)) ≫ ofOp (lineMap i s)) ≫ _
  rw [isoSphere_smul e he]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (actionHom_lineForm i (φ h) _)).trans ?_)
  exact (congrArg (_ ≫ ·) (lineMap_actionHom i h s).symm).trans (Category.assoc _ _ _).symm

/-- **Naturality of the line bundles** for isometries along homomorphisms of groups. -/
theorem nonempty_iso_resPull_lineBundle (i : ℕ) : Nonempty
    ((resPull (projMap e he) (continuous_projMap e he)).obj (lineBundle G W' i) ≅
      lineBundle H W i) := by
  let P := linePresentation G W' i
  let Q := linePresentation H W i
  let m := isoProj e
  let M := FGModuleCat.of ℂ (Exponents W i → ℂ)
  let M' := FGModuleCat.of ℂ (Exponents W' i → ℂ)
  let pi (y : ProjSpace W') : P.bundle.ambient.V ⟶ M' := ambientFun P.incl y
  let pr (y : ProjSpace W') : M' ⟶ P.bundle.ambient.V := ambientFun P.proj y
  let qi (y : ProjSpace W) : Q.bundle.ambient.V ⟶ M := ambientFun Q.incl y
  let qr (y : ProjSpace W) : M ⟶ Q.bundle.ambient.V := ambientFun Q.proj y
  have hm (h : H) (y) : m (h • y) = φ h • m y := (projMap e he).map_smul' h y
  have hP (y) : pr y ≫ pi y = ofOp (lineIdem i y) :=
    (ambientFun_comp_apply _ _ _).symm.trans (P.proj_incl y)
  have hQ (y) : qr y ≫ qi y = ofOp (lineIdem i y) :=
    (ambientFun_comp_apply _ _ _).symm.trans (Q.proj_incl y)
  have hP' (y) : pi y ≫ pr y = idemFun P.bundle y :=
    (ambientFun_comp_apply _ _ _).symm.trans (congrArg (ambientFun · y) P.incl_proj)
  have hQ' (y) : qi y ≫ qr y = idemFun Q.bundle y :=
    (ambientFun_comp_apply _ _ _).symm.trans (congrArg (ambientFun · y) Q.incl_proj)
  have k1 (y) : ofOp (isoOpInv e i y) ≫ (qr y ≫ qi y) ≫ ofOp (isoOp e i y) =
      pr (m y) ≫ pi (m y) := by
    rw [hQ, hP]
    exact congrArg ofOp ((congrArg (· ∘L isoOpInv e i y) (isoOp_comp_lineIdem e i y)).trans
      (isoOp_comp_isoOpInv e i y))
  have k2 (y) : ofOp (isoOp e i y) ≫ (pr (m y) ≫ pi (m y)) ≫ ofOp (isoOpInv e i y) =
      qr y ≫ qi y := by
    rw [hP, hQ]
    refine congrArg ofOp (?_ : (isoOpInv e i y ∘L lineIdem i (isoProj e y)) ∘L isoOp e i y = _)
    rw [← isoOp_comp_isoOpInv]
    calc _ = (isoOpInv e i y ∘L isoOp e i y) ∘L (isoOpInv e i y ∘L isoOp e i y) := rfl
      _ = _ := by rw [isoOpInv_comp_isoOp, lineIdem_comp_self]
  refine nonempty_iso_of_matrices
    (E := (resPull (projMap e he) (continuous_projMap e he)).obj (lineBundle G W' i))
    (F := lineBundle H W i)
    (fun y ↦ pi (m y) ≫ ofOp (isoOpInv e i y) ≫ qr y)
    (fun y ↦ qi y ≫ ofOp (isoOp e i y) ≫ pr (m y))
    (fun h y ↦ ?_) (fun h y ↦ ?_) ?_ ?_ (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun y ↦ ?_) (fun y ↦ ?_)
  · have h1 := ambientFun_naturality P.incl (φ h) (m y)
    rw [← hm] at h1
    exact comp_three_naturality h1 (actionHom_isoOpInv e he i h y)
      (ambientFun_naturality Q.proj h y)
  · have h3 := ambientFun_naturality P.proj (φ h) (m y)
    rw [← hm] at h3
    exact comp_three_naturality (ambientFun_naturality Q.incl h y) (actionHom_isoOp e he i h y) h3
  · exact ((matrixContinuous_ambientFun P.incl).pull (continuous_isoProj e)).comp
      ((matrixContinuous_ofOp (continuous_isoOpInv e i)).comp (matrixContinuous_ambientFun Q.proj))
  · exact (matrixContinuous_ambientFun Q.incl).comp
      ((matrixContinuous_ofOp (continuous_isoOp e i)).comp
        ((matrixContinuous_ambientFun P.proj).pull (continuous_isoProj e)))
  · exact idem_comp_three (idemFun_comp_ambientFun P.incl (m y))
  · exact three_comp_idem (ambientFun_comp_idemFun Q.proj y)
  · exact idem_comp_three (idemFun_comp_ambientFun Q.incl y)
  · exact three_comp_idem (ambientFun_comp_idemFun P.proj (m y))
  · exact comp_eq_of_retract (hP' (m y)) (k1 y) (idemFun_idem _ _)
  · exact comp_eq_of_retract (hQ' y) (k2 y) (idemFun_idem _ _)

end Lines

end TopComb.EquivariantThom
