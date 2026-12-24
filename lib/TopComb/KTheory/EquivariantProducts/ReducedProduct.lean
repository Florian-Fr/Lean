module

public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres
public import TopComb.KTheory.EquivariantProducts.SmashQuotient
public import TopComb.KTheory.EquivariantStable.SelfMapCoefficients

/-!
# The external product of the reduced equivariant K-groups

Let `A` and `B` be pointed compact Hausdorff `G`-spaces, for a finite group `G`. The external
product of bundles gives an `R(G)`-bilinear map (`TopComb.smashK`)

  `K̃_G(A) × K̃_G(B) → K̃_G(A ∧ B)`, `(a, b) ↦ a ⊠ b`.

The element `a ⊠ b` is characterized by its pullback `pr₁^* a · pr₂^* b` to `A × B`
(`TopComb.pull_smashK`). The product is natural (`TopComb.reducedKMap_smashK`), commutative
(`TopComb.reducedKMap_swapHom_smashK`) and associative (`TopComb.reducedKMap_assocHom_smashK`).

The periodicity isomorphism `K̃_G(Y) ≅ K̃_G(S² ∧ Y)` is the product with the Bott class of `S²`
(`TopComb.bottEquiv_eq_smashK`), and the Thom isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` of a complex
representation `V` is the product with the Bott class of `S^V`
(`TopComb.complexThom_eq_smashK`). Therefore both isomorphisms are compatible with products.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval OnePoint

universe u v u₁ u₂ u₃

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom
open KTheory (Sphere2)

variable {G : Type u} [Group G]

/-! ### The external product of the unreduced groups -/

section Unreduced

variable (G) (X : Type u₁) [TopologicalSpace X] [MulAction G X] (Y : Type u₂) [TopologicalSpace Y]
  [MulAction G Y]

/-- The projection `X × Y → X`. -/
def fstHom : X × Y →[G] X := ⟨Prod.fst, fun _ _ ↦ rfl⟩

/-- The projection `X × Y → Y`. -/
def sndHom : X × Y →[G] Y := ⟨Prod.snd, fun _ _ ↦ rfl⟩

theorem continuous_fstHom : Continuous (fstHom G X Y) := continuous_fst

theorem continuous_sndHom : Continuous (sndHom G X Y) := continuous_snd

/-- **The external product** `K_G(X) × K_G(Y) → K_G(X × Y)`, `(a, b) ↦ pr₁^* a · pr₂^* b`. -/
def prodK : ContinuousK G X →ₗ[repRing ℂ G] ContinuousK G Y →ₗ[repRing ℂ G]
    ContinuousK G (X × Y) :=
  (LinearMap.mul (repRing ℂ G) (ContinuousK G (X × Y))).compl₁₂
    (pullContinuousKAlg (fstHom G X Y) (continuous_fstHom G X Y)).toLinearMap
    (pullContinuousKAlg (sndHom G X Y) (continuous_sndHom G X Y)).toLinearMap

variable {G X Y}

theorem prodK_apply (a : ContinuousK G X) (b : ContinuousK G Y) :
    prodK G X Y a b = pullContinuousK (fstHom G X Y) (continuous_fstHom G X Y) a *
      pullContinuousK (sndHom G X Y) (continuous_sndHom G X Y) b := rfl

/-- The pullback of an external product along a map to `X × Y` is the product of the pullbacks. -/
theorem pull_prodK {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {h : Z →[G] X × Y}
    {hh : Continuous h} {f : Z →[G] X} (hf : Continuous f) {g : Z →[G] Y} (hg : Continuous g)
    (h1 : ∀ z, (h z).1 = f z) (h2 : ∀ z, (h z).2 = g z) (a : ContinuousK G X)
    (b : ContinuousK G Y) :
    pullContinuousK h hh (prodK G X Y a b) = pullContinuousK f hf a * pullContinuousK g hg b := by
  rw [prodK_apply, map_mul]
  exact congrArg₂ (· * ·) (pull_pull h1 a) (pull_pull h2 b)

end Unreduced

/-! ### The external product of the reduced groups -/

section Reduced

variable [Finite G] {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G} (hA : IsCompactT2 A)
  (hB : IsCompactT2 B)
include hA hB

theorem exists_smashK (a : reducedContinuousK A) (b : reducedContinuousK B) :
    ∃ z : reducedContinuousK (A.smash B),
      pullContinuousK (smashQuot A B) (continuous_smashQuot A B) z.1 = prodK G A B a.1 b.1 := by
  refine exists_pull_smashQuot_eq hA hB ?_ ?_
  · refine (pull_prodK (f := .id G) continuous_id
      (g := (baseMap B).comp (⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩ : A →[G] PUnit.{1}))
      continuous_const (fun _ ↦ rfl) (fun _ ↦ rfl) _ _).trans ?_
    rw [pullContinuousK_comp _ continuous_const _ continuous_const, mem_reducedContinuousK.1 b.2,
      map_zero, mul_zero]
  · refine (pull_prodK (f := (baseMap A).comp (⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩ :
      B →[G] PUnit.{1})) continuous_const (g := .id G) continuous_id (fun _ ↦ rfl) (fun _ ↦ rfl)
        _ _).trans ?_
    rw [pullContinuousK_comp _ continuous_const _ continuous_const, mem_reducedContinuousK.1 a.2,
      map_zero, zero_mul]

/-- **The external product** `K̃_G(A) × K̃_G(B) → K̃_G(A ∧ B)`, `(a, b) ↦ a ⊠ b`. -/
def smashK : reducedContinuousK A →ₗ[repRing ℂ G] reducedContinuousK B →ₗ[repRing ℂ G]
    reducedContinuousK (A.smash B) :=
  LinearMap.mk₂ _ (fun a b ↦ (exists_smashK hA hB a b).choose)
    (fun a a' b ↦ pull_smashQuot_injective hA hB <| by
      refine (exists_smashK hA hB (a + a') b).choose_spec.trans (Eq.trans ?_ (map_add _ _ _).symm)
      rw [(exists_smashK hA hB a b).choose_spec, (exists_smashK hA hB a' b).choose_spec]
      exact LinearMap.map_add₂ _ _ _ _)
    (fun r a b ↦ pull_smashQuot_injective hA hB <| by
      refine (exists_smashK hA hB (r • a) b).choose_spec.trans
        (Eq.trans ?_ (EquivariantStable.pull_smul _ _ _ _).symm)
      rw [(exists_smashK hA hB a b).choose_spec]
      exact LinearMap.map_smul₂ _ _ _ _)
    (fun a b b' ↦ pull_smashQuot_injective hA hB <| by
      refine (exists_smashK hA hB a (b + b')).choose_spec.trans (Eq.trans ?_ (map_add _ _ _).symm)
      rw [(exists_smashK hA hB a b).choose_spec, (exists_smashK hA hB a b').choose_spec]
      exact map_add _ _ _)
    (fun r a b ↦ pull_smashQuot_injective hA hB <| by
      refine (exists_smashK hA hB a (r • b)).choose_spec.trans
        (Eq.trans ?_ (EquivariantStable.pull_smul _ _ _ _).symm)
      rw [(exists_smashK hA hB a b).choose_spec]
      exact map_smul _ _ _)

/-- The pullback of `a ⊠ b` to `A × B` is `pr₁^* a · pr₂^* b`. -/
theorem pull_smashK (a : reducedContinuousK A) (b : reducedContinuousK B) :
    pullContinuousK (smashQuot A B) (continuous_smashQuot A B) (smashK hA hB a b).1 =
      prodK G A B a.1 b.1 := (exists_smashK hA hB a b).choose_spec

/-- The element `a ⊠ b` is determined by its pullback to `A × B`. -/
theorem smashK_eq_iff (a : reducedContinuousK A) (b : reducedContinuousK B) (z) :
    smashK hA hB a b = z ↔ prodK G A B a.1 b.1 =
      pullContinuousK (smashQuot A B) (continuous_smashQuot A B) z.1 :=
  ⟨fun h ↦ by rw [← h, pull_smashK], fun h ↦ pull_smashQuot_injective hA hB
    ((pull_smashK hA hB a b).trans h)⟩

/-- The pullback of `a ⊠ b` along a map `x ↦ f(x) ∧ g(x)` is the product `f^* a · g^* b`. -/
theorem pull_smashK_diag {X : Type*} [TopologicalSpace X] [MulAction G X] {k : X →[G] A.smash B}
    {hk : Continuous k} {f : X →[G] A} (hf : Continuous f) {g : X →[G] B} (hg : Continuous g)
    (h : ∀ x, k x = smk (f x) (g x)) (a : reducedContinuousK A) (b : reducedContinuousK B) :
    pullContinuousK k hk (smashK hA hB a b).1 =
      pullContinuousK f hf a.1 * pullContinuousK g hg b.1 := by
  let d : X →[G] A × B := ⟨fun x ↦ (f x, g x), fun s x ↦ Prod.ext (f.map_smul s x)
    (g.map_smul s x)⟩
  have hd : Continuous d := hf.prodMk hg
  rw [← pull_prodK (h := d) (hh := hd) hf hg (fun _ ↦ rfl) (fun _ ↦ rfl), ← pull_smashK hA hB]
  exact (pull_pull (fun x ↦ (h x).symm) _).symm

/-- **The external products are natural.** -/
theorem reducedKMap_smashK {A' : PointedGSpace.{u₁} G} {B' : PointedGSpace.{u₂} G}
    (hA' : IsCompactT2 A') (hB' : IsCompactT2 B') (f : A ⟶ A') (g : B ⟶ B')
    (a : reducedContinuousK A') (b : reducedContinuousK B') :
    reducedKMap (smashHom f g) (smashK hA' hB' a b) =
      smashK hA hB (reducedKMap f a) (reducedKMap g b) := by
  refine ((smashK_eq_iff hA hB _ _ _).2 ?_).symm
  have h := pull_smashK_diag hA' hB' (k := (underlyingHom (smashHom f g)).comp (smashQuot A B))
    (hk := (continuous_underlyingHom _).comp (continuous_smashQuot A B))
    (f := (underlyingHom f).comp (fstHom G A B))
    ((continuous_underlyingHom f).comp (continuous_fstHom G A B))
    (g := (underlyingHom g).comp (sndHom G A B))
    ((continuous_underlyingHom g).comp (continuous_sndHom G A B)) (fun _ ↦ rfl) a b
  rw [pullContinuousK_comp (smashQuot A B) (continuous_smashQuot A B)
    (underlyingHom (smashHom f g)) (continuous_underlyingHom _),
    pullContinuousK_comp (fstHom G A B) (continuous_fstHom G A B) (underlyingHom f)
      (continuous_underlyingHom f), pullContinuousK_comp (sndHom G A B) (continuous_sndHom G A B)
        (underlyingHom g) (continuous_underlyingHom g)] at h
  exact h.symm

/-- **The external product is commutative**: the exchange `A ∧ B → B ∧ A` maps `b ⊠ a` to
`a ⊠ b`. -/
theorem reducedKMap_swapHom_smashK (a : reducedContinuousK A) (b : reducedContinuousK B) :
    (reducedKMap (Y := (A.smash B : PointedGSpace.{max u₁ u₂} G))
      (Y' := (B.smash A : PointedGSpace.{max u₁ u₂} G)) (swapHom A B)
        (smashK hB hA b a)) = smashK hA hB a b := by
  refine ((smashK_eq_iff hA hB _ _ _).2 ?_).symm
  have h := pull_smashK_diag hB hA (k := (underlyingHom (Y := (A.smash B :
      PointedGSpace.{max u₁ u₂} G)) (Y' := (B.smash A : PointedGSpace.{max u₁ u₂} G))
        (swapHom A B)).comp (smashQuot A B))
    (hk := (continuous_underlyingHom _).comp (continuous_smashQuot A B))
    (continuous_sndHom G A B) (continuous_fstHom G A B) (fun _ ↦ rfl) b a
  rw [prodK_apply, mul_comm, ← h]
  exact pullContinuousK_comp (smashQuot A B) (continuous_smashQuot A B) _ _ _

end Reduced

/-! ### Associativity -/

section Assoc

variable (T : PointedGSpace.{u₃} G) [LocallyCompactSpace T] (A : PointedGSpace.{u₁} G)
  (B : PointedGSpace.{u₂} G)

/-- The map `T ∧ (A ∧ B) → (T ∧ A) ∧ B`, for locally compact `T`. -/
def assocHom : (T.smash (A.smash B) : PointedGSpace.{max u₁ u₂ u₃} G) ⟶
    ((T.smash A).smash B : PointedGSpace.{max u₁ u₂ u₃} G) := assocLeft T A B

theorem assocHom_smk (t : T) (a : A) (b : B) :
    (map (assocHom T A B)).1 (smk t (smk a b)) = smk (smk t a) b := rfl

variable {T A B} [Finite G] (hT : IsCompactT2 T) (hA : IsCompactT2 A) (hB : IsCompactT2 B)

/-- **The external product is associative.** -/
theorem reducedKMap_assocHom_smashK (t : reducedContinuousK T) (a : reducedContinuousK A)
    (b : reducedContinuousK B) :
    reducedKMap (assocHom T A B) (smashK (hT.smash hA) hB (smashK hT hA t a) b) =
      smashK hT (hA.smash hB) t (smashK hA hB a b) := by
  refine pull_smashQuot₃_injective hA hB hT ?_
  have hl := continuous_smashQuot₃ (T := T) (A := A) (B := B)
  let p₁ := fstHom G T (A × B)
  let p₂ := (fstHom G A B).comp (sndHom G T (A × B))
  let p₃ := (sndHom G A B).comp (sndHom G T (A × B))
  have h₁ : Continuous p₁ := continuous_fst
  have h₂ : Continuous p₂ := continuous_fst.comp continuous_snd
  have h₃ : Continuous p₃ := continuous_snd.comp continuous_snd
  let q : T × (A × B) →[G] T.smash A := ⟨fun p ↦ smk p.1 p.2.1, fun _ _ ↦ rfl⟩
  have hq : Continuous q := Collapse.continuous_mk.comp (h₁.prodMk h₂)
  let q' : T × (A × B) →[G] A.smash B := ⟨fun p ↦ smk p.2.1 p.2.2, fun _ _ ↦ rfl⟩
  have hq' : Continuous q' := Collapse.continuous_mk.comp continuous_snd
  have e1 := pull_smashK_diag (hT.smash hA) hB
    (k := (underlyingHom (assocHom T A B)).comp (smashQuot₃ T A B))
    (hk := (continuous_underlyingHom _).comp hl) hq h₃ (fun _ ↦ rfl) (smashK hT hA t a) b
  have e2 := pull_smashK_diag hT (hA.smash hB) (k := smashQuot₃ T A B) (hk := hl) h₁ hq'
    (fun _ ↦ rfl) t (smashK hA hB a b)
  rw [e2]
  refine ((pullContinuousK_comp _ hl _ (continuous_underlyingHom _) _).symm.trans e1).trans ?_
  rw [pull_smashK_diag hT hA (k := q) (hk := hq) h₁ h₂ (fun _ ↦ rfl) t a,
    pull_smashK_diag hA hB (k := q') (hk := hq') h₂ h₃ (fun _ ↦ rfl) a b, mul_assoc]

end Assoc

/-! ### Bott periodicity and Thom isomorphisms as products -/

section Spheres

theorem isCompactT2_repSphere (V : Type) [NormedAddCommGroup V] [DistribMulAction G V]
    [ProperSpace V] [ContinuousConstSMul G V] : IsCompactT2 (repSphere G V) where
  compactSpace := inferInstanceAs (CompactSpace (OnePoint V))
  t2Space := inferInstanceAs (T2Space (OnePoint V))
  continuousConstSMul := continuousConstSMul_onePoint (G := G) V

theorem isCompactT2_complexSphere (V : ComplexRep G) : IsCompactT2 (repSphere G V) :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := ⟨fun g ↦
    (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩
  isCompactT2_repSphere V

variable (G) in
/-- The representation sphere `Sⁿ` of the trivial representation `ℝⁿ`, as a pointed space. -/
abbrev trivialSphere (n : ℕ) : PointedGSpace.{0} G := repSphere G (TrivialRep G n)

variable (G) in
theorem isCompactT2_trivialSphere (n : ℕ) : IsCompactT2 (trivialSphere G n) :=
  isCompactT2_repSphere _

variable (G) in
/-- The map `S^{ℝ²} → pt × S²`. -/
def planeToSphere : OnePoint (TrivialRep G 2) →[G] SphereProd G PUnit.{1} :=
  ⟨fun s ↦ (PUnit.unit, (sphereCoord G).symm s), fun g s ↦ Prod.ext rfl (by
    change (sphereCoord G).symm (g • s) = (sphereCoord G).symm s
    congr 1
    cases s <;> rfl)⟩

theorem continuous_planeToSphere : Continuous (planeToSphere G) :=
  continuous_const.prodMk (sphereCoord G).symm.continuous

variable (G) in
/-- **The Bott class** of the sphere `S²`, as an element of `K̃_G(S²)`. -/
def planeBottK : reducedContinuousK (trivialSphere G 2) :=
  ⟨pullContinuousK (planeToSphere G) continuous_planeToSphere (bottClass G PUnit.{1}),
    mem_reducedContinuousK.2 (by
      refine (pull_pull (k := poleIncl PUnit.{1}) (hk := continuous_poleIncl PUnit.{1})
        (fun x ↦ ?_) _).trans pull_poleIncl_bottClass
      exact Prod.ext rfl ((sphereCoord G).symm_apply_eq.2 (sphereCoord_eq_infty_iff.2 rfl).symm))⟩

theorem coe_planeBottK : (planeBottK G : ContinuousK G (trivialSphere G 2)) =
    pullContinuousK (planeToSphere G) continuous_planeToSphere (bottClass G PUnit.{1}) := rfl

variable [Finite G] {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

/-- **The periodicity isomorphism is the external product with the Bott class of `S²`.** -/
theorem bottEquiv_eq_smashK (y : reducedContinuousK Y) :
    bottEquiv hY y = smashK (isCompactT2_trivialSphere G 2) hY (planeBottK G) y := by
  refine (bottEquiv_eq_iff hY y _).2 ?_
  let k : SphereProd G Y →[G] OnePoint (TrivialRep G 2) :=
    ⟨fun p ↦ sphereCoord G p.2, fun g p ↦ by
      change sphereCoord G p.2 = g • sphereCoord G p.2
      cases sphereCoord G p.2 <;> rfl⟩
  have hk : Continuous k := (sphereCoord G).continuous.comp continuous_snd
  have h := pull_smashK_diag (isCompactT2_trivialSphere G 2) hY (k := sphereQuot Y)
    (hk := continuous_sphereQuot Y) (f := k) hk (continuous_sphereFst (G := G) (X := Y))
    (fun _ ↦ rfl) (planeBottK G) y
  rw [bottProd_apply, mul_comm]
  refine Eq.trans ?_ h.symm
  congr 1
  let q : Y →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  rw [coe_planeBottK, ← pull_sphereMap_bottClass q continuous_const]
  exact (pull_pull (fun p ↦ Prod.ext rfl ((sphereCoord G).symm_apply_apply p.2)) _).symm

/-- The Bott class `b_V` of a complex representation, as an element of `K̃_G(S^V)`. -/
def reducedBottK (V : ComplexRep G) : reducedContinuousK (repSphere G V) :=
  ⟨complexBottK V, mem_reducedContinuousK.2 (EquivariantStable.pull_infty_complexBottK V PUnit.{1})⟩

/-- **The Thom isomorphism is the external product with the Bott class of `S^V`.** -/
theorem complexThom_eq_smashK (V : ComplexRep G) (y : reducedContinuousK Y) :
    complexThom V hY y = smashK (isCompactT2_complexSphere V) hY (reducedBottK V) y := by
  refine (complexThom_eq_iff hY V y _).2 ?_
  have h := pull_smashK_diag (isCompactT2_complexSphere V) hY (k := repQuot V Y)
    (hk := continuous_repQuot V Y) (continuous_baseSnd (G := G) (X := Y) (S := OnePoint V))
    (continuous_baseFst (G := G) (X := Y) (S := OnePoint V)) (fun _ ↦ rfl) (reducedBottK V) y
  rw [complexProd, mul_comm]
  exact h.symm

end Spheres

end TopComb
