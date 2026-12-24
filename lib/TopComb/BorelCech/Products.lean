module

public import TopComb.BorelCech.Stages
public import TopComb.Cech.DiskThom
public import TopComb.TransformationGroups.LashofLog

/-!
# Products in equivariant Čech cohomology

The cup products of the Čech cohomology of the spaces `E ×_G X` make `Ȟ_G^*(X, A; M)` a module over
`Ȟ_G^*(X; R)`, and by the projection `EG ×_G X → BG` a module over `H^*(BG; R) = Ȟ_G^*(pt; R)`
(Bredon, *Introduction to Compact Transformation Groups*, Section VII.1, p. 371). As in
`TopComb.BorelCech.Definition` everything is stated for an arbitrary `G`-space `E` in place of `EG`;
the case of the stages `E_N` is included.

* `BorelCech.cup`, `BorelCech.one`: the product and the unit; `BorelCech.one_cup`,
  `BorelCech.cup_one`, `BorelCech.cup_assoc`: the laws;
* `BorelCech.mapOver_cup`, `BorelCech.mapOver_one`: the maps are multiplicative; this contains the
  restrictions to the stages (`BorelCech.toStage_cup`);
* `BorelCech.connecting_cup`: `δ(u|_A ∪ y) = (−1)ᵖ u ∪ δ y`;
* `BorelCech.pointCohomology G E R n`: the groups `Hⁿ(E/G; R)`, for `E = EG` the groups
  `Hⁿ(BG; R)`; `BorelCech.fromPoint`: the characteristic map to `Ȟⁿ(E ×_G X; R)`;
* `BorelCech.act`: the action of `H^*(BG; R)`; `BorelCech.one_act`, `BorelCech.act_act`: its laws;
  `BorelCech.mapOver_act`, `BorelCech.connecting_act`: the maps and, up to sign, the connecting maps
  are linear;
* `BorelCech.fibreMap`: the restriction `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` to a fibre of
  `EG ×_G X → BG`; it is natural, multiplicative, commutes with the connecting maps and does not
  depend on the fibre in a path component.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction TopComb.JoinStages
open scoped Pointwise

namespace TopComb.BorelCech

universe u v

section Products

variable {G : Type*} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R] {A B C : Set X}
  {M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **The cup product** `Ȟᵖ(E ×_G X, E ×_G A; M₁) × Ȟ^q(E ×_G X, E ×_G B; M₂) →
Ȟⁿ(E ×_G X, E ×_G C; M₃)` for `C ⊆ A ∪ B`, `p + q = n` and a pairing `μ : M₁ × M₂ → M₃`. -/
def cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n) :
    cohomologyOver G E X A M₁ p →ₗ[R] cohomologyOver G E X B M₂ q →ₗ[R]
      cohomologyOver G E X C M₃ n :=
  Cech.cup μ (orbitSet_subset_union hC) h

variable (G E X R) in
/-- **The unit** `1 ∈ Ȟ⁰(E ×_G X; R)`. -/
def one : cohomologyOver G E X (∅ : Set X) (Smith.fieldCoeff.{v, u} R) 0 :=
  (Cech.cohomologyMap (G := PUnit.{1}) .rel _ 0 continuous_id (fun _ _ => rfl)
    (orbitSet_empty (G := G) (E := E) (X := X)).subset).hom (Cech.one _ _ R)

/-- The unit of a set that is equal to the empty set is a unit. -/
theorem cechOne_cup {T : Type u} [TopologicalSpace T] {D S : Set T} (hD : D = ∅)
    (h : D ⊆ id ⁻¹' ∅) (hS : S ⊆ D ∪ S) {M : ModuleCat.{max u v} R} {q : ℕ}
    (y : Cech.cohomology PUnit.{1} T S M q) :
    Cech.cup (Smith.smulPairing R M) hS (zero_add q) ((Cech.cohomologyMap (G := PUnit.{1}) .rel _ 0
      continuous_id (fun _ _ => rfl) h).hom (Cech.one _ T R)) y = y := by
  subst hD
  rw [Cech.cohomologyMap_id]
  exact Cech.one_cup y

theorem cup_cechOne {T : Type u} [TopologicalSpace T] {D S : Set T} (hD : D = ∅)
    (h : D ⊆ id ⁻¹' ∅) (hS : S ⊆ S ∪ D) {p : ℕ}
    (x : Cech.cohomology PUnit.{1} T S (Smith.fieldCoeff.{v, u} R) p) :
    Cech.cup (Smith.smulPairing R _) hS (add_zero p) x ((Cech.cohomologyMap (G := PUnit.{1}) .rel _
      0 continuous_id (fun _ _ => rfl) h).hom (Cech.one _ T R)) = x := by
  subst hD
  rw [Cech.cohomologyMap_id]
  exact Cech.cup_one x

/-- **The unit is a left unit**: `1 ∪ y = y`. -/
theorem one_cup {M : ModuleCat.{max u v} R} {q : ℕ} (y : cohomologyOver G E X A M q) :
    cup (Smith.smulPairing R M) (subset_union_right (s := ∅)) (zero_add q) (one G E X R) y = y :=
  cechOne_cup orbitSet_empty _ _ y

/-- **The unit is a right unit**: `x ∪ 1 = x`. -/
theorem cup_one {p : ℕ} (x : cohomologyOver G E X A (Smith.fieldCoeff.{v, u} R) p) :
    cup (Smith.smulPairing R _) (subset_union_left (t := ∅)) (add_zero p) x (one G E X R) = x :=
  cup_cechOne orbitSet_empty _ _ x

/-- **Associativity of the cup product**, for pairings with `μ (μ₁₂ a b) c = μ' a (μ₂₃ b c)`. -/
theorem cup_assoc {A₁ A₂ A₃ A₁₂ A₂₃ D : Set X} (h₁₂ : A₁₂ ⊆ A₁ ∪ A₂) (h₂₃ : A₂₃ ⊆ A₂ ∪ A₃)
    (hD : D ⊆ A₁₂ ∪ A₃) (hD' : D ⊆ A₁ ∪ A₂₃) {M₁₂ M₂₃ M : ModuleCat.{max u v} R}
    (μ₁₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₁₂) (μ₂₃ : M₂ →ₗ[R] M₃ →ₗ[R] M₂₃) (μ : M₁₂ →ₗ[R] M₃ →ₗ[R] M)
    (μ' : M₁ →ₗ[R] M₂₃ →ₗ[R] M) (hμ : ∀ a b c, μ (μ₁₂ a b) c = μ' a (μ₂₃ b c))
    {p q r m s n : ℕ} (hm : p + q = m) (hn : m + r = n) (hs : q + r = s) (hn' : p + s = n)
    (x : cohomologyOver G E X A₁ M₁ p) (y : cohomologyOver G E X A₂ M₂ q)
    (z : cohomologyOver G E X A₃ M₃ r) :
    cup μ hD hn (cup μ₁₂ h₁₂ hm x y) z = cup μ' hD' hn' x (cup μ₂₃ h₂₃ hs y z) :=
  Cech.cup_assoc _ _ _ _ μ₁₂ μ₂₃ μ μ' hμ hm hn hs hn' x y z

section Maps

variable {H : Type*} [Group H] {E' Y : Type u} [TopologicalSpace E'] [TopologicalSpace Y]
  [MulAction H E'] [MulAction H Y] {A' B' C' : Set Y} {φ : G →* H} {i : C(E, E')} {f : C(X, Y)}
  (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)

/-- **The maps are multiplicative**: `f^*(x ∪ y) = f^* x ∪ f^* y`. -/
theorem mapOver_cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) (hC' : C' ⊆ A' ∪ B')
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hCC : C ⊆ f ⁻¹' C') {p q n : ℕ} (h : p + q = n)
    (x : cohomologyOver H E' Y A' M₁ p) (y : cohomologyOver H E' Y B' M₂ q) :
    (mapOver φ i f hi hf hCC M₃ n).hom (cup μ hC' h x y) =
      cup μ hC h ((mapOver φ i f hi hf hA M₁ p).hom x) ((mapOver φ i f hi hf hB M₂ q).hom y) :=
  Cech.cohomologyMap_cup (assocMap φ i f hi hf).continuous (fun _ _ => rfl) μ _ _ _ _ _ h x y

/-- **The maps preserve the unit.** -/
theorem mapOver_one :
    (mapOver φ i f hi hf (empty_subset _ : (∅ : Set X) ⊆ f ⁻¹' ∅) _ 0).hom (one H E' Y R) =
      one G E X R := by
  have h := Cech.cohomologyMap_one (R := R) (assocMap φ i f hi hf).continuous
  have h₁ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := Smith.fieldCoeff.{v, u} R)
    (n := 0) (C := ∅) (assocMap φ i f hi hf).continuous (fun _ _ => rfl) continuous_id
    (fun _ _ => rfl) (assocMap φ i f hi hf).continuous (fun _ _ => rfl)
    (orbitSet_subset_preimage φ i f hi hf (empty_subset _ : (∅ : Set X) ⊆ f ⁻¹' ∅))
    (orbitSet_empty (G := H) (E := E') (X := Y)).subset
    ((orbitSet_empty (G := G) (E := E) (X := X)).subset.trans (empty_subset _))
  have h₂ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := Smith.fieldCoeff.{v, u} R)
    (n := 0) (B := ∅) (C := ∅) continuous_id (fun _ _ => rfl)
    (assocMap φ i f hi hf).continuous (fun _ _ => rfl)
    (assocMap φ i f hi hf).continuous (fun _ _ => rfl)
    (orbitSet_empty (G := G) (E := E) (X := X)).subset (empty_subset _ : (∅ : Set _) ⊆ _ ⁻¹' ∅)
    ((orbitSet_empty (G := G) (E := E) (X := X)).subset.trans (empty_subset _))
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.symm.trans h₂)) _).trans ?_
  exact congrArg _ h

end Maps

/-- **The connecting map of a pair and the product** (Bredon, *Introduction to Compact
Transformation Groups*, p. 162): `δ(u|_S ∪ y) = (−1)ᵖ u ∪ δ y` for `u ∈ Ȟᵖ(E ×_G X; M₁)` and
`y ∈ Ȟ^q(E ×_G S; M₂)`. -/
theorem connecting_cup [ContinuousConstSMul G E] [ContinuousConstSMul G X] {S : SubMulAction G X}
    (hS : IsClosed (S : Set X)) (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q n : ℕ} (h : p + q = n)
    (h' : p + (q + 1) = n + 1) (u : cohomologyOver G E X ∅ M₁ p) (y : cohomologyOver G E S ∅ M₂ q) :
    (connectingOver E hS M₃ n).hom (cup μ (empty_subset (∅ ∪ ∅)) h
        ((restrictOver E S M₁ p).hom u) y) =
      (-1 : R) ^ p • cup μ (subset_union_right (s := ∅)) h' u ((connectingOver E hS M₂ q).hom y) :=
  Cech.pairConnectingMap_cup μ (isClosedEmbedding_assocIncl hS) (range_assocIncl S) orbitSet_empty
    orbitSet_empty _ _ _ h h' u y

end Products

/-! ### The module structure over the cohomology of the base -/

section Module

variable (G : Type*) [Group G] (E : Type u) [TopologicalSpace E] [MulAction G E] (R : Type v)
  [CommRing R]

/-- **The cohomology of the base** `Hⁿ(E/G; R) = Ȟⁿ(E ×_G pt; R)`; for `E = EG` these are the groups
`Hⁿ(BG; R)`. -/
abbrev pointCohomology (n : ℕ) : ModuleCat.{max u v} R :=
  cohomologyOver G E PUnit.{u + 1} ∅ (Smith.fieldCoeff.{v, u} R) n

variable {G E R} {X : Type u} [TopologicalSpace X] [MulAction G X] {A B C : Set X}
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

variable (G E X R) in
/-- **The characteristic map** `Hⁿ(E/G; R) → Ȟⁿ(E ×_G X; R)`, induced by `X → pt` (Bredon,
*Introduction to Compact Transformation Groups*, p. 371). -/
def fromPoint (n : ℕ) :
    pointCohomology G E R n ⟶ cohomologyOver G E X ∅ (Smith.fieldCoeff.{v, u} R) n :=
  mapOver (MonoidHom.id G) (.id E) (.const X PUnit.unit) (fun _ _ => rfl) (fun _ _ => rfl)
    (empty_subset _) _ n

/-- **The action of the cohomology of the base**: `a · x = pr^* a ∪ x` for `a ∈ Hᵖ(E/G; R)` and
`x ∈ Ȟ^q(E ×_G X, E ×_G A; M)` (Bredon, *Introduction to Compact Transformation Groups*,
p. 371). -/
def act {p q n : ℕ} (h : p + q = n) : pointCohomology G E R p →ₗ[R]
    cohomologyOver G E X A M q →ₗ[R] cohomologyOver G E X A M n :=
  cup (Smith.smulPairing R M) (subset_union_right (s := ∅)) h ∘ₗ (fromPoint G E R X p).hom

theorem act_apply {p q n : ℕ} (h : p + q = n) (a : pointCohomology G E R p)
    (x : cohomologyOver G E X A M q) : act h a x =
      cup (Smith.smulPairing R M) (subset_union_right (s := ∅)) h ((fromPoint G E R X p).hom a) x :=
  rfl

theorem fromPoint_one : (fromPoint G E R X 0).hom (one G E PUnit.{u + 1} R) = one G E X R :=
  mapOver_one _ _

theorem fromPoint_cup {p q n : ℕ} (h : p + q = n) (a : pointCohomology G E R p)
    (b : pointCohomology G E R q) : (fromPoint G E R X n).hom
      (cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h a b) =
        cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h ((fromPoint G E R X p).hom a)
          ((fromPoint G E R X q).hom b) :=
  mapOver_cup _ _ _ _ _ _ _ _ h a b

/-- **The unit acts as the identity.** -/
theorem one_act {q : ℕ} (x : cohomologyOver G E X A M q) :
    act (zero_add q) (one G E PUnit.{u + 1} R) x = x := by
  rw [act_apply, fromPoint_one, one_cup]

/-- **Associativity of the action**: `a · (b · x) = (a ∪ b) · x`. -/
theorem act_act {p q r s m n : ℕ} (hs : q + r = s) (hn : p + s = n) (hm : p + q = m)
    (hn' : m + r = n) (a : pointCohomology G E R p) (b : pointCohomology G E R q)
    (x : cohomologyOver G E X A M r) : act hn a (act hs b x) =
      act hn' (cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) hm a b) x := by
  rw [act_apply, act_apply, act_apply, fromPoint_cup]
  exact (cup_assoc _ _ _ _ _ _ _ _ (fun (a b : ULift.{u} R) c =>
    mul_smul a.down b.down c) hm hn' hs hn _ _
    x).symm

/-- **The action and the products**: `(a · x) ∪ y = a · (x ∪ y)`, for every pairing. -/
theorem act_cup (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q r s m n : ℕ} (hm : p + q = m)
    (hn : m + r = n) (hs : q + r = s) (hn' : p + s = n) (a : pointCohomology G E R p)
    (x : cohomologyOver G E X A M₁ q) (y : cohomologyOver G E X B M₂ r) :
    cup μ hC hn (act hm a x) y = act hn' a (cup μ hC hs x y) :=
  cup_assoc _ _ _ _ _ _ _ _ (fun (a : ULift.{u} R) b c =>
    LinearMap.congr_fun (map_smul μ a.down b) c) hm hn hs hn' _ x y

/-- **The maps are linear over the cohomology of the base**: `f^*(a · y) = φ^* a · f^* y`. -/
theorem mapOver_act {H : Type*} [Group H] {E' Y : Type u} [TopologicalSpace E']
    [TopologicalSpace Y] [MulAction H E'] [MulAction H Y] {A' : Set Y} {φ : G →* H} {i : C(E, E')}
    {f : C(X, Y)} (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (hA : A ⊆ f ⁻¹' A') {p q n : ℕ} (h : p + q = n) (a : pointCohomology H E' R p)
    (y : cohomologyOver H E' Y A' M q) :
    (mapOver φ i f hi hf hA M n).hom (act h a y) =
      act h ((mapOver φ i (.id PUnit.{u + 1}) hi (fun _ _ => rfl) (empty_subset _) _ p).hom a)
        ((mapOver φ i f hi hf hA M q).hom y) := by
  refine (mapOver_cup hi hf _ (subset_union_right (s := ∅)) _ (empty_subset _) hA hA h _ y).trans ?_
  refine congrArg (fun b => cup (Smith.smulPairing R M) (subset_union_right (s := ∅)) h b
    ((mapOver φ i f hi hf hA M q).hom y)) ?_
  refine (mapOver_mapOver (χ := φ) (j := .id E') (k := i) (g := .const Y PUnit.unit)
    (l := .const X PUnit.unit) hi hf _ _ _ _ (MonoidHom.id_comp φ) (ContinuousMap.id_comp i) rfl hi
    (fun _ _ => rfl) (empty_subset _) a).trans ?_
  exact (mapOver_mapOver (χ := φ) (i := .id E) (k := i) (f := .const X PUnit.unit)
    (l := .const X PUnit.unit) _ _ hi _ _ _ (MonoidHom.comp_id φ) (ContinuousMap.comp_id i) rfl hi
    (fun _ _ => rfl) (empty_subset _) a).symm

/-- **The connecting map is linear over the cohomology of the base up to sign**:
`δ(a · y) = (−1)ᵖ a · δ y` for `a` of degree `p` (Bredon, *Introduction to Compact Transformation
Groups*, p. 371). -/
theorem connecting_act [ContinuousConstSMul G E] [ContinuousConstSMul G X] {S : SubMulAction G X}
    (hS : IsClosed (S : Set X)) {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : pointCohomology G E R p) (y : cohomologyOver G E S ∅ M q) :
    (connectingOver E hS M n).hom (act h a y) =
      (-1 : R) ^ p • act h' a ((connectingOver E hS M q).hom y) := by
  refine Eq.trans (congrArg (fun b => (connectingOver E hS M n).hom
    (cup (Smith.smulPairing R M) (empty_subset (∅ ∪ ∅)) h b y)) ?_)
      (connecting_cup hS (Smith.smulPairing R M) h h' ((fromPoint G E R X p).hom a) y)
  exact (mapOver_mapOver (χ := MonoidHom.id G) (k := .id E) (l := .const S PUnit.unit) _ _ _ _ _ _
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (empty_subset _) a).symm

end Module

/-! ### The restriction to the fibre -/

section Fibre

variable {G : Type*} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R] {A B C : Set X}
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

variable (G X) in
/-- **The inclusion of the fibre** `X → E ×_G X`, `x ↦ [e, x]`, over the class of `e ∈ E`. -/
def fibreIncl (e : E) : C(X, AssocSpace G E X) :=
  ⟨fun x => Quotient.mk _ (e, x), continuous_quotient_mk'.comp (by fun_prop)⟩

theorem subset_preimage_fibreIncl (e : E) (A : Set X) : A ⊆ fibreIncl G X e ⁻¹' orbitSet G E A :=
  fun _ hx => mk_mem_orbitSet_of_mem hx

/-- **The restriction to the fibre** `Ȟⁿ(E ×_G X, E ×_G A; M) → Ȟⁿ(X, A; M)`. -/
def fibreMapOver (e : E) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E X A M n ⟶ Cech.cohomology PUnit.{1} X A M n :=
  Cech.cohomologyMap .rel M n (fibreIncl G X e).continuous (fun _ _ => rfl)
    (subset_preimage_fibreIncl e A)

/-- **The restriction to the fibre is multiplicative.** -/
theorem fibreMapOver_cup (e : E) (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ}
    (h : p + q = n) (x : cohomologyOver G E X A M₁ p) (y : cohomologyOver G E X B M₂ q) :
    (fibreMapOver e C M₃ n).hom (cup μ hC h x y) =
      Cech.cup μ hC h ((fibreMapOver e A M₁ p).hom x) ((fibreMapOver e B M₂ q).hom y) :=
  Cech.cohomologyMap_cup (fibreIncl G X e).continuous (fun _ _ => rfl) μ _ _ _ _ _ h x y

/-- **The restriction to the fibre is natural** for a homomorphism `φ : G → H` and `φ`-equivariant
maps `i : E → E'` and `f : (X, A) → (Y, B)`. -/
theorem fibreMapOver_naturality {H : Type*} [Group H] {E' Y : Type u} [TopologicalSpace E']
    [TopologicalSpace Y] [MulAction H E'] [MulAction H Y] {A' : Set Y} {φ : G →* H} {i : C(E, E')}
    {f : C(X, Y)} (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (hA : A ⊆ f ⁻¹' A') (e : E) {n : ℕ} (y : cohomologyOver H E' Y A' M n) :
    (fibreMapOver e A M n).hom ((mapOver φ i f hi hf hA M n).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hA).hom
        ((fibreMapOver (i e) A' M n).hom y) := by
  have h₁ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (fibreIncl G X e).continuous (fun _ _ => rfl) (assocMap φ i f hi hf).continuous
    (fun _ _ => rfl) ((assocMap φ i f hi hf).comp (fibreIncl G X e)).continuous (fun _ _ => rfl)
    (subset_preimage_fibreIncl e A) (orbitSet_subset_preimage φ i f hi hf hA)
    ((subset_preimage_fibreIncl e A).trans (preimage_mono
      (orbitSet_subset_preimage φ i f hi hf hA)))
  have h₂ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    f.continuous (fun _ _ => rfl) (fibreIncl H Y (i e)).continuous (fun _ _ => rfl)
    ((fibreIncl H Y (i e)).comp f).continuous (fun _ _ => rfl) hA
    (subset_preimage_fibreIncl (i e) A')
    (hA.trans (preimage_mono (subset_preimage_fibreIncl (i e) A')))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₁.symm.trans h₂)) y

/-- **The restriction to the fibre commutes with the connecting maps** of a closed invariant
subspace `S`. -/
theorem fibreMapOver_connecting [ContinuousConstSMul G E] [ContinuousConstSMul G X]
    {S : SubMulAction G X} (hS : IsClosed (S : Set X)) (e : E) {n : ℕ}
    (y : cohomologyOver G E S ∅ M n) :
    (fibreMapOver e (S : Set X) M (n + 1)).hom ((connectingOver E hS M n).hom y) =
      Cech.embeddingConnecting M n (i := Cech.subspaceIncl (S : Set X))
        hS.isClosedEmbedding_subtypeVal Subtype.range_val ((fibreMapOver e ∅ M n).hom y) := by
  rw [← Cech.pairConnectingMap_empty]
  exact (Cech.pairConnectingMap_naturality (i := Cech.subspaceIncl (S : Set X))
    hS.isClosedEmbedding_subtypeVal Subtype.range_val (isClosedEmbedding_assocIncl hS)
    (range_assocIncl S) (f := fibreIncl G X e) (g := fibreIncl G S e)
    (ContinuousMap.ext fun _ => rfl) (subset_preimage_fibreIncl e _) rfl orbitSet_empty
    (subset_preimage_fibreIncl e ∅) y).symm

/-- **Independence of the fibre**: for points `e`, `e'` of `E` joined by a path the restrictions to
the fibres agree, for a closed subset `A`. -/
theorem fibreMapOver_eq_of_joined {e e' : E} (h : Joined e e') (hA : IsClosed A) (n : ℕ) :
    fibreMapOver (G := G) e A M n = fibreMapOver e' A M n := by
  obtain ⟨γ⟩ := h
  refine Cech.cohomologyMap_eq_of_homotopy_pair hA (f₀ := fibreIncl G X e)
    (f₁ := fibreIncl G X e') ⟨⟨fun p => Quotient.mk _ (γ p.1, p.2),
      continuous_quotient_mk'.comp (by fun_prop)⟩, fun x => ?_, fun x => ?_⟩
    (fun t x hx => mk_mem_orbitSet_of_mem (p := (γ t, x)) hx) _ _
  · exact congrArg (fun e => Quotient.mk (orbitRel G (E × X)) (e, x)) γ.source
  · exact congrArg (fun e => Quotient.mk (orbitRel G (E × X)) (e, x)) γ.target

end Fibre

/-! ### The case of the join -/

section Borel

variable (G : Type u) [Group G] [TopologicalSpace G] (R : Type v) [CommRing R]

/-- **The cohomology of the classifying space** `Hⁿ(BG; R) = Ȟⁿ_G(pt; R)`. -/
abbrev classifyingCohomology (n : ℕ) : ModuleCat.{max u v} R :=
  pointCohomology G (MilnorJoin G) R n

variable {G R} {X : Type u} [TopologicalSpace X] [MulAction G X] {A B C : Set X}
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **The restriction to the fibre** `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` of `EG ×_G X → BG`, over the
first vertex of the join. -/
abbrev fibreMap (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X A M n ⟶ Cech.cohomology PUnit.{1} X A M n :=
  fibreMapOver (vertexPoint 0 (1 : G)) A M n

/-- The restriction to the fibre does not depend on the point of `EG`. -/
theorem fibreMapOver_eq_fibreMap (e : MilnorJoin G) (hA : IsClosed A) (n : ℕ) :
    fibreMapOver (G := G) e A M n = fibreMap A M n :=
  have := Lashof.contractible G
  fibreMapOver_eq_of_joined (PathConnectedSpace.joined _ _) hA n

/-- **The restriction to a stage is multiplicative.** -/
theorem toStage_cup (N : ℕ) (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ}
    (h : p + q = n) (x : cohomology G X A M₁ p) (y : cohomology G X B M₂ q) :
    (toStage N C M₃ n).hom (cup μ hC h x y) =
      cup μ hC h ((toStage N A M₁ p).hom x) ((toStage N B M₂ q).hom y) :=
  mapOver_cup _ _ μ hC hC _ _ _ h x y

/-- The restriction to a stage preserves the unit. -/
theorem toStage_one (N : ℕ) :
    (toStage N ∅ _ 0).hom (one G (MilnorJoin G) X R) = one G (stage G N) X R :=
  mapOver_one _ _

/-- **The restriction to a stage is linear** along the restriction `H^*(BG; R) → H^*(E_N/G; R)`. -/
theorem toStage_act (N : ℕ) {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology G R p)
    (x : cohomology G X A M q) :
    (toStage N A M n).hom (act h a x) = act h ((toStage N ∅ _ p).hom a) ((toStage N A M q).hom x) :=
  mapOver_act _ _ _ h a x

end Borel

end TopComb.BorelCech
