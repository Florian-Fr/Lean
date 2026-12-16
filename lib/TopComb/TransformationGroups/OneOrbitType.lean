module

public import TopComb.TransformationGroups.TubesSlices
public import TopComb.TransformationGroups.Homogeneous
import Mathlib.Tactic.Group

/-!
# `G`-spaces with one orbit type

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter II, Section 5, on `G`-spaces `X` all of whose orbits have type `G/H`, that is, all of
whose isotropy groups are conjugate to `H` (`IsOrbitOfType`). Here `G` is a compact group, `H` a
subgroup with normalizer `N = N(H)`, and `K = N(H) ⧸ H` (`NormalizerQuotient H`); `H` is closed
as soon as `X` is nonempty (`isClosed_of_isOrbitOfType`).

* `fixedSubMulAction H X`: the fixed set `X^H`, an `N(H)`-invariant set; `K` acts on it through
  `N(H)`, and on `G ⧸ H` by right translation (`rightTranslate`, read as the left action
  `k • q = q k⁻¹`);
* `stabilizer_eq_of_mem_fixedSubMulAction`: the isotropy group of a point of `X^H` is `H`;
* `fixedTwistedHomeomorph`: `G ×_N X^H → X`, `[g, x] ↦ g x`, is an equivariant homeomorphism
  (Theorem II.5.9 of the book);
* `fixedOrbitQuotientHomeomorph`: the inclusion induces `X^H / N ≅ X / G` (Corollary II.5.10);
* `fixedBalancedHomeomorph`: `(G ⧸ H) ×_K X^H → X`, `[g H, x] ↦ g x`, is an equivalence of
  `G`-spaces (Corollary II.5.11);
* `fixedRestrictEquiv`: restriction to `X^H` is a bijection between equivariant maps `X → Y` and
  `K`-equivariant maps `X^H → Y^H` (Corollary II.5.12).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function TauCeti

namespace TopComb

variable {G : Type*} [Group G]

/-! ### Orbit spaces of equivalent spaces -/

section OrbitQuotientCongr

variable {X Y : Type*} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]

/-- An equivariant homeomorphism `X ≅ Y` induces a homeomorphism `X / G ≅ Y / G` of orbit
spaces. -/
def orbitQuotientCongr (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    orbitRel.Quotient G X ≃ₜ orbitRel.Quotient G Y where
  toFun := Quotient.map' e fun x y hxy => by
    obtain ⟨g, hg⟩ := hxy
    refine ⟨g, ?_⟩
    change g • e y = e x
    rw [← he]
    exact congrArg e hg
  invFun := Quotient.map' e.symm fun x y hxy => by
    obtain ⟨g, hg⟩ := hxy
    refine ⟨g, e.injective ?_⟩
    change e (g • e.symm y) = e (e.symm x)
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    exact hg
  left_inv q := Quotient.inductionOn' q fun x => congrArg (Quotient.mk _) (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn' q fun y => congrArg (Quotient.mk _) (e.apply_symm_apply y)
  continuous_toFun := e.continuous.quotient_map' _
  continuous_invFun := e.symm.continuous.quotient_map' _

theorem orbitQuotientCongr_mk (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (x : X) : orbitQuotientCongr e he (Quotient.mk _ x) = Quotient.mk _ (e x) :=
  rfl

end OrbitQuotientCongr

/-! ### The fixed set `X^H` and the group `N(H) ⧸ H` -/

section Fixed

variable (H : Subgroup G)

/-- The group `N(H) ⧸ H`, the quotient of the normalizer of `H` by `H`. -/
abbrev NormalizerQuotient : Type _ :=
  Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))

variable (X : Type*) [MulAction G X]

/-- The fixed set `X^H = {x | h x = x for all h ∈ H}`, a set invariant under the normalizer
`N(H)`. -/
def fixedSubMulAction : SubMulAction (Subgroup.normalizer (H : Set G)) X where
  carrier := {x | ∀ h ∈ H, h • x = x}
  smul_mem' := fun n {x} hx h hh => by
    have hn : (n : G)⁻¹ * h * (n : G)⁻¹⁻¹ ∈ H :=
      conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ n.2) h hh
    rw [inv_inv] at hn
    change h • ((n : G) • x) = (n : G) • x
    calc h • ((n : G) • x) = (n : G) • (((n : G)⁻¹ * h * n) • x) := by
          rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = (n : G) • x := by rw [hx _ hn]

variable {H X}

theorem mem_fixedSubMulAction {x : X} : x ∈ fixedSubMulAction H X ↔ ∀ h ∈ H, h • x = x :=
  Iff.rfl

theorem coe_smul_fixedSubMulAction (n : Subgroup.normalizer (H : Set G))
    (x : fixedSubMulAction H X) : ((n • x : fixedSubMulAction H X) : X) = (n : G) • (x : X) :=
  rfl

/-- `g x` for a coset `q = g H` and a point `x ∈ X^H`, which does not depend on `g ∈ q`. -/
def cosetSMul (q : G ⧸ H) (x : fixedSubMulAction H X) : X :=
  Quotient.liftOn' q (fun g => g • (x : X)) fun g₁ g₂ hg => by
    have hg : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hg
    change g₁ • (x : X) = g₂ • (x : X)
    rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, mul_smul, x.2 _ hg]

@[simp]
theorem cosetSMul_mk (g : G) (x : fixedSubMulAction H X) :
    cosetSMul (g : G ⧸ H) x = g • (x : X) :=
  rfl

theorem cosetSMul_smul (g : G) (q : G ⧸ H) (x : fixedSubMulAction H X) :
    cosetSMul (g • q) x = g • cosetSMul q x := by
  induction q using QuotientGroup.induction_on with
  | H g' => rw [MulAction.Quotient.smul_coe, smul_eq_mul, cosetSMul_mk, cosetSMul_mk, mul_smul]

/-- Right translation `g H ↦ g n H` of `G ⧸ H` by `n H ∈ N(H) ⧸ H`. -/
def rightTranslate (k : NormalizerQuotient H) (q : G ⧸ H) : G ⧸ H :=
  Quotient.liftOn₂' k q (fun n g => ((g * (n : G) : G) : G ⧸ H)) fun n₁ g₁ n₂ g₂ hn hg => by
    have hn : (n₁ : G)⁻¹ * n₂ ∈ H := by
      simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hn
    have hg : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hg
    have h1 : (n₁ : G)⁻¹ * (g₁⁻¹ * g₂) * (n₁ : G)⁻¹⁻¹ ∈ H :=
      conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ n₁.2) _ hg
    refine QuotientGroup.eq.mpr ?_
    convert H.mul_mem h1 hn using 1
    group

@[simp]
theorem rightTranslate_mk (n : Subgroup.normalizer (H : Set G)) (g : G) :
    rightTranslate (n : NormalizerQuotient H) (g : G ⧸ H) = ((g * (n : G) : G) : G ⧸ H) :=
  rfl

/-- `N(H) ⧸ H` acts on `G ⧸ H` by right translation, read as a left action through inverses:
`k • q = rightTranslate k⁻¹ q`. -/
instance : MulAction (NormalizerQuotient H) (G ⧸ H) where
  smul k q := rightTranslate k⁻¹ q
  one_smul q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change ((g * ((1 : Subgroup.normalizer (H : Set G))⁻¹ : Subgroup.normalizer (H : Set G)) :
        G) : G ⧸ H) = g
      simp
  mul_smul k k' q := by
    induction k using QuotientGroup.induction_on with | H n =>
    induction k' using QuotientGroup.induction_on with | H n' =>
    induction q using QuotientGroup.induction_on with | H g =>
    change ((g * ((n * n')⁻¹ : Subgroup.normalizer (H : Set G)) : G) : G ⧸ H) =
      ((g * ((n' : G)⁻¹) * ((n : G)⁻¹) : G) : G ⧸ H)
    simp [mul_assoc]

theorem normalizerQuotient_smul_mk (n : Subgroup.normalizer (H : Set G)) (g : G) :
    (n : NormalizerQuotient H) • (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) :=
  rfl

theorem smul_eq_rightTranslate (k : NormalizerQuotient H) (q : G ⧸ H) :
    k • q = rightTranslate k⁻¹ q :=
  rfl

instance : SMulCommClass G (NormalizerQuotient H) (G ⧸ H) where
  smul_comm g k q := by
    induction k using QuotientGroup.induction_on with | H n =>
    induction q using QuotientGroup.induction_on with | H g' =>
    simp only [normalizerQuotient_smul_mk, MulAction.Quotient.smul_coe, smul_eq_mul, mul_assoc]

/-- `N(H) ⧸ H` acts on `X^H` through `N(H)`. -/
instance : MulAction (NormalizerQuotient H) (fixedSubMulAction H X) where
  smul k x := Quotient.liftOn' k (fun n => n • x) fun n₁ n₂ hn => by
    have hn : (n₁ : G)⁻¹ * n₂ ∈ H := by
      simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hn
    refine Subtype.ext ?_
    change (n₁ : G) • (x : X) = (n₂ : G) • (x : X)
    rw [show (n₂ : G) = n₁ * ((n₁ : G)⁻¹ * n₂) by group, mul_smul, x.2 _ hn]
  one_smul x := one_smul (Subgroup.normalizer (H : Set G)) x
  mul_smul k k' x := by
    induction k using QuotientGroup.induction_on with | H n =>
    induction k' using QuotientGroup.induction_on with | H n' =>
    exact mul_smul n n' x

theorem normalizerQuotient_smul_fixed (n : Subgroup.normalizer (H : Set G))
    (x : fixedSubMulAction H X) : (n : NormalizerQuotient H) • x = n • x :=
  rfl

theorem coe_normalizerQuotient_smul_fixed (n : Subgroup.normalizer (H : Set G))
    (x : fixedSubMulAction H X) :
    (((n : NormalizerQuotient H) • x : fixedSubMulAction H X) : X) = (n : G) • (x : X) :=
  rfl

theorem cosetSMul_smul_smul (k : NormalizerQuotient H) (q : G ⧸ H) (x : fixedSubMulAction H X) :
    cosetSMul (k • q) (k • x) = cosetSMul q x := by
  induction k using QuotientGroup.induction_on with | H n =>
  induction q using QuotientGroup.induction_on with | H g =>
  rw [normalizerQuotient_smul_mk, normalizerQuotient_smul_fixed, cosetSMul_mk, cosetSMul_mk,
    coe_smul_fixedSubMulAction, smul_smul, inv_mul_cancel_right]

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isOpenQuotientMap_prodMap_mk_mk :
    IsOpenQuotientMap (Prod.map (QuotientGroup.mk : Subgroup.normalizer (H : Set G) →
      NormalizerQuotient H) (QuotientGroup.mk : G → G ⧸ H)) :=
  QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk

instance : ContinuousSMul (NormalizerQuotient H) (G ⧸ H) := by
  refine ⟨isOpenQuotientMap_prodMap_mk_mk.isQuotientMap.continuous_iff.2 ?_⟩
  exact QuotientGroup.continuous_mk.comp
    (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv)

variable [TopologicalSpace X] [ContinuousSMul G X]

instance : ContinuousSMul (NormalizerQuotient H) (fixedSubMulAction H X) := by
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : Subgroup.normalizer (H : Set G) →
      NormalizerQuotient H) (id : fixedSubMulAction H X → fixedSubMulAction H X)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  exact ⟨hq.continuous_iff.2 (continuous_smul (M := Subgroup.normalizer (H : Set G)))⟩

theorem continuous_cosetSMul :
    Continuous fun p : (G ⧸ H) × fixedSubMulAction H X => cosetSMul p.1 p.2 := by
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H)
      (id : fixedSubMulAction H X → fixedSubMulAction H X)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  exact hq.continuous_iff.2 (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

omit [IsTopologicalGroup G] in
theorem isClosed_fixedSubMulAction [T2Space X] : IsClosed (fixedSubMulAction H X : Set X) := by
  have : (fixedSubMulAction H X : Set X) = ⋂ h ∈ H, {x : X | h • x = x} := by
    ext x
    simp [mem_fixedSubMulAction]
  rw [this]
  exact isClosed_biInter fun h _ => isClosed_eq (continuous_const_smul h) continuous_id

end Topology

end Fixed

/-! ### Isotropy groups in a space with one orbit type -/

section OneType

variable {H : Subgroup G} {X : Type*} [MulAction G X]

theorem mem_map_conj_iff {c y : G} :
    y ∈ H.map (MulAut.conj c).toMonoidHom ↔ c⁻¹ * y * c ∈ H := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro hy
    exact ⟨c⁻¹ * y * c, hy, by group⟩

/-- If all orbits have type `G/H`, then every isotropy group is a conjugate `c H c⁻¹`. -/
theorem exists_mem_stabilizer_iff (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (x : X) :
    ∃ c : G, ∀ g : G, g ∈ stabilizer G x ↔ c⁻¹ * g * c ∈ H := by
  obtain ⟨x', hxx', c, hc⟩ := hX x
  have hx : x ∈ orbit G x' := hxx' ▸ mem_orbit_self x
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a * c, fun g => ?_⟩
  rw [mem_stabilizer_iff, ← inv_smul_eq_iff, smul_smul, smul_smul, ← mem_stabilizer_iff, hc,
    mem_map_conj_iff]
  simp only [mul_inv_rev, mul_assoc]

/-- If all orbits have type `G/H`, every orbit meets `X^H`. -/
theorem exists_smul_mem_fixedSubMulAction (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (x : X) :
    ∃ g : G, g • x ∈ fixedSubMulAction H X := by
  obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hX x
  refine ⟨c⁻¹, fun h hh => ?_⟩
  have : c * h * c⁻¹ ∈ stabilizer G x := (hc _).2 (by simpa [mul_assoc] using hh)
  calc h • c⁻¹ • x = c⁻¹ • (c * h * c⁻¹) • x := by
        rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = c⁻¹ • x := by rw [mem_stabilizer_iff.mp this]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- If all orbits of a nonempty `G`-space have type `G/H`, then `H` is closed: it is conjugate to
an isotropy group. -/
theorem isClosed_of_isOrbitOfType (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) (x : X) :
    IsClosed (H : Set G) := by
  obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hX x
  have : (H : Set G) = (fun h => c * h * c⁻¹) ⁻¹' {g : G | g • x = x} := by
    ext h
    simp only [SetLike.mem_coe, mem_preimage, mem_ofPred_eq]
    rw [← mem_stabilizer_iff, hc]
    simp [mul_assoc]
  rw [this]
  exact IsClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const)

variable [CompactSpace G]

/-- If all orbits have type `G/H` (with `G` compact), then the isotropy group of a point of `X^H`
is `H`: it contains `H` and is conjugate to `H` (Proposition 0.1.9). -/
theorem stabilizer_eq_of_mem_fixedSubMulAction (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    {x : X} (hx : x ∈ fixedSubMulAction H X) : stabilizer G x = H := by
  obtain ⟨c, hc⟩ := exists_mem_stabilizer_iff hX x
  have hN : c⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
    refine (mem_normalizer_iff_forall_conj_mem (isClosed_of_isOrbitOfType hX x)).2
      fun h hh => ?_
    rw [inv_inv]
    exact (hc h).1 (hx h hh)
  ext g
  rw [hc, Subgroup.mem_normalizer_iff.1 hN g, inv_inv]

/-- An element of `G` carrying a point of `X^H` into `X^H` lies in `N(H)`. -/
theorem mem_normalizer_of_smul_mem (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) {g : G} {x : X}
    (hx : x ∈ fixedSubMulAction H X) (hgx : g • x ∈ fixedSubMulAction H X) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  refine (mem_normalizer_iff_forall_conj_mem (isClosed_of_isOrbitOfType hX x)).2
    fun h hh => ?_
  rw [← stabilizer_eq_of_mem_fixedSubMulAction hX hgx, mem_stabilizer_iff, smul_smul,
    inv_mul_cancel_right, mul_smul, hx h hh]

/-! ### Theorem II.5.9 and Corollary II.5.10 -/

/-- If all orbits of `X` have type `G/H` (with `G` compact), the map `G ×_N X^H → X`,
`[g, x] ↦ g x`, with `N = N(H)`, is a homeomorphism (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.9 (p. 89)). -/
theorem isHomeomorph_twistedSMul_fixedSubMulAction
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    IsHomeomorph (TwistedProduct.twistedSMul (fixedSubMulAction H X)) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨TwistedProduct.isEmbedding_twistedSMul
      (isClosed_fixedSubMulAction.preimage continuous_subtype_val)
      (fun g s hgs => mem_normalizer_of_smul_mem hX s.2 hgs), fun x => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hX x
  exact ⟨TwistedProduct.mk g⁻¹ ⟨g • x, hg⟩, by simp⟩

/-- The equivariant homeomorphism `G ×_N X^H ≅ X`, `[g, x] ↦ g x`, of Theorem II.5.9 of Bredon,
*Introduction to Compact Transformation Groups*. -/
def fixedTwistedHomeomorph (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    TwistedProduct (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) ≃ₜ X :=
  (isHomeomorph_twistedSMul_fixedSubMulAction hX).homeomorph

variable (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)

@[simp]
theorem fixedTwistedHomeomorph_mk (g : G) (x : fixedSubMulAction H X) :
    fixedTwistedHomeomorph hX (TwistedProduct.mk g x) = g • (x : X) :=
  TwistedProduct.twistedSMul_mk _ g x

theorem fixedTwistedHomeomorph_smul (g : G)
    (z : TwistedProduct (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X)) :
    fixedTwistedHomeomorph hX (g • z) = g • fixedTwistedHomeomorph hX z :=
  TwistedProduct.twistedSMul_smul _ g z

theorem fixedTwistedHomeomorph_symm_smul (g : G) (x : X) :
    (fixedTwistedHomeomorph hX).symm (g • x) = g • (fixedTwistedHomeomorph hX).symm x := by
  rw [Homeomorph.symm_apply_eq, fixedTwistedHomeomorph_smul, Homeomorph.apply_symm_apply]

theorem fixedTwistedHomeomorph_symm_coe (x : fixedSubMulAction H X) :
    (fixedTwistedHomeomorph hX).symm (x : X) = TwistedProduct.mk 1 x := by
  rw [Homeomorph.symm_apply_eq, fixedTwistedHomeomorph_mk, one_smul]

/-- The homeomorphism `X^H / N ≅ X / G` induced by the inclusion `X^H ⊆ X` (Corollary II.5.10 of
Bredon, *Introduction to Compact Transformation Groups*). -/
def fixedOrbitQuotientHomeomorph :
    orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) ≃ₜ
      orbitRel.Quotient G X :=
  TwistedProduct.orbitQuotientHomeomorph.trans
    (orbitQuotientCongr (fixedTwistedHomeomorph hX) (fixedTwistedHomeomorph_smul hX))

theorem fixedOrbitQuotientHomeomorph_mk (x : fixedSubMulAction H X) :
    fixedOrbitQuotientHomeomorph hX (Quotient.mk _ x) = Quotient.mk _ (x : X) := by
  change Quotient.mk _ (fixedTwistedHomeomorph hX (TwistedProduct.mk 1 x)) = _
  rw [fixedTwistedHomeomorph_mk, one_smul]

/-! ### Corollary II.5.11 -/

/-- The map `(G ⧸ H) ×_K X^H → X`, `[g H, x] ↦ g x`. -/
def balancedCosetSMul :
    BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) → X :=
  Quotient.lift (fun p => cosetSMul p.1 p.2) fun p p' hp => by
    obtain ⟨k, rfl⟩ := hp
    exact cosetSMul_smul_smul k p'.1 p'.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [T2Space X] [ContinuousSMul G X] in
@[simp]
theorem balancedCosetSMul_mk (q : G ⧸ H) (x : fixedSubMulAction H X) :
    balancedCosetSMul (BalancedProduct.mk _ q x) = cosetSMul q x :=
  rfl

/-- The map `G ×_N X^H → (G ⧸ H) ×_K X^H`, `[g, x] ↦ [g H, x]`. -/
def twistedToBalanced :
    TwistedProduct (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) →
      BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) :=
  TwistedProduct.lift (fun g x => BalancedProduct.mk _ (g : G ⧸ H) x) fun g n x => by
    have : ((g * n : G) : G ⧸ H) = (n : NormalizerQuotient H)⁻¹ • (g : G ⧸ H) := by
      rw [← QuotientGroup.mk_inv, normalizerQuotient_smul_mk, Subgroup.coe_inv, inv_inv]
    rw [this, BalancedProduct.mk_smul_left, inv_inv, normalizerQuotient_smul_fixed]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [T2Space X] [ContinuousSMul G X] in
@[simp]
theorem twistedToBalanced_mk (g : G) (x : fixedSubMulAction H X) :
    twistedToBalanced (TwistedProduct.mk g x) = BalancedProduct.mk _ (g : G ⧸ H) x :=
  TwistedProduct.lift_mk _ _ _ _

/-- The equivalence of `G`-spaces `(G ⧸ H) ×_K X^H ≅ X`, `[g H, x] ↦ g x`, of Corollary II.5.11 of
Bredon, *Introduction to Compact Transformation Groups*; `K = N(H) ⧸ H` acts on `G ⧸ H` by right
translation and on `X^H` through `N(H)`. -/
def fixedBalancedHomeomorph :
    BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) ≃ₜ X where
  toFun := balancedCosetSMul
  invFun := twistedToBalanced ∘ (fixedTwistedHomeomorph hX).symm
  left_inv z := by
    induction z using Quotient.inductionOn with | h p =>
    obtain ⟨q, x⟩ := p
    induction q using QuotientGroup.induction_on with | H g =>
    change twistedToBalanced ((fixedTwistedHomeomorph hX).symm (cosetSMul (g : G ⧸ H) x)) = _
    rw [cosetSMul_mk, ← fixedTwistedHomeomorph_mk hX, Homeomorph.symm_apply_apply,
      twistedToBalanced_mk]
  right_inv y := by
    obtain ⟨z, rfl⟩ := (fixedTwistedHomeomorph hX).surjective y
    induction z using TwistedProduct.ind with | hp g x =>
    change balancedCosetSMul (twistedToBalanced ((fixedTwistedHomeomorph hX).symm
      (fixedTwistedHomeomorph hX (TwistedProduct.mk g x)))) = _
    rw [Homeomorph.symm_apply_apply, twistedToBalanced_mk, balancedCosetSMul_mk, cosetSMul_mk,
      fixedTwistedHomeomorph_mk]
  continuous_toFun := continuous_cosetSMul.quotient_lift _
  continuous_invFun := (TwistedProduct.continuous_lift (continuous_quotient_mk'.comp
    (QuotientGroup.continuous_mk.prodMap continuous_id))).comp
      (fixedTwistedHomeomorph hX).symm.continuous

theorem fixedBalancedHomeomorph_mk (g : G) (x : fixedSubMulAction H X) :
    fixedBalancedHomeomorph hX (BalancedProduct.mk _ (g : G ⧸ H) x) = g • (x : X) :=
  rfl

theorem fixedBalancedHomeomorph_smul (g : G)
    (z : BalancedProduct (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X)) :
    letI := balancedProductSMulLeft (NormalizerQuotient H) (G ⧸ H) (fixedSubMulAction H X) G
    fixedBalancedHomeomorph hX (g • z) = g • fixedBalancedHomeomorph hX z := by
  induction z using Quotient.inductionOn with | h p =>
  exact cosetSMul_smul g p.1 p.2

/-! ### Corollary II.5.12 -/

variable (Y : Type*) [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y]

/-- Restriction to `X^H` is a bijection between equivariant maps `X → Y` and `K`-equivariant maps
`X^H → Y^H` (Corollary II.5.12 of Bredon, *Introduction to Compact Transformation Groups*). The
inverse sends `f` to `g x ↦ g f(x)` for `x ∈ X^H`. -/
def fixedRestrictEquiv :
    {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {f : C(fixedSubMulAction H X, fixedSubMulAction H Y) //
        ∀ (k : NormalizerQuotient H) (x : fixedSubMulAction H X), f (k • x) = k • f x} where
  toFun f := ⟨⟨fun x => ⟨f.1 x, fun h hh => by rw [← f.2, x.2 h hh]⟩,
      (f.1.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun k x => by
    induction k using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (f.2 (n : G) (x : X))⟩
  invFun f := ⟨⟨TwistedProduct.lift (fun g x => g • (f.1 x : Y)) (fun g n x => by
      rw [← normalizerQuotient_smul_fixed, f.2, coe_normalizerQuotient_smul_fixed, mul_smul]) ∘
      (fixedTwistedHomeomorph hX).symm,
    (TwistedProduct.continuous_lift (F := fun g x => g • (f.1 x : Y))
      (continuous_fst.smul (continuous_subtype_val.comp (f.1.continuous.comp continuous_snd)) :
        Continuous fun p : G × fixedSubMulAction H X => p.1 • (f.1 p.2 : Y))).comp
      (fixedTwistedHomeomorph hX).symm.continuous⟩,
    fun g x => by
      obtain ⟨z, rfl⟩ := (fixedTwistedHomeomorph hX).surjective x
      induction z using TwistedProduct.ind with | hp g' x' =>
      simp only [ContinuousMap.coe_mk, comp_apply, ← fixedTwistedHomeomorph_smul,
        Homeomorph.symm_apply_apply, TwistedProduct.smul_mk, TwistedProduct.lift_mk, mul_smul]⟩
  left_inv f := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    obtain ⟨z, rfl⟩ := (fixedTwistedHomeomorph hX).surjective x
    induction z using TwistedProduct.ind with | hp g x' =>
    simp only [ContinuousMap.coe_mk, comp_apply, Homeomorph.symm_apply_apply,
      TwistedProduct.lift_mk]
    rw [fixedTwistedHomeomorph_mk, f.2]
  right_inv f := by
    refine Subtype.ext (ContinuousMap.ext fun x => Subtype.ext ?_)
    simp only [ContinuousMap.coe_mk, comp_apply, fixedTwistedHomeomorph_symm_coe,
      TwistedProduct.lift_mk, one_smul]

@[simp]
theorem fixedRestrictEquiv_apply_coe
    (f : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x}) (x : fixedSubMulAction H X) :
    ((fixedRestrictEquiv hX Y f).1 x : Y) = f.1 x :=
  rfl

end OneType

end TopComb
