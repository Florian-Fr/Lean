module

public import TopComb.TransformationGroups.TopologicalGroup
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Tactic.Group

/-!
# Homogeneous spaces and orbit types

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter I, Section 4, on the coset spaces `G ⧸ H` with the left action of `G`:

* `quotientStabilizerHomeomorphOrbit`: for compact `G`, `G ⧸ G_x → G(x)`, `g G_x ↦ g x`, is a
  homeomorphism (Proposition I.4.1);
* `homogeneousMap H K a ha : G ⧸ H → G ⧸ K`, `g H ↦ g a⁻¹ K`, the equivariant map `R_a` for
  `a H a⁻¹ ⊆ K`; `exists_eq_homogeneousMap`: every equivariant map `G ⧸ H → G ⧸ K` is one of
  them; `homogeneousMap_eq_iff`: `R_a = R_b` exactly when `a b⁻¹ ∈ K` (Theorem I.4.2);
* `equivariantHomeomorphSubgroup G X`, the group of self-equivalences of a `G`-space;
  `normalizerQuotientMulEquiv`: for compact `G` and closed `H`, `a ↦ R_a` induces an isomorphism
  `N(H) ⧸ H ≃* Homeo_G(G ⧸ H)`, which is a homeomorphism onto its image in `C(G ⧸ H, G ⧸ H)` with
  the compact-open topology (`isEmbedding_normalizerQuotientMulEquiv`; Corollary I.4.3);
* `equivariantHomeomorph_of_equivariantMap_of_equivariantMap`: equivariant maps in both
  directions between `G ⧸ H` and `G ⧸ K` are equivalences, and `H`, `K` are conjugate (Corollary
  I.4.4).
-/

@[expose] public section

open Set MulAction

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]

section Orbit

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a compact group acting on a Hausdorff space, the map `G ⧸ G_x → G(x)`, `g G_x ↦ g x`, is
a homeomorphism (Proposition I.4.1 of Bredon, *Introduction to Compact Transformation Groups*):
a continuous bijection from a compact space onto a Hausdorff space. -/
noncomputable def quotientStabilizerHomeomorphOrbit [CompactSpace G] [T2Space X] (x : X) :
    G ⧸ stabilizer G x ≃ₜ orbit G x :=
  Continuous.homeoOfEquivCompactToT2 (f := (orbitEquivQuotientStabilizer G x).symm) <|
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 <| by
      convert ((continuous_id.smul continuous_const).subtype_mk (mem_orbit x) :
        Continuous fun g : G => (⟨g • x, mem_orbit x g⟩ : orbit G x)) using 1
      ext g
      simp

@[simp]
theorem quotientStabilizerHomeomorphOrbit_mk [CompactSpace G] [T2Space X] (x : X) (g : G) :
    (quotientStabilizerHomeomorphOrbit x (g : G ⧸ stabilizer G x) : X) = g • x := by
  have h := Continuous.toEquiv_homeoOfEquivCompactToT2
    (f := (orbitEquivQuotientStabilizer G x).symm) (by
      exact (quotientStabilizerHomeomorphOrbit x).continuous)
  rw [quotientStabilizerHomeomorphOrbit, ← Homeomorph.coe_toEquiv, h]
  simp

end Orbit

section Homogeneous

variable [IsTopologicalGroup G] (H K L : Subgroup G)

/-- The equivariant map `R_a : G ⧸ H → G ⧸ K`, `g H ↦ g a⁻¹ K`, for `a H a⁻¹ ⊆ K` (Theorem
I.4.2(2) of Bredon, *Introduction to Compact Transformation Groups*). -/
def homogeneousMap (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) :
    EquivariantMap G (G ⧸ H) (G ⧸ K) where
  toFun := Quotient.map' (fun g => g * a⁻¹) fun g g' hgg' => by
    rw [QuotientGroup.leftRel_apply] at hgg' ⊢
    simpa [mul_assoc] using ha _ hgg'
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
  map_smul' g q := by
    induction q using QuotientGroup.induction_on with
    | H g' =>
      change ((g * g' * a⁻¹ : G) : G ⧸ K) = ((g * (g' * a⁻¹) : G) : G ⧸ K)
      rw [mul_assoc]

variable {H K L}

@[simp]
theorem homogeneousMap_mk (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) (g : G) :
    homogeneousMap H K a ha (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ K) :=
  rfl

/-- Every equivariant map `G ⧸ H → G ⧸ K` is `R_a` for some `a` with `a H a⁻¹ ⊆ K` (Theorem
I.4.2(3) of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem exists_eq_homogeneousMap (f : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    ∃ a : G, ∃ ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K, f = homogeneousMap H K a ha := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (f ((1 : G) : G ⧸ H))
  have hf : ∀ g : G, f (g : G ⧸ H) = ((g * b : G) : G ⧸ K) := fun g => by
    have := f.map_smul g ((1 : G) : G ⧸ H)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
    rw [this, ← hb, MulAction.Quotient.smul_mk, smul_eq_mul]
  refine ⟨b⁻¹, fun h hh => ?_, ?_⟩
  · have h1 : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
      QuotientGroup.eq.2 (by simpa using H.inv_mem hh)
    have h2 := hf h
    rw [h1, hf 1, one_mul] at h2
    simpa [mul_assoc] using QuotientGroup.eq.1 h2
  · ext q
    induction q using QuotientGroup.induction_on with
    | H g => simp [hf]

/-- There is an equivariant map `G ⧸ H → G ⧸ K` exactly when some conjugate `a H a⁻¹` lies in
`K` (Theorem I.4.2(1) of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem nonempty_equivariantMap_iff :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ↔ ∃ a : G, ∀ h ∈ H, a * h * a⁻¹ ∈ K := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨a, ha⟩ => ⟨homogeneousMap H K a ha⟩⟩
  obtain ⟨a, ha, -⟩ := exists_eq_homogeneousMap f
  exact ⟨a, ha⟩

/-- `R_a = R_b` exactly when `a b⁻¹ ∈ K` (Theorem I.4.2(4) of Bredon, *Introduction to Compact
Transformation Groups*). -/
theorem homogeneousMap_eq_iff {a b : G} (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ K) :
    homogeneousMap H K a ha = homogeneousMap H K b hb ↔ a * b⁻¹ ∈ K := by
  constructor
  · intro hab
    have := DFunLike.congr_fun hab ((1 : G) : G ⧸ H)
    simpa using QuotientGroup.eq.1 this
  · intro hab
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [homogeneousMap_mk]
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hab)

/-- `R_a ∘ R_b = R_{a b}`. -/
theorem homogeneousMap_homogeneousMap {a b : G} (ha : ∀ k ∈ K, a * k * a⁻¹ ∈ L)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ K) (q : G ⧸ H) :
    homogeneousMap K L a ha (homogeneousMap H K b hb q) =
      homogeneousMap H L (a * b) (fun h hh => by
        simpa [mul_assoc] using ha _ (hb h hh)) q := by
  induction q using QuotientGroup.induction_on with
  | H g => simp [mul_assoc]

/-- `R_a` is an equivalence of `G`-spaces when `a H a⁻¹ = K`, with inverse `R_{a⁻¹}`. -/
def homogeneousEquivariantHomeomorph (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)
    (ha' : ∀ k ∈ K, a⁻¹ * k * a⁻¹⁻¹ ∈ H) : EquivariantHomeomorph G (G ⧸ H) (G ⧸ K) where
  toFun := homogeneousMap H K a ha
  invFun := homogeneousMap K H a⁻¹ ha'
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => simp [mul_assoc]
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => simp [mul_assoc]
  continuous_toFun := (homogeneousMap H K a ha).continuous
  continuous_invFun := (homogeneousMap K H a⁻¹ ha').continuous
  map_smul' := (homogeneousMap H K a ha).map_smul

@[simp]
theorem coe_homogeneousEquivariantHomeomorph (a : G) (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K)
    (ha' : ∀ k ∈ K, a⁻¹ * k * a⁻¹⁻¹ ∈ H) :
    ⇑(homogeneousEquivariantHomeomorph a ha ha') = homogeneousMap H K a ha :=
  rfl

end Homogeneous

section Automorphisms

variable (G) in
/-- The group `Homeo_G(X)` of self-equivalences of a `G`-space `X`: the equivariant
self-homeomorphisms, a subgroup of the homeomorphism group under composition. -/
def equivariantHomeomorphSubgroup (X : Type*) [TopologicalSpace X] [MulAction G X] :
    Subgroup (X ≃ₜ X) where
  carrier := {e | ∀ (g : G) (x : X), e (g • x) = g • e x}
  one_mem' _ _ := rfl
  mul_mem' {e f} he hf g x := by
    simp only [mem_ofPred_eq, Homeomorph.mul_apply] at he hf ⊢
    rw [hf, he]
  inv_mem' {e} he g x := by
    simp only [mem_ofPred_eq, Homeomorph.inv_apply] at he ⊢
    apply e.injective
    rw [he, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

variable [IsTopologicalGroup G] (H : Subgroup G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An element of the normalizer conjugates `H` into itself. -/
theorem conj_mem_of_mem_normalizer {a : G} (ha : a ∈ Subgroup.normalizer (H : Set G)) :
    ∀ h ∈ H, a * h * a⁻¹ ∈ H := fun h hh => (Subgroup.mem_normalizer_iff.1 ha h).1 hh

/-- The homomorphism `N(H) → Homeo_G(G ⧸ H)`, `a ↦ R_a`. -/
def normalizerHom :
    Subgroup.normalizer (H : Set G) →* equivariantHomeomorphSubgroup G (G ⧸ H) where
  toFun a := ⟨(homogeneousEquivariantHomeomorph (a : G) (conj_mem_of_mem_normalizer H a.2)
      (conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ a.2))).toHomeomorph,
    (homogeneousEquivariantHomeomorph (a : G) (conj_mem_of_mem_normalizer H a.2)
      (conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ a.2))).map_smul⟩
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => simp [EquivariantHomeomorph.coe_toHomeomorph]
  map_mul' a b := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => simp [EquivariantHomeomorph.coe_toHomeomorph, mul_assoc]

variable {H}

@[simp]
theorem normalizerHom_apply (a : Subgroup.normalizer (H : Set G)) (g : G) :
    (normalizerHom H a : G ⧸ H ≃ₜ G ⧸ H) (g : G ⧸ H) = ((g * (a : G)⁻¹ : G) : G ⧸ H) :=
  rfl

theorem normalizerHom_ker :
    (normalizerHom H).ker = H.subgroupOf (Subgroup.normalizer (H : Set G)) := by
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro ha
    have := DFunLike.congr_fun (congrArg Subtype.val ha) ((1 : G) : G ⧸ H)
    simpa using QuotientGroup.eq.1 this
  · intro ha
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [normalizerHom_apply]
      exact QuotientGroup.eq.2 (by simpa [mul_assoc] using ha)

/-- In a compact group, every equivariant map `G ⧸ H → G ⧸ H` for closed `H` is right translation
`R_a` by an element of `N(H)` and an equivalence of `G`-spaces (Corollary I.4.3 of Bredon,
*Introduction to Compact Transformation Groups*): `a H a⁻¹ ⊆ H` forces `a ∈ N(H)`
(Proposition 0.1.9). -/
theorem exists_mem_normalizer_of_equivariantMap [CompactSpace G] (hH : IsClosed (H : Set G))
    (f : EquivariantMap G (G ⧸ H) (G ⧸ H)) :
    ∃ a ∈ Subgroup.normalizer (H : Set G), (∀ g : G, f (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ H)) ∧
      ∃ e : EquivariantHomeomorph G (G ⧸ H) (G ⧸ H), ⇑e = ⇑f := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_homogeneousMap f
  have hN : a ∈ Subgroup.normalizer (H : Set G) := (mem_normalizer_iff_forall_conj_mem hH).2 ha
  exact ⟨a, hN, fun g => rfl, homogeneousEquivariantHomeomorph a ha
    (conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ hN)), rfl⟩

theorem normalizerHom_surjective [CompactSpace G] (hH : IsClosed (H : Set G)) :
    Function.Surjective (normalizerHom H) := by
  rintro ⟨e, he⟩
  obtain ⟨a, hN, hf, -⟩ := exists_mem_normalizer_of_equivariantMap hH ⟨⟨e, e.continuous⟩, he⟩
  refine ⟨⟨a, hN⟩, Subtype.ext (Homeomorph.ext fun q => ?_)⟩
  induction q using QuotientGroup.induction_on with
  | H g => exact (hf g).symm

/-- In a compact group, the normalizer of a closed subgroup is closed. -/
theorem isClosed_normalizer [CompactSpace G] (hH : IsClosed (H : Set G)) :
    IsClosed (Subgroup.normalizer (H : Set G) : Set G) := by
  have : (Subgroup.normalizer (H : Set G) : Set G) =
      ⋂ h ∈ H, (fun a => a * h * a⁻¹) ⁻¹' (H : Set G) := by
    ext a
    simp only [SetLike.mem_coe, mem_normalizer_iff_forall_conj_mem hH, mem_iInter, mem_preimage]
  rw [this]
  exact isClosed_biInter fun h _ => hH.preimage (by fun_prop)

/-- For compact `G` and closed `H`, `a ↦ R_a` induces an isomorphism `N(H) ⧸ H ≃* Homeo_G(G ⧸ H)`
(Corollary I.4.3 of Bredon, *Introduction to Compact Transformation Groups*). -/
noncomputable def normalizerQuotientMulEquiv [CompactSpace G] (hH : IsClosed (H : Set G)) :
    Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G)) ≃*
      equivariantHomeomorphSubgroup G (G ⧸ H) :=
  (QuotientGroup.quotientMulEquivOfEq normalizerHom_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizerHom_surjective hH))

@[simp]
theorem normalizerQuotientMulEquiv_mk [CompactSpace G] (hH : IsClosed (H : Set G))
    (a : Subgroup.normalizer (H : Set G)) :
    normalizerQuotientMulEquiv hH (a : Subgroup.normalizer (H : Set G) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G))) = normalizerHom H a :=
  rfl

/-- The isomorphism `N(H) ⧸ H ≃* Homeo_G(G ⧸ H)` is a homeomorphism onto its image in
`C(G ⧸ H, G ⧸ H)` with the compact-open topology (Corollary I.4.3 of Bredon, *Introduction to
Compact Transformation Groups*): the map is continuous because the right translation action
`G ⧸ H × N(H) → G ⧸ H` is continuous, and `N(H) ⧸ H` is compact. -/
theorem isEmbedding_normalizerQuotientMulEquiv [CompactSpace G] (hH : IsClosed (H : Set G)) :
    Topology.IsEmbedding fun q => ((normalizerQuotientMulEquiv hH q : G ⧸ H ≃ₜ G ⧸ H) :
      C(G ⧸ H, G ⧸ H)) := by
  have : IsClosed (H : Set G) := hH
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  refine (Continuous.isClosedEmbedding ?_ fun q q' hqq' => ?_).isEmbedding
  · refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    let N := Subgroup.normalizer (H : Set G)
    have hq : Topology.IsQuotientMap (Prod.map (id : N → N) (QuotientGroup.mk : G → G ⧸ H)) :=
      (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
    let Ψ : C(N × G ⧸ H, G ⧸ H) := ⟨fun p => (normalizerHom H p.1 : G ⧸ H ≃ₜ G ⧸ H) p.2,
      hq.continuous_iff.2 (QuotientGroup.continuous_mk.comp
        (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv))⟩
    convert (ContinuousMap.curry Ψ).continuous using 1
    funext a
    ext x
    rfl
  · apply (normalizerQuotientMulEquiv hH).injective
    exact Subtype.ext (Homeomorph.ext fun x => DFunLike.congr_fun hqq' x)

/-- If there are equivariant maps `G ⧸ H → G ⧸ K` and `G ⧸ K → G ⧸ H` (with `G` compact and `H`
closed), then both are equivalences of `G`-spaces and `H` is conjugate to `K` (Corollary I.4.4 of
Bredon, *Introduction to Compact Transformation Groups*). -/
theorem equivariantHomeomorph_of_equivariantMap_of_equivariantMap [CompactSpace G] {K : Subgroup G}
    (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) (G ⧸ K))
    (f' : EquivariantMap G (G ⧸ K) (G ⧸ H)) :
    (∃ e : EquivariantHomeomorph G (G ⧸ H) (G ⧸ K), ⇑e = ⇑f) ∧
      (∃ e : EquivariantHomeomorph G (G ⧸ K) (G ⧸ H), ⇑e = ⇑f') ∧
        ∃ a : G, H.map (MulAut.conj a).toMonoidHom = K := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_homogeneousMap f
  obtain ⟨b, hb, rfl⟩ := exists_eq_homogeneousMap f'
  -- `b a` normalizes `H`, by Proposition 0.1.9.
  have hba : b * a ∈ Subgroup.normalizer (H : Set G) := (mem_normalizer_iff_forall_conj_mem hH).2
    fun h hh => by simpa [mul_assoc] using hb _ (ha h hh)
  have hba' := conj_mem_of_mem_normalizer H (Subgroup.inv_mem _ hba)
  have ha' : ∀ k ∈ K, a⁻¹ * k * a⁻¹⁻¹ ∈ H := fun k hk => by
    simpa [mul_assoc] using hba' _ (hb k hk)
  have hb' : ∀ h ∈ H, b⁻¹ * h * b⁻¹⁻¹ ∈ K := fun h hh => by
    simpa [mul_assoc] using ha _ (hba' h hh)
  refine ⟨⟨homogeneousEquivariantHomeomorph a ha ha', rfl⟩,
    ⟨homogeneousEquivariantHomeomorph b hb hb', rfl⟩, a, ?_⟩
  ext k
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨h, hh, hk⟩ => hk ▸ ha h hh, fun hk => ⟨a⁻¹ * k * a, by simpa using ha' k hk, ?_⟩⟩
  group

end Automorphisms

end TopComb
