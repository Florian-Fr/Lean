module

public import TopComb.BurnsideRing.Basic
public import TopComb.EquivariantHomotopy.StableStem.DegreeSum

/-!
# The degree homomorphism on the ring of stable self-maps of `S⁰`

Let `G` be a finite group. A stable self-map of `S⁰` is represented by a pointed `G`-map
`f : S^V → S^V` for a complex representation `V`, and it has the degrees `deg f^H` for the subgroups
`H` of `G` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 156).

* `TopComb.stemDegree H : ω₀ᴳ →+* ℤ`: the ring homomorphism `[f] ↦ deg f^H`; the formula
  `TopComb.stemDegree_stemClass` holds for each representative with `V^H ≠ 0`.
* `TopComb.stemGhostHom : ω₀ᴳ →+* ∏_{(H)} ℤ`: all degrees together, indexed by conjugacy classes.
* `TopComb.stemGhostHom_injective`: the degrees determine the element of `ω₀ᴳ`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G]

section

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-- Suspension on the other side does not change the degrees `deg f^H` with `U^H ≠ 0`. -/
theorem sphereFixedDegree_smash_id (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) {H : Subgroup G} (hH : 0 < finrank ℝ (repFixed U H)) :
    sphereFixedDegree (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)) H =
      sphereFixedDegree f H := by
  refine (congrArg (fun F ↦ sphereFixedDegree F H)
    (sphereSmash_swap (φ.restrictScalars ℝ) hφ f (.id G ∞))).trans ?_
  exact sphereFixedDegree_id_smash ((LinearEquiv.prodComm ℂ V U).trans φ)
    (fun k p ↦ hφ k (p.2, p.1)) f hH

/-- Representatives of the same element of `ω₀ᴳ` on the same sphere have the same degrees. -/
theorem sphereFixedDegree_eq_of_stemClass_eq_same {f f' : SphereSelfMap G V} {H : Subgroup G}
    (hH : 0 < finrank ℝ (repFixed V H)) (h : stemClass f = stemClass f') :
    sphereFixedDegree f H = sphereFixedDegree f' H := by
  obtain ⟨U, hU⟩ := stemClass_eq_iff.1 h
  have h1 := sphereFixedDegree_id_smash (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : G) _ ↦ rfl)
  exact (h1 f hH).symm.trans ((sphereFixedDegree_eq_of_homotopic hU H).trans (h1 f' hH))

/-- **The degrees are well defined on `ω₀ᴳ`**: if `f : S^V → S^V` and `f' : S^U → S^U` represent the
same element, then `deg f^H = deg f'^H`, provided that `V^H` and `U^H` are not zero. -/
theorem sphereFixedDegree_eq_of_stemClass_eq {f : SphereSelfMap G V} {f' : SphereSelfMap G U}
    {H : Subgroup G} (hV : 0 < finrank ℝ (repFixed V H)) (hU : 0 < finrank ℝ (repFixed U H))
    (h : stemClass f = stemClass f') : sphereFixedDegree f H = sphereFixedDegree f' H := by
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ (U × V) (k • p) =
    k • LinearEquiv.refl ℂ (U × V) p := fun _ _ ↦ rfl
  refine (sphereFixedDegree_id_smash _ hr f hV).symm.trans
    (Eq.trans ?_ (sphereFixedDegree_smash_id _ hr f' hU))
  refine sphereFixedDegree_eq_of_stemClass_eq_same ?_
    ((stemClass_id_smash _ hr f).trans (h.trans (stemClass_smash_id _ hr f').symm))
  rw [finrank_repFixed_prod]
  omega

end

variable [Finite G]

/-- The degree `deg f^H` of a representative `f` of a stable self-map of `S⁰`, taken on a sphere
`S^{ℂ ⊕ M}`. -/
def stemDegreeFun (H : Subgroup G) (z : StableStem G) : ℤ :=
  sphereFixedDegree (exists_common_stemClass z z).choose_spec.choose H

omit [Finite G] in
theorem stemDegreeFun_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] {H : Subgroup G}
    (hH : 0 < finrank ℝ (repFixed V H)) (f : SphereSelfMap G V) :
    stemDegreeFun H (stemClass f) = sphereFixedDegree f H :=
  sphereFixedDegree_eq_of_stemClass_eq (zero_lt_two.trans_le (two_le_finrank_line H)) hH
    (exists_common_stemClass (stemClass f) (stemClass f)).choose_spec.choose_spec.choose_spec.1

/-- **The degree homomorphism** `ω₀ᴳ → ℤ`, `[f] ↦ deg f^H`, for a subgroup `H` of `G`
(T. tom Dieck, *Transformation Groups*, p. 156). It is a homomorphism of rings. -/
def stemDegree (H : Subgroup G) : StableStem G →+* ℤ where
  toFun := stemDegreeFun H
  map_one' := by
    have h := two_le_finrank_line (G := G) (V := TrivialLine G) H
    rw [← stemClass_id (V := TrivialLine G × TrivialLine G),
      stemDegreeFun_stemClass (zero_lt_two.trans_le h), sphereFixedDegree_id h]
  map_zero' := by
    have h := zero_lt_two.trans_le (two_le_finrank_line (G := G) (V := TrivialLine G) H)
    rw [← stemClass_const (V := TrivialLine G × TrivialLine G), stemDegreeFun_stemClass h,
      sphereFixedDegree_const h]
  map_mul' z w := by
    obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass z w
    have h := zero_lt_two.trans_le (two_le_finrank_line (G := G) (V := M.Space) H)
    rw [← stemClass_comp, stemDegreeFun_stemClass h, stemDegreeFun_stemClass h,
      stemDegreeFun_stemClass h, sphereFixedDegree_comp]
  map_add' z w := by
    obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass z w
    have h := zero_lt_two.trans_le (two_le_finrank_line (G := G) (V := M.Space) H)
    rw [← stemClass_sphereSum, stemDegreeFun_stemClass h, stemDegreeFun_stemClass h,
      stemDegreeFun_stemClass h, sphereFixedDegree_sphereSum]

/-- The value of the degree homomorphism at the element represented by `f : S^V → S^V` is `deg f^H`,
if `V^H ≠ 0`. -/
theorem stemDegree_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] {H : Subgroup G}
    (hH : 0 < finrank ℝ (repFixed V H)) (f : SphereSelfMap G V) :
    stemDegree H (stemClass f) = sphereFixedDegree f H := stemDegreeFun_stemClass hH f

/-- The value of the degree homomorphism at the element represented by a self-map of `S^{ℂ ⊕ V}`. -/
theorem stemDegree_stemClass_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] (H : Subgroup G)
    (f : SphereSelfMap G (TrivialLine G × V)) :
    stemDegree H (stemClass f) = sphereFixedDegree f H :=
  stemDegree_stemClass (zero_lt_two.trans_le (two_le_finrank_line (V := V) H)) f

omit [Finite G] in
/-- The degree of a smash product: `deg (f ∧ g)^H = deg f^H · deg g^H`. -/
theorem sphereFixedDegree_smash {U V W : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
    [SMulCommClass G ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) (g : SphereSelfMap G V) {H : Subgroup G}
    (hU : 0 < finrank ℝ (repFixed U H)) (hV : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree (sphereSmash (φ.restrictScalars ℝ) hφ f g) H =
      sphereFixedDegree f H * sphereFixedDegree g H := by
  refine (congrArg (fun F ↦ sphereFixedDegree F H)
    (sphereSmash_comp (φ.restrictScalars ℝ) hφ f (.id G ∞) (.id G ∞) g)).trans ?_
  rw [sphereFixedDegree_comp]
  exact congrArg₂ (· * ·) (sphereFixedDegree_smash_id φ hφ f hU)
    (sphereFixedDegree_id_smash φ hφ g hV)

/-- Conjugate subgroups have the same degree homomorphism. -/
theorem stemDegree_eq_of_isConjugate {H L : Subgroup G} (h : Subgroup.IsConjugate H L) :
    stemDegree H = stemDegree L := by
  ext z
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass z z
  rw [stemDegree_stemClass_line, stemDegree_stemClass_line, sphereFixedDegree_eq_of_isConjugate f h]

/-- **The injectivity of the degrees** (tom Dieck, p. 156 and Exercise II.(8.13).5): two elements of
`ω₀ᴳ` with the same degrees for all subgroups are equal. -/
theorem stableStem_ext {z w : StableStem G}
    (h : ∀ H : Subgroup G, stemDegree H z = stemDegree H w) :
    z = w := by
  obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass z w
  refine stemClass_eq_of_homotopic ((sphereSelfMap_homotopic_iff hasEvenGaps_line f g).2 fun H ↦ ?_)
  have h1 := h H
  rwa [stemDegree_stemClass_line, stemDegree_stemClass_line] at h1

variable (G) in
/-- **The degree map** `δ : ω₀ᴳ → C(G)`, `[f] ↦ ((H) ↦ deg f^H)`, a homomorphism to the ring of
integral functions on the set of conjugacy classes of subgroups (tom Dieck, p. 156). -/
def stemGhostHom : StableStem G →+* (OrbitType G → ℤ) := RingHom.pi fun o ↦ stemDegree o.out

theorem stemGhostHom_apply (z : StableStem G) (o : OrbitType G) :
    stemGhostHom G z o = stemDegree o.out z := rfl

theorem stemGhostHom_mk (z : StableStem G) (H : Subgroup G) :
    stemGhostHom G z (OrbitType.mk H) = stemDegree H z := by
  have h : Subgroup.IsConjugate (OrbitType.mk H).out H :=
    OrbitType.mk_eq_mk_iff.1 (Quotient.out_eq (OrbitType.mk H))
  rw [stemGhostHom_apply, stemDegree_eq_of_isConjugate h]

/-- **The degree map `δ` is injective** (tom Dieck, p. 156 and Exercise II.(8.13).5). -/
theorem stemGhostHom_injective : Function.Injective (stemGhostHom G) := fun z w h ↦
  stableStem_ext fun H ↦ by rw [← stemGhostHom_mk, h, stemGhostHom_mk]

end TopComb
