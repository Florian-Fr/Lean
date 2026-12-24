module

public import TopComb.EquivariantHomotopy.AdmissibleStable.StemRing
public import TopComb.EquivariantHomotopy.StableStem.DegreeHom

/-!
# The degree homomorphisms on the stable stem of an arbitrary group

Let `G` be a group and let `𝒜` be a class of complex representations of `G`, for example the class
of the continuous representations of a compact Lie group. Let `ω₀ᴳ` be the ring of the stable
self-maps of `S⁰` over `𝒜`. For a subgroup `H` of `G` this file constructs the ring homomorphism
`d_H : ω₀ᴳ → ℤ`, `d_H [f] = deg f^H` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.8, p. 156). For finite groups it is `TopComb.stemDegree`.

* `TopComb.sphereFixedDegree_sphereSum_any`: `deg (f + g)^H = deg f^H + deg g^H`, for all groups.
* `TopComb.stemDegreeOver`: the ring homomorphism `d_H : ω₀ᴳ → ℤ`.
* `TopComb.stemDegreeOver_stemClassOver`: its value at the class of `f : S^V → S^V`, `V^H ≠ 0`.
* `TopComb.stemDegreeOver_eq_of_isConjugate`: `d_H` depends only on the conjugacy class of `H`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### The degree of a sum -/

section Sum

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  {T : Type} [Group T] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] [DistribMulAction T F]

omit [SMulCommClass G ℂ V] in
/-- The first half of the pinch map of `S^{ℂ ⊕ V}` is compatible with linear maps `F → V`. -/
theorem complexPinch_left_natural (i : F → V) (z : ℂ) (v : F) :
    (complexPinch G V).left.1 ((((z : TrivialLine G), i v) : TrivialLine G × V) :
        OnePoint (TrivialLine G × V)) =
      ((complexPinch T F).left.1 ((((z : TrivialLine T), v) : TrivialLine T × F) :
        OnePoint (TrivialLine T × F))).map (fun p ↦ ((p.1 : TrivialLine G), i p.2)) := by
  refine (complexPinch_left_coe G V z (i v)).trans
    (Eq.trans ?_ (congrArg _ (complexPinch_left_coe T F z v)).symm)
  change _ = OnePoint.map _ (((linePinch G).left.1
    (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim ∞ _)
  cases (linePinch G).left.1 (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z) <;> rfl

omit [SMulCommClass G ℂ V] in
/-- The second half of the pinch map of `S^{ℂ ⊕ V}` is compatible with linear maps `F → V`. -/
theorem complexPinch_right_natural (i : F → V) (z : ℂ) (v : F) :
    (complexPinch G V).right.1 ((((z : TrivialLine G), i v) : TrivialLine G × V) :
        OnePoint (TrivialLine G × V)) =
      ((complexPinch T F).right.1 ((((z : TrivialLine T), v) : TrivialLine T × F) :
        OnePoint (TrivialLine T × F))).map (fun p ↦ ((p.1 : TrivialLine G), i p.2)) := by
  refine (complexPinch_right_coe G V z (i v)).trans
    (Eq.trans ?_ (congrArg _ (complexPinch_right_coe T F z v)).symm)
  change _ = OnePoint.map _ (((linePinch G).right.1
    (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim ∞ _)
  cases (linePinch G).right.1 (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z) <;> rfl

/-- For the trivial group `T` and an isomorphism `j : F ≅ V^H` the sum of two self-maps of
`S^{ℂ ⊕ V}` restricts to the sum of the restrictions. -/
theorem restrictSphere_sphereSum [Subsingleton T] {H : Subgroup G} (j : F ≃ₗ[ℝ] repFixed V H)
    (e : (TrivialLine T × F) ≃ₗ[ℝ] repFixed (TrivialLine G × V) H)
    (he : ∀ z v, (e (z, v)).1 = ((z : ℂ), (j v).1))
    (f g : SphereSelfMap G (TrivialLine G × V)) :
    restrictSphere T e (sphereSum f g) =
      sphereSum (restrictSphere T e f) (restrictSphere T e g) := by
  have hS (z : OnePoint (TrivialLine T × F)) : (fixedSphereOfEquiv e z).1 =
      z.map (fun p ↦ (((p.1 : ℂ) : TrivialLine G), (j p.2).1)) := by
    cases z with
    | infty => rfl
    | coe p => exact congrArg OnePoint.some (he p.1 p.2)
  have hl (z : OnePoint (TrivialLine T × F)) : (complexPinch G V).left.1 (fixedSphereOfEquiv e z).1
      = (fixedSphereOfEquiv e ((complexPinch T F).left.1 z)).1 := by
    rw [hS, hS]
    cases z with
    | infty =>
      exact (complexPinch G V).left.2.trans
        (congrArg (OnePoint.map _) (complexPinch T F).left.2.symm)
    | coe p => exact complexPinch_left_natural (T := T) (fun v ↦ (j v).1) p.1 p.2
  have hr (z : OnePoint (TrivialLine T × F)) : (complexPinch G V).right.1 (fixedSphereOfEquiv e z).1
      = (fixedSphereOfEquiv e ((complexPinch T F).right.1 z)).1 := by
    rw [hS, hS]
    cases z with
    | infty =>
      exact (complexPinch G V).right.2.trans
        (congrArg (OnePoint.map _) (complexPinch T F).right.2.symm)
    | coe p => exact complexPinch_right_natural (T := T) (fun v ↦ (j v).1) p.1 p.2
  refine Subtype.ext (EquivariantMap.ext fun z ↦ (fixedSphereOfEquiv e).injective (Subtype.ext ?_))
  refine (fixedSphereOfEquiv_restrictSphere e (sphereSum f g) z).trans ?_
  rcases (complexPinch T F).disj z with h | h
  · have h' : (complexPinch G V).left.1 (fixedSphereOfEquiv e z).1 = ∞ := by rw [hl, h]; rfl
    rw [sphereSum_of_left f g h', hr, sphereSum_of_left _ _ h, fixedSphereOfEquiv_restrictSphere]
  · have h' : (complexPinch G V).right.1 (fixedSphereOfEquiv e z).1 = ∞ := by rw [hr, h]; rfl
    rw [sphereSum_of_right f g h', hl, sphereSum_of_right _ _ h, fixedSphereOfEquiv_restrictSphere]

/-- **The degree of a sum**, for an arbitrary group `G`: `deg (f + g)^H = deg f^H + deg g^H` for
pointed `G`-maps `f, g : S^{ℂ ⊕ V} → S^{ℂ ⊕ V}`. -/
theorem sphereFixedDegree_sphereSum_any (f g : SphereSelfMap G (TrivialLine G × V))
    (H : Subgroup G) :
    sphereFixedDegree (sphereSum f g) H = sphereFixedDegree f H + sphereFixedDegree g H := by
  obtain ⟨k, hk⟩ := even_finrank_repFixed (E := V) H
  let M : ComplexModule (Equiv.Perm Empty) := ⟨k, 1⟩
  have hM : finrank ℝ M.Space = finrank ℝ (repFixed V H) := by
    change finrank ℝ (Fin k → ℂ) = _
    rw [finrank_real_of_complex, finrank_fin_fun, hk, two_mul]
  let j : M.Space ≃ₗ[ℝ] repFixed V H := LinearEquiv.ofFinrankEq _ _ hM
  let e : (TrivialLine (Equiv.Perm Empty) × M.Space) ≃ₗ[ℝ] repFixed (TrivialLine G × V) H :=
    { toFun p := ⟨((p.1 : ℂ), (j p.2).1), fun h hh ↦ Prod.ext rfl ((j p.2).2 h hh)⟩
      map_add' p q := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (j.map_add p.2 q.2)))
      map_smul' c p := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (j.map_smul c p.2)))
      invFun q := ((q.1.1 : ℂ), j.symm ⟨q.1.2, fun h hh ↦ congrArg Prod.snd (q.2 h hh)⟩)
      left_inv p := Prod.ext rfl (j.symm_apply_apply p.2)
      right_inv q := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (j.apply_symm_apply _))) }
  rw [← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) e,
    ← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) e,
    ← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) e,
    restrictSphere_sphereSum j e fun _ _ ↦ rfl]
  exact sphereFixedDegree_sphereSum _ _ ⊤

end Sum

/-! ### The degree homomorphism -/

variable {G : Type} [Group G]

/-- The degree homomorphism `ω₀ᴳ → ℤ`, `[f] ↦ deg f^H`, on the stable self-maps of `S⁰` over all
complex representations of an arbitrary group `G`. -/
def stemDegreeAny (H : Subgroup G) : StableStem G →+* ℤ where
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
      stemDegreeFun_stemClass h, sphereFixedDegree_sphereSum_any]

/-- For a finite group this is the degree homomorphism `TopComb.stemDegree`. -/
theorem stemDegreeAny_eq_stemDegree [Finite G] (H : Subgroup G) :
    stemDegreeAny H = stemDegree H := RingHom.ext fun _ ↦ rfl

variable {𝒜 : AdmissibleReps G} {V : ComplexRep G}

variable (𝒜) in
/-- **The degree homomorphism** `d_H : ω₀ᴳ → ℤ`, `d_H [f] = deg f^H`, for a class `𝒜` of complex
representations of a group `G` and a subgroup `H` (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 156). It is a homomorphism of rings. -/
def stemDegreeOver (H : Subgroup G) : StableStemOver 𝒜 →+* ℤ :=
  (stemDegreeAny H).comp (StableStemOver.toStableStem 𝒜)

/-- **The value of the degree homomorphism** `d_H` at the element represented by `f : S^V → S^V`
is `deg f^H`, if `V^H ≠ 0`. -/
theorem stemDegreeOver_stemClassOver (hV : V ∈ 𝒜) {H : Subgroup G}
    (hH : 0 < finrank ℝ (repFixed V H)) (f : SphereSelfMap G V) :
    stemDegreeOver 𝒜 H (stemClassOver hV f) = sphereFixedDegree f H :=
  (congrArg (stemDegreeAny H) (StableStemOver.toStableStem_stemClassOver hV f)).trans
    (stemDegreeFun_stemClass hH f)

/-- The value of the degree homomorphism at the element represented by a self-map of `S^{ℂ ⊕ V}`. -/
theorem stemDegreeOver_stemClassOver_line (hV : V ∈ 𝒜) (H : Subgroup G)
    (f : SphereSelfMap G (TrivialLine G × V)) :
    stemDegreeOver 𝒜 H (stemClassOver (V := (ComplexRep.line G).prod V)
      (AdmissibleReps.line_prod_mem hV) f) = sphereFixedDegree f H :=
  stemDegreeOver_stemClassOver (V := (ComplexRep.line G).prod V) _
    (zero_lt_two.trans_le (two_le_finrank_line (V := V) H)) f

/-- Two elements of `ω₀ᴳ` are represented by self-maps of a common sphere `S^{ℂ ⊕ V}`. -/
theorem exists_common_stemClassOver (z w : StableStemOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (f g : SphereSelfMap G (TrivialLine G × V)),
      stemClassOver (V := (ComplexRep.line G).prod V) (AdmissibleReps.line_prod_mem hV) f = z ∧
      stemClassOver (V := (ComplexRep.line G).prod V) (AdmissibleReps.line_prod_mem hV) g = w := by
  obtain ⟨V, hV, c, d, rfl, rfl⟩ := exists_stableClassOver_eq₂ z w
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq (V := (ComplexRep.line G).prod V) c
  obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq (V := (ComplexRep.line G).prod V) d
  exact ⟨V, hV, f, g, rfl, rfl⟩

/-- Conjugate subgroups have the same degree homomorphism. -/
theorem stemDegreeOver_eq_of_isConjugate {H L : Subgroup G} (h : Subgroup.IsConjugate H L) :
    stemDegreeOver 𝒜 H = stemDegreeOver 𝒜 L := by
  ext z
  obtain ⟨M, hM, f, -, rfl, -⟩ := exists_common_stemClassOver z z
  rw [stemDegreeOver_stemClassOver_line hM, stemDegreeOver_stemClassOver_line hM,
    sphereFixedDegree_eq_of_isConjugate f h]

/-- For a finite group with the discrete topology the degree homomorphism is
`TopComb.stemDegree` under the comparison `TopComb.StableStemOver.discreteRingEquiv`. -/
theorem stemDegree_discreteRingEquiv [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (H : Subgroup G) (z : StableStemOver (AdmissibleReps.continuous G)) :
    stemDegree H (StableStemOver.discreteRingEquiv z) =
      stemDegreeOver (AdmissibleReps.continuous G) H z := rfl

end TopComb
