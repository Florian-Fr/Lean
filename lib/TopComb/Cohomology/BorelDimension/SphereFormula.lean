module

public import TopComb.Cohomology.BorelDimension.ElementaryFormula
public import TopComb.Cohomology.BorelDimension.FixedSphere
public import TopComb.Cohomology.BorelFormulaDimension

/-!
# Borel's formula for cohomology spheres

Let `G` be a finite elementary abelian `p`-group and `X` a finite dimensional `G`-complex which is a
mod `p` cohomology sphere of dimension `n`. Then every fixed point set `X^H` is a mod `p` cohomology
sphere of some dimension `n(H)`, where the empty set has dimension `-1`, and

`n - n(G) = ∑ (n(H) - n(G))`,

where `H` runs through the subgroups of index `p`. The formula is also shown for paracompact
finitistic spaces with taut fixed point sets, if these are cohomology spheres.

* `TopComb.BorelDimension.HasSphereDim`: the dimension of a cohomology sphere, `-1` for `∅`;
* `TopComb.BorelDimension.IsLocalizable`, `isLocalizable_of_complex`: the conditions on the space;
* `TopComb.BorelDimension.exists_hasSphereDim_fixed`: the fixed point sets are spheres;
* `TopComb.BorelDimension.borelFormula`, `TopComb.BorelDimension.borelFormula_of_finitistic`: the
  formula and the factorization of the Euler class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti

namespace TopComb.BorelDimension

open BorelEuler BorelFormula ElementaryLocalization Volovikov MvPolynomial

/-! ### Dimensions -/

section Dim

variable (p : ℕ) [Fact p.Prime]

/-- The space `X` is a mod `p` cohomology sphere of dimension `n`, where the empty set is a sphere
of dimension `-1`. -/
def HasSphereDim (X : Type) [TopologicalSpace X] (n : ℤ) : Prop :=
  (IsEmpty X ∧ n = -1) ∨ ∃ m : ℕ, n = m ∧ IsSphere p X m

variable {p} {X : Type} [TopologicalSpace X]

theorem hasSphereDim_of_isSphere {n : ℕ} (h : IsSphere p X n) : HasSphereDim p X n :=
  .inr ⟨n, rfl, h⟩

/-- The dimension of a cohomology sphere is unique. -/
theorem HasSphereDim.unique {n n' : ℤ} (h : HasSphereDim p X n) (h' : HasSphereDim p X n') :
    n = n' := by
  rcases h with ⟨h, rfl⟩ | ⟨m, rfl, h⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨m', rfl, h'⟩
  · rfl
  · exact (not_isEmpty_of_nonempty X (h := h'.nonempty) h).elim
  · exact (not_isEmpty_of_nonempty X (h := h.nonempty) h').elim
  · obtain ⟨u, hu⟩ := h.exists_orientation
    rw [h'.eq_of_ne_zero hu]

/-- The cone pair of a cohomology sphere of dimension `n` with an action of a finite `p`-group has
a Thom class in degree `n + 1`. -/
theorem HasSphereDim.exists_isThomClass {G : Type} [Group G] (hG : IsPGroup p G) [MulAction G X]
    [ContinuousConstSMul G X] {n : ℤ} (h : HasSphereDim p X n) :
    ∃ (d : ℕ) (t : Rel G X (ZMod p) d), n + 1 = d ∧ IsThomClass (coneBase G X) t := by
  rcases h with ⟨h, rfl⟩ | ⟨m, rfl, h⟩
  · obtain ⟨u, hu⟩ := exists_isGenerator_of_isEmpty (k := ZMod p) G X
    obtain ⟨t, -, ht⟩ := exists_borelThomClass _ hu (isInvariantClass_of_isPGroup _ hG hu)
    exact ⟨0, t, by simp, ht⟩
  · obtain ⟨u, hu⟩ := exists_isGenerator_of_isSphere G h
    obtain ⟨t, -, ht⟩ := exists_borelThomClass _ hu (isInvariantClass_of_isPGroup _ hG hu)
    exact ⟨m + 1, t, by push_cast; rfl, ht⟩

end Dim

/-! ### Conditions on the space -/

section Localizable

variable (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G]
  (X : Type) [TopologicalSpace X] [MulAction G X]

/-- The conditions on a `G`-space under which the localization theorem holds for the fixed point
sets of all subgroups `H`: the inclusion of `X^H` is a cofibration, and the complement of `X^H` is
covered by finitely many open invariant sets with equivariant maps to orbits `G/K`, `H ⊄ K`. -/
structure IsLocalizable : Prop where
  cofibration : ∀ H : Subgroup G, IsGCofibration G (fixed H X : Set X)
  finiteType : ∀ H : Subgroup G,
    IsFiniteSType (ZMod p) (denominators p H) (subMulActionCompl (fixed H X))

variable {p G X} [DiscreteTopology G] [Finite G] [ContinuousSMul G X]

/-- Finite dimensional complexes satisfy the conditions. -/
theorem isLocalizable_of_complex (hexp : ∀ g : G, g ^ p = 1) (K : GCWComplex G (univ : Set X))
    {d : ℕ} (hd : K.skeletonLT d = univ) : IsLocalizable p G X where
  cofibration H := (fixed_subcomplex K H).rel.isGCofibration
  finiteType H := by
    let L := (fixed_subcomplex K H).rel
    have he : L.skeletonLT d = univ := by
      change (fixed H X : Set X) ∪ K.skeletonLT d = univ
      rw [hd, union_univ]
    refine OrbitCover.finiteType_cells L he (Set.toFinite _) fun n j ↦ ?_
    rw [mem_family hexp, ← L.stabilizer_charMap_center]
    exact fun h ↦ (L.charMap_center_mem n j).2
      (L.base_subset_skeletonLT n ((mem_fixed H _).mpr h))

omit [DiscreteTopology G] in
/-- The fixed point sets of a mod `p` cohomology sphere are mod `p` cohomology spheres. -/
theorem IsLocalizable.exists_hasSphereDim_fixed [T2Space X] (hX : IsLocalizable p G X)
    (hexp : ∀ g : G, g ^ p = 1) {n : ℤ} (h : HasSphereDim p X n) (H : Subgroup G) :
    ∃ m ≤ n, HasSphereDim p (fixed H X) m := by
  rcases h with ⟨h, rfl⟩ | ⟨n, rfl, h⟩
  · exact ⟨-1, le_rfl, .inl ⟨inferInstance, rfl⟩⟩
  · rcases isEmpty_or_isSphere_fixed hexp (fun g ↦ hX.cofibration _) (fun g ↦ hX.finiteType _) h H
      with h' | ⟨r, hr, h'⟩
    · exact ⟨-1, by omega, .inl ⟨h', rfl⟩⟩
    · exact ⟨r, by exact_mod_cast hr, .inr ⟨r, rfl, h'⟩⟩

local notation "F" => ModuleCat.of (ZMod p) (ZMod p)

omit [DiscreteTopology G] [Finite G] in
/-- The localization theorem at the subgroup `H`. -/
theorem IsLocalizable.isBorelLocalIso [T2Space X] (hX : IsLocalizable p G X) (H : Subgroup G) :
    IsBorelLocalIso F (denominators p H) (subMulActionIncl (fixed H X)) :=
  borelLocalization _ (multiplicative p H) (isClosed_fixed H)
    (isBorelTaut_of_cofibration _ _ (hX.cofibration H)) (hX.finiteType H)

omit [Finite G] in
/-- On the fixed point set of a hyperplane `H` the restriction to the stationary points is an
isomorphism after localization at the powers of the character with kernel `H`. -/
theorem IsLocalizable.isBorelLocalIso_fixedInclusion [T2Space X] (hX : IsLocalizable p G X)
    (hexp : ∀ g : G, g ^ p = 1) (H : Hyperplane p G) :
    IsBorelLocalIso F {a | BorelClass.Powers (linear H.character) a}
      (fixedInclusion X H.val) := by
  let A := fixed H.val X
  let D := fixedSetSubMulAction G A
  have hD (x : A) : x ∈ D ↔ x.1 ∈ fixed (⊤ : Subgroup G) X := by
    rw [fixed_top]
    exact ⟨fun h g ↦ congrArg Subtype.val (h g), fun h g ↦ Subtype.ext (h g)⟩
  have : ContinuousSMul G A := ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩
  have htaut : IsBorelTaut F D := isBorelTaut_of_cofibration _ _
    (isGCofibration_restrict (hX.cofibration ⊤) (A : Set X) (fun f hf x hx h ↦ by
      rw [← show f (h • x) = h • f x from hf h x, hx h]) id (fun _ _ ↦ rfl) hD)
  have hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers (linear H.character) a}
      (subMulActionCompl D) := by
    classical
    obtain ⟨r, U, L, hU, hcov, hL, hf⟩ := hX.finiteType ⊤
    let j : C(subMulActionCompl D, subMulActionCompl (fixed (⊤ : Subgroup G) X)) :=
      ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 ((hD _).2 h)⟩, by fun_prop⟩
    refine ⟨r, fun i ↦ ⟨j ⁻¹' U i, fun c x hx ↦ (U i).smul_mem c hx⟩, fun _ ↦ H.val,
      fun i ↦ (hU i).preimage j.continuous, fun x ↦ hcov (j x),
      fun _ ↦ ⟨_, .self, linear_vanishesOn _ _ H.ker_character.ge⟩, fun i ↦ ?_⟩
    obtain ⟨q⟩ := hf i
    by_cases hH : L i = H.val
    · rw [← hH]
      exact ⟨{ toFun := fun x ↦ q ⟨j x.1, x.2⟩
               continuous_toFun := by fun_prop
               map_smul' := fun c x ↦ q.map_smul c ⟨j x.1, x.2⟩ }⟩
    · have hemp (x : subMulActionCompl D) (hx : j x ∈ U i) : False := by
        have h1 := (mem_family hexp _ _).1 (hL i)
        have hle : H.val ≤ L i := fun h hh ↦ by
          have h2 : h • (⟨j x, hx⟩ : U i) = ⟨j x, hx⟩ :=
            Subtype.ext (Subtype.ext (x.1.2 ⟨h, hh⟩))
          have h3 := (q.map_smul h ⟨j x, hx⟩).symm.trans (congrArg q h2)
          obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (q ⟨j x, hx⟩ : G ⧸ L i)
          have h4 : (QuotientGroup.mk (h * z) : G ⧸ L i) = QuotientGroup.mk z :=
            (congrArg (h • ·) hz).trans (h3.trans hz.symm)
          have h5 := QuotientGroup.eq.1 h4.symm
          rwa [mul_comm h, inv_mul_cancel_left] at h5
        refine h1 (top_le_iff.2 ((Subgroup.isCoatom_of_index_prime
          (show H.val.index.Prime by rw [H.property]; exact Fact.out)).2 _
            (lt_of_le_of_ne hle (Ne.symm hH))))
      exact ⟨{ toFun := fun x ↦ (hemp x.1 x.2).elim
               continuous_toFun := continuous_iff_continuousAt.2 fun x ↦ (hemp x.1 x.2).elim
               map_smul' := fun c x ↦ (hemp x.1 x.2).elim }⟩
  have hl := borelLocalization F (BorelClass.isMultiplicative_powers (linear H.character))
    (isClosed_fixedSetSubMulAction G A) htaut hfin
  let i : EquivariantMap G (fixedSetSubMulAction G X) D := {
    toFun x := ⟨fixedInclusion X H.val x, fun g => Subtype.ext (x.property g)⟩
    continuous_toFun := (fixedInclusion X H.val).continuous_toFun.subtype_mk _
    map_smul' _ _ := rfl }
  let q : EquivariantMap G D (fixedSetSubMulAction G X) := {
    toFun x := ⟨x.val.val, fun g => congrArg Subtype.val (x.property g)⟩
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    map_smul' _ _ := rfl }
  exact isBorelLocalIso_comp hl i q rfl rfl

end Localizable

/-! ### The formula -/

section Main

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] {σ : Type} [Fintype σ]
  (b : G ≃* Multiplicative (σ → ZMod p)) {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X]

local notation "F" => ModuleCat.of (ZMod p) (ZMod p)

omit [Fintype σ] in
include b in
theorem isPGroup_of_coordinates : IsPGroup p G := fun g ↦ ⟨1, by
  rw [pow_one]; exact pow_eq_one b g⟩

/-- The form of the statement of Borel's formula: there is a class `e` whose polynomial part is up
to a unit the product of the powers `s_H^{m_H}` of the linear forms of the subgroups `H` of index
`p`, the degree of `e` is `n - r`, and `n_H - r = w m_H`, where `w = 1` for `p = 2` and `w = 2` for
odd `p`. -/
structure BorelFactorization (n r : ℤ) (s : Hyperplane p G → ℤ) (e : BorelClass G (ZMod p)) :
    Prop where
  degree : n - r = e.1
  factorization : ∃ m : Hyperplane p G →₀ ℕ,
    Associated ((polynomialPart b).val e) ((hyperplaneForms b).product m) ∧
      ∀ H, s H - r = periodicityDegree p * m H
  lt_iff_dvd : ∀ H, r < s H ↔ (hyperplaneForms b).s H ∣ (polynomialPart b).val e
  sum_eq : ∀ [Fintype (Hyperplane p G)], n - r = ∑ H, (s H - r)

theorem borelFactorization_of {n r : ℤ} {s : Hyperplane p G → ℤ} {e : BorelClass G (ZMod p)}
    {e' : Hyperplane p G → BorelClass G (ZMod p)} (h : DimensionFormula (polynomialPart b) e e')
    (hn : n - r = e.1) (hs : ∀ H, s H - r = (e' H).1) : BorelFactorization b n r s e where
  degree := hn
  factorization := by
    obtain ⟨m, hm, -, hd, -, -⟩ := h
    exact ⟨m, hm, fun H ↦ by rw [hs, hd]; push_cast; rfl⟩
  lt_iff_dvd H := by
    obtain ⟨m, -, -, -, hd, -⟩ := h
    rw [← hd, ← sub_pos, hs]
    exact Int.natCast_pos
  sum_eq := DimensionFormula.integer h hn hs

/-- **Borel's formula** `n - r = ∑ (n(H) - r)` for an elementary abelian `p`-group `G` and a
`G`-space `X` which is a mod `p` cohomology sphere of dimension `n`: here `r` is the dimension of
the set of stationary points and `H` runs through the subgroups of index `p`. The conditions on the
space hold for finite dimensional complexes. The class `e` is the relative Euler class of
`X^G → X` for Thom classes `u` and `t`. -/
theorem borelFormula [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X]
    (hX : IsLocalizable p G X) {n r : ℤ} {s : Hyperplane p G → ℤ} (hn : HasSphereDim p X n)
    (hr : HasSphereDim p (fixedSetSubMulAction G X) r)
    (hs : ∀ H : Hyperplane p G, HasSphereDim p (fixed H.val X) (s H)) :
    ∃ (d d₀ : ℕ) (t : Rel G X (ZMod p) d) (u : Rel G (fixedSetSubMulAction G X) (ZMod p) d₀)
      (e : BorelClass G (ZMod p)), IsThomClass (coneBase G X) t ∧
      IsThomClass (coneBase G (fixedSetSubMulAction G X)) u ∧
      IsRelEuler (subMulActionIncl (fixedSetSubMulAction G X)) u t e ∧
      BorelFactorization b n r s e := by
  have : Finite G := Finite.of_injective _ b.injective
  have hG := isPGroup_of_coordinates b
  obtain ⟨d, t, hd, ht⟩ := hn.exists_isThomClass hG
  obtain ⟨d₀, u, hd₀, hu⟩ := hr.exists_isThomClass hG
  choose d' v hd' hv using fun H ↦ (hs H).exists_isThomClass hG
  have h0 := hX.isBorelLocalIso ⊤
  rw [fixed_top] at h0
  obtain ⟨e, e', he, he', h⟩ := dimensionFormula_of_isBorelLocalIso b
    (W := fun H ↦ fixed H.val X) (j := fun H ↦ subMulActionIncl (fixed H.val X)) (fun H ↦ rfl)
    h0 (fun H ↦ hX.isBorelLocalIso_fixedInclusion (pow_eq_one b) H)
    (fun H ↦ hX.isBorelLocalIso H.val) hu hv ht
  refine ⟨d, d₀, t, u, e, ht, hu, he, borelFactorization_of b h ?_ fun H ↦ ?_⟩
  · obtain ⟨h1, -⟩ := he
    omega
  · obtain ⟨h1, -⟩ := he' H
    have := hd' H
    omega

/-- Borel's formula for paracompact finitistic spaces with taut fixed point sets. -/
theorem borelFormula_of_finitistic [ParacompactSpace X] [ContinuousConstSMul G X]
    (hX : Cech.Finitistic X) (hG : IsBorelTaut F (fixedSetSubMulAction G X))
    (hH : ∀ H : Hyperplane p G, IsBorelTaut F (fixed H.val X))
    (hGH : ∀ H : Hyperplane p G, IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X)))
    {n r : ℤ} {s : Hyperplane p G → ℤ} (hn : HasSphereDim p X n)
    (hr : HasSphereDim p (fixedSetSubMulAction G X) r)
    (hs : ∀ H : Hyperplane p G, HasSphereDim p (fixed H.val X) (s H)) :
    ∃ e : BorelClass G (ZMod p), BorelFactorization b n r s e := by
  have hG' := isPGroup_of_coordinates b
  obtain ⟨d, t, hd, ht⟩ := hn.exists_isThomClass hG'
  obtain ⟨d₀, u, hd₀, hu⟩ := hr.exists_isThomClass hG'
  choose d' v hd' hv using fun H ↦ (hs H).exists_isThomClass hG'
  obtain ⟨e, e', he, he', h⟩ := dimensionFormula b hX hG hH hGH hu hv ht
  refine ⟨e, borelFactorization_of b h ?_ fun H ↦ ?_⟩
  · obtain ⟨h1, -⟩ := he
    omega
  · obtain ⟨h1, -⟩ := he' H
    have := hd' H
    omega

end Main

end TopComb.BorelDimension
