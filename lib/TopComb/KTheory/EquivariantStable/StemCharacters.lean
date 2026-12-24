module

public import TopComb.BurnsideRing.CartanCharacters
public import TopComb.EquivariantHomotopy.StableStem.BurnsideIso
public import TopComb.KTheory.EquivariantStable.EulerClasses
public import TopComb.KTheory.EquivariantStable.StemOperations

/-!
# The two operations of the Burnside ring on equivariant K-theory

Let `G` be a finite group. The homomorphism `χ_G : A(G) → R(G)` which sends a finite `G`-set to its
permutation representation makes the groups `K̃_G^*(X)` into modules over the Burnside ring. A
second structure of a module comes from the stability of the theory and the isomorphism
`A(G) ≅ ω₀ᴳ`. The two structures agree (`TopComb.EquivariantStable.burnside_smul_stableK`; T. tom
Dieck, *Transformation Groups*, de Gruyter 1987, IV (10.22), Exercise 6, p. 292).

The proof computes the coefficient `r ∈ R(G)` in `f^* b_V = r b_V` for a pointed `G`-map
`f : S^V → S^V`: its character is `g ↦ deg f^{⟨g⟩}`
(`TopComb.EquivariantStable.character_selfMap_coefficient`). One restricts to the cyclic group
`C = ⟨g⟩` and to the fixed point set `V^C`. If `V = V^C ⊕ W`, then the restriction of `b_V` to
`S^{V^C}` is `λ₋₁(W) b_{V^C}` (`TopComb.EquivariantStable.pull_summand_complexBottK`), the character
of `λ₋₁(W)` at `g` is not zero, and on `S^{V^C}`, where `C` acts trivially, the coefficient is the
degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology OnePoint Module

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u

/-! ### The restriction of a Bott class to a direct summand -/

section Summand

variable {G : Type u} [Group G] [Finite G]

/-- **The restriction of the Bott class of `U ⊕ V` to `S^U`** is `λ₋₁(V) b_U`. -/
theorem pull_summand_complexBottK {U V W : ComplexRep G} (φ : (U.prod V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (i : OnePoint U →[G] OnePoint W) (hi : Continuous i)
    (hi0 : i ∞ = ∞) (hi1 : ∀ u : U, i u = φ ((u, 0) : U × V)) :
    pullContinuousK i hi (complexBottK W) = eulerElement V • complexBottK U := by
  let μ := sphereSumHom (G := G) (LinearEquiv.refl ℂ (U × V)) fun _ _ ↦ rfl
  have hμ : Continuous μ := continuous_sphereSumHom _ _
  let j : OnePoint U →[G] OnePoint V × OnePoint U :=
    ⟨fun s ↦ (((0 : V) : OnePoint V), s), fun g s ↦
      Prod.ext (congrArg OnePoint.some (smul_zero g).symm) rfl⟩
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have h1 : pullContinuousK i hi (complexBottK W) =
      pullContinuousK j hj (pullContinuousK μ hμ (complexBottK (U.prod V))) := by
    rw [← pull_linSphereHom_complexBottK φ hφ]
    refine Eq.symm (Eq.trans ?_ (pull_pull (f := μ.comp j) (hf := hμ.comp hj)
      (g := linSphereHom φ hφ) (hg := continuous_linSphereHom φ hφ) (fun s ↦ ?_) _))
    · exact pull_pull (by exact fun _ ↦ rfl) _
    · cases s with
      | infty => exact hi0.symm
      | coe u => exact (hi1 u).symm
  rw [h1, pull_sphereSumHom_complexBottK, map_mul]
  have h2 : pullContinuousK j hj (pullContinuousK (baseFst G (OnePoint V) (OnePoint U))
      continuous_baseFst (complexBottK V)) = productBundleK G (OnePoint U) (eulerElement V) :=
    (pull_pull (by exact fun _ ↦ rfl) _).trans (pull_origin_complexBottK V (OnePoint U))
  have h3 : pullContinuousK j hj (pullContinuousK (baseSnd G (OnePoint V) (OnePoint U))
      continuous_baseSnd (complexBottK U)) = complexBottK U :=
    (pull_pull (k := .id G) (hk := continuous_id) (fun _ ↦ rfl) _).trans (pullContinuousK_id _)
  rw [h2, h3]
  exact (Algebra.smul_def _ _).symm

/-! ### The decomposition of a representation at an element -/

/-- **The fixed vectors and the image of `1 - z`.** For an element `z` of the finite group `G`
the representation space `V` is the direct sum of the space of the fixed vectors of `z` and
of the image of `1 - z`. -/
theorem isCompl_ker_range (V : ComplexRep G) (z : G) :
    IsCompl (LinearMap.ker (1 - DistribSMul.toLinearMap ℂ V z))
      (LinearMap.range (1 - DistribSMul.toLinearMap ℂ V z)) := by
  set A := DistribSMul.toLinearMap ℂ V z
  have hA : ∀ v, (1 - A) v = v - z • v := fun _ ↦ rfl
  have h : Disjoint (LinearMap.ker (1 - A)) (LinearMap.range (1 - A)) := by
    refine Submodule.disjoint_def.2 ?_
    rintro _ hv ⟨w, rfl⟩
    rw [LinearMap.mem_ker, hA, sub_eq_zero] at hv
    have h1 : ∀ n : ℕ, z ^ n • w = w - n • (1 - A) w := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, one_smul, zero_smul, sub_zero]
      | succ n ih =>
        rw [pow_succ', mul_smul, ih, smul_sub, smul_comm z n, ← hv, succ_nsmul, hA]
        abel
    have h2 := h1 (Nat.card G)
    rw [pow_card_eq_one', one_smul, eq_comm, sub_eq_self, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_eq_zero] at h2
    exact h2.resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 h
  rw [add_comm, LinearMap.finrank_range_add_finrank_ker]

end Summand

/-! ### The characters of the coefficients -/

section Characters

variable {G : Type} [Group G] (V : ComplexRep G) (g : G)

/-- The space of the fixed vectors of an element `g`. -/
def fixedSpace : Submodule ℂ V := LinearMap.ker (1 - DistribSMul.toLinearMap ℂ V g)

variable {V g}

theorem mem_fixedSpace {v : V} : v ∈ fixedSpace V g ↔ g • v = v := by
  rw [fixedSpace, LinearMap.mem_ker, eq_comm (a := g • v)]
  exact sub_eq_zero

theorem smul_of_mem_fixedSpace {v : V} (hv : v ∈ fixedSpace V g) (h : Subgroup.zpowers g) :
    (h : G) • v = v := by
  have h1 : Subgroup.zpowers g ≤ MulAction.stabilizer G v :=
    Subgroup.zpowers_le.2 (mem_fixedSpace.1 hv)
  exact h1 h.2

variable (V g) in
/-- The space of the fixed vectors of `g`, as a representation of the trivial group. -/
def fixedSpaceRep : ComplexRep (Equiv.Perm Empty) :=
  letI : DistribMulAction (Equiv.Perm Empty) (fixedSpace V g) :=
    { smul := fun _ v ↦ v
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  haveI : SMulCommClass (Equiv.Perm Empty) ℂ (fixedSpace V g) := ⟨fun _ _ _ ↦ rfl⟩
  ⟨fixedSpace V g⟩

variable (V g) in
/-- The image of `1 - g`, as a representation of the cyclic group which `g` generates. -/
def movedSpaceRep : ComplexRep (Subgroup.zpowers g) :=
  let W := resRep (Subgroup.zpowers g).subtype V
  let Q : Submodule ℂ W := LinearMap.range (1 - DistribSMul.toLinearMap ℂ V g)
  have hQ : ∀ (h : Subgroup.zpowers g) (q : Q), h • q.1 ∈ Q := by
    rintro h ⟨_, v, rfl⟩
    refine ⟨h.1 • v, ?_⟩
    have h1 : h.1 * g = g * h.1 := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h.2
      rw [← hk]
      exact (Commute.refl g).zpow_left k
    change h.1 • v - g • h.1 • v = h.1 • (v - g • v)
    rw [smul_sub, smul_smul, smul_smul, h1]
  letI : DistribMulAction (Subgroup.zpowers g) Q :=
    { smul := fun h q ↦ ⟨h • q.1, hQ h q⟩
      one_smul := fun q ↦ Subtype.ext (one_smul _ q.1)
      mul_smul := fun a b q ↦ Subtype.ext (mul_smul a b q.1)
      smul_zero := fun a ↦ Subtype.ext (smul_zero a)
      smul_add := fun a q q' ↦ Subtype.ext (smul_add a q.1 q'.1) }
  haveI : SMulCommClass (Subgroup.zpowers g) ℂ Q :=
    ⟨fun a c q ↦ Subtype.ext (smul_comm a c q.1)⟩
  ⟨Q⟩

/-- The inclusion of the fixed vectors of `g`, as an isomorphism with the fixed space of the cyclic
group which `g` generates. -/
def fixedSpaceEquiv : fixedSpaceRep V g ≃ₗ[ℝ] repFixed V (Subgroup.zpowers g) where
  toFun v := ⟨(show fixedSpace V g from v).1, fun h hh ↦
    smul_of_mem_fixedSpace (show fixedSpace V g from v).2 ⟨h, hh⟩⟩
  invFun v := (⟨v.1, mem_fixedSpace.2 (v.2 g (Subgroup.mem_zpowers g))⟩ : fixedSpace V g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (V g) in
/-- The inclusion `S^{V^C} → S^V` for the cyclic group `C` which `g` generates, as a `C`-map. -/
def fixedSphereIncl : OnePoint (resRep (1 : Subgroup.zpowers g →* Equiv.Perm Empty)
    (fixedSpaceRep V g)) →[Subgroup.zpowers g]
      OnePoint (resRep (Subgroup.zpowers g).subtype V) where
  toFun z := (fixedSphereOfEquiv (G := G) fixedSpaceEquiv z).1
  map_smul' h z := by
    refine (congrArg (fun z ↦ (fixedSphereOfEquiv (G := G) fixedSpaceEquiv z).1) ?_).trans
      ((fixedSphereOfEquiv (G := G) fixedSpaceEquiv z).2 h).symm
    cases z <;> rfl

variable (V g) in
theorem continuous_fixedSphereIncl : Continuous (fixedSphereIncl V g) := by
  have h : Continuous fun z : OnePoint (fixedSpaceRep V g) ↦
      ((fixedSphereOfEquiv (G := G) (fixedSpaceEquiv (V := V) (g := g)) z).1 : OnePoint V) :=
    continuous_subtype_val.comp (fixedSphereOfEquiv (G := G) fixedSpaceEquiv).continuous
  exact h

variable [Finite G]

variable (V g) in
/-- **The restriction of the Bott class of `V` to `S^{V^C}`** is the multiple of the Bott class by
`λ₋₁` of a complement of `V^C`. -/
theorem pull_fixedSphereIncl_complexBottK :
    pullContinuousK (fixedSphereIncl V g) (continuous_fixedSphereIncl V g)
      (complexBottK (resRep (Subgroup.zpowers g).subtype V)) = eulerElement (movedSpaceRep V g) •
        complexBottK (resRep (1 : Subgroup.zpowers g →* Equiv.Perm Empty) (fixedSpaceRep V g)) := by
  let φ : ((resRep (1 : Subgroup.zpowers g →* Equiv.Perm Empty) (fixedSpaceRep V g)).prod
      (movedSpaceRep V g)) ≃ₗ[ℂ] resRep (Subgroup.zpowers g).subtype V :=
    Submodule.prodEquivOfIsCompl (fixedSpace V g) _ (isCompl_ker_range V g)
  refine pull_summand_complexBottK φ (fun h p ↦ ?_) _ _ rfl fun u ↦ ?_
  · obtain ⟨u, q⟩ := p
    have h1 := smul_of_mem_fixedSpace (show fixedSpace V g from u).2 h
    change (show fixedSpace V g from u).1 + h.1 • _ = h.1 • ((show fixedSpace V g from u).1 + _)
    rw [smul_add, h1]
    rfl
  · exact congrArg OnePoint.some (add_zero (show fixedSpace V g from u).1).symm

variable (V g) in
/-- The character of `λ₋₁` of the complement of the fixed vectors of `g` does not vanish at `g`. -/
theorem character_eulerElement_movedSpaceRep :
    repRingCharacter ℂ _ (eulerElement (movedSpaceRep V g)) ⟨g, Subgroup.mem_zpowers g⟩ ≠ 0 := by
  refine (character_eulerElement_ne_zero _ _).2 fun q hq ↦ ?_
  let q' : LinearMap.range (1 - DistribSMul.toLinearMap ℂ V g) := q
  have h1 : g • q'.1 = q'.1 := congrArg Subtype.val hq
  exact Subtype.ext (Submodule.disjoint_def.1 (isCompl_ker_range V g).disjoint q'.1
    (mem_fixedSpace.2 h1) q'.2)

/-- **The coefficient of a self-map of a representation sphere.** Let `f : S^V → S^V` be a pointed
`G`-map and `f^* b_V = r b_V` with `r ∈ R(G)`. If the fixed point set `V^C` of the cyclic group `C`
which `g` generates is not zero, then the value of the character of `r` at `g` is the degree of the
map `f^C : S^{V^C} → S^{V^C}`. -/
theorem character_selfMap_coefficient (hV : 0 < finrank ℝ (repFixed V (Subgroup.zpowers g)))
    {f : SphereSelfMap G V} {r : repRing ℂ G}
    (hr : pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
      r • complexBottK V) :
    repRingCharacter ℂ G r g = (sphereFixedDegree f (Subgroup.zpowers g) : ℂ) := by
  let H := Subgroup.zpowers g
  let E := fixedSpaceRep V g
  let U := resRep (1 : H →* Equiv.Perm Empty) E
  let W := resRep H.subtype V
  let i := fixedSphereIncl V g
  have hi : Continuous i := continuous_fixedSphereIncl V g
  let F : SphereSelfMap (Equiv.Perm Empty) E := restrictSphere _ (fixedSpaceEquiv (V := V)) f
  have hF : ∀ z, (i (F.1 z) : OnePoint V) = f.1 (i z) :=
    fixedSphereOfEquiv_restrictSphere (T := Equiv.Perm Empty) (fixedSpaceEquiv (V := V)) f
  have hE : 0 < finrank ℂ E := by
    have h : 2 * finrank ℂ E = finrank ℝ (repFixed V H) :=
      (finrank_real_of_complex E).symm.trans (fixedSpaceEquiv (V := V) (g := g)).finrank_eq
    refine Nat.pos_of_ne_zero fun h0 ↦ hV.ne ?_
    rw [← h, h0]
  have h1 := pull_selfMap_of_subsingleton E hE F
  rw [sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) fixedSpaceEquiv f] at h1
  -- the maps `F` and `f` as maps of representations of `H`
  let F' : OnePoint U →[H] OnePoint U :=
    ⟨fun z ↦ F.1 z, fun h z ↦ F.1.map_smul ((1 : H →* Equiv.Perm Empty) h) z⟩
  have hF' : Continuous F' := F.1.continuous
  let f' : OnePoint W →[H] OnePoint W := ⟨fun z ↦ f.1 z, fun h z ↦ f.1.map_smul h.1 z⟩
  have hf' : Continuous f' := f.1.continuous
  have h2 : pullContinuousK F' hF' (complexBottK U) =
      (sphereFixedDegree f H : repRing ℂ H) • complexBottK U := by
    let k : OnePoint U →ₑ[(1 : H →* Equiv.Perm Empty)] OnePoint E :=
      ⟨fun z ↦ F.1 z, fun h z ↦ F.1.map_smul ((1 : H →* Equiv.Perm Empty) h) z⟩
    have hk : Continuous k := F.1.continuous
    have h3 := congrArg (resK (resSphereHom (1 : H →* Equiv.Perm Empty) E)
      (continuous_resSphereHom (1 : H →* Equiv.Perm Empty) E)) h1
    rw [resK_smul, map_intCast, resK_complexBottK] at h3
    refine Eq.trans ?_ h3
    rw [← resK_complexBottK, pullContinuousK_resK _ _ F' hF' k hk fun _ ↦ rfl]
    exact (resK_pullContinuousK _ _ (selfMapHom F) (continuous_selfMapHom F) k hk
      (fun _ ↦ rfl) _).symm
  have h3 : pullContinuousK f' hf' (complexBottK W) =
      repRingRes ℂ H.subtype r • complexBottK W := by
    let k : OnePoint W →ₑ[H.subtype] OnePoint V := ⟨fun z ↦ f.1 z, fun h z ↦ f.1.map_smul h.1 z⟩
    have hk : Continuous k := f.1.continuous
    have h4 := congrArg (resK (resSphereHom H.subtype V) (continuous_resSphereHom H.subtype V)) hr
    rw [resK_smul, resK_complexBottK] at h4
    refine Eq.trans ?_ h4
    rw [← resK_complexBottK, pullContinuousK_resK _ _ f' hf' k hk fun _ ↦ rfl]
    exact (resK_pullContinuousK _ _ (selfMapHom f) (continuous_selfMapHom f) k hk
      (fun _ ↦ rfl) _).symm
  -- the comparison on `S^{V^H}`
  have h4 := congrArg (pullContinuousK i hi) h3
  rw [pull_smul, pull_square (f' := F') (hf' := hF') (g' := i) (hg' := hi)
    (by exact fun z ↦ (hF z).symm)] at h4
  rw [pull_fixedSphereIncl_complexBottK, pull_smul, h2, smul_smul, smul_smul] at h4
  have h5 := congrArg (fun s ↦ repRingCharacter ℂ H s ⟨g, Subgroup.mem_zpowers g⟩)
    (smul_complexBottK_injective U h4)
  simp only [map_mul, Pi.mul_apply, map_intCast, Pi.intCast_apply] at h5
  rw [repRingCharacter_repRingRes_apply, mul_comm] at h5
  exact (mul_right_cancel₀ (character_eulerElement_movedSpaceRep V g) h5).symm

end Characters

/-! ### The comparison of the two structures -/

section Comparison

variable {G : Type} [Group G] [Finite G]

/-- **The coefficient of a self-map in terms of the Burnside ring.** Let `f : S^V → S^V` be a
pointed `G`-map, where `V` has non-zero fixed vectors, and let `b ∈ A(G)` correspond to the class of
`f` under the isomorphism `A(G) ≅ ω₀ᴳ`. Then `f^* b_V = χ_G(b) b_V`, where `χ_G : A(G) → R(G)` sends
a finite `G`-set to its permutation representation. -/
theorem pull_selfMap_eq_linearization (V : ComplexRep G) (f : SphereSelfMap G V)
    (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) (b : BurnsideRing G)
    (hb : burnsideStemEquiv G b = stemClass f) :
    pullContinuousK (selfMapHom f) (continuous_selfMapHom f) (complexBottK V) =
      linearization ℂ G b • complexBottK V := by
  obtain ⟨r, hr⟩ := exists_pull_selfMap_complexBottK f
  suffices h : r = linearization ℂ G b by rw [hr, h]
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  have hV' : 0 < finrank ℝ (repFixed V (Subgroup.zpowers g)) :=
    hV.trans_le (Submodule.finrank_mono (repFixed_anti le_top))
  rw [character_linearization, ← stemDegree_burnsideStemEquiv, hb, stemDegree_stemClass hV',
    character_selfMap_coefficient hV' hr]

variable [TopologicalSpace G] [DiscreteTopology G] {C : ObjectProperty (PointedGSpace.{0} G)}
  (hC : ∀ X, C X → IsCompactT2 X) (hT : IsTransferStable C)

/-- **The two operations of the Burnside ring on equivariant K-theory agree** (T. tom Dieck,
*Transformation Groups*, IV (10.22), Exercise 6, p. 292). The element of `ω₀ᴳ` which corresponds to
`b ∈ A(G)` acts on `K̃_G^*(X)`, by the stability of the theory, as the multiplication by the element
`χ_G(b)` of `R(G)`, where `χ_G : A(G) → R(G)` sends a finite `G`-set to its permutation
representation. -/
theorem burnside_smul_stableK (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (b : BurnsideRing G)
    (x : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    letI := (stableK C hC).stemModule hT a X
    (burnsideStemEquiv G b • (show ((stableK C hC).h a).obj (.op X) from x) :
      ((stableK C hC).h a).obj (.op X)) =
        (show ((stableK C hC).h a).obj (.op X) from linearization ℂ G b • x) := by
  let _ := (stableK C hC).stemModule hT a X
  have key (V : ComplexRep G) (f : SphereSelfMap G V)
      (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G)))
      (hf : stemClass f = burnsideStemEquiv G b) :
      (burnsideStemEquiv G b • (show ((stableK C hC).h a).obj (.op X) from x) :
        ((stableK C hC).h a).obj (.op X)) =
          (show ((stableK C hC).h a).obj (.op X) from linearization ℂ G b • x) := by
    rw [← hf]
    exact stem_smul_stableK hC hT a X V (pull_selfMap_eq_linearization V f hV b hf.symm) x
  obtain ⟨M, f, -, hf, -⟩ := exists_common_stemClass (burnsideStemEquiv G b) (burnsideStemEquiv G b)
  exact key ⟨TrivialLine G × M.Space⟩ f (zero_lt_two.trans_le (two_le_finrank_line ⊤)) hf

/-- **The operation of the index of a finite `G`-set** `S` on equivariant K-theory is the
multiplication by the class of the permutation representation `ℂ[S]`. -/
theorem stemIndex_smul_stableK (a : repRing ℂ G × ℤ) (X : C.FullSubcategory) (S : Type)
    [MulAction G S] [Finite S]
    (x : reducedContinuousK ((suspension (TrivialRep G a.2.natAbs)).obj X.obj)) :
    letI := (stableK C hC).stemModule hT a X
    (stemIndex G S • (show ((stableK C hC).h a).obj (.op X) from x) :
      ((stableK C hC).h a).obj (.op X)) =
        (show ((stableK C hC).h a).obj (.op X) from
          (permutationClass ℂ S : repRing ℂ G) • x) := by
  rw [← burnsideStemEquiv_classOf, ← linearization_classOf]
  exact burnside_smul_stableK hC hT a X (BurnsideRing.classOf S) x

end Comparison

end TopComb.EquivariantStable
