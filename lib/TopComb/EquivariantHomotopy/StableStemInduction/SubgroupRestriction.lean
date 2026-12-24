module

public import TopComb.EquivariantHomotopy.StableStemInduction.StemInduction

/-!
# Restriction of stable self-maps of `S⁰` to a subgroup

Let `H` be a subgroup of a finite group `G`. A pointed `G`-map `S^V → S^V` is a pointed `H`-map, and
this gives a homomorphism of rings `ω₀ᴳ → ω₀ᴴ`. It corresponds to the restriction `A(G) → A(H)` of
Burnside rings (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(2.12), p. 244, for the
inclusion of a subgroup).

* `TopComb.stemRes H : ω₀ᴳ →+* ω₀ᴴ`: the restriction, and `TopComb.stemRes_stemClass`.
* `TopComb.stemDegree_stemRes`: `d_K(res z) = d_K(z)` for `K ≤ H`.
* `TopComb.stemRes_stemIndex`: the restriction of `I(S)` is the index of the `H`-set `S`.
* `TopComb.stemRes_burnsideStemEquiv`: `res I_G = I_H res`.
* `TopComb.stemInduction_stemRes`: `ẽ(res z) = I(G/H) z`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] (H : Subgroup G)

/-- The restriction `ω₀ᴳ → ω₀ᴴ` as a homomorphism of groups. -/
def stemResAddHom : StableStem G →+ StableStem H :=
  (subgroupStemEquiv H).symm.toAddMonoidHom.comp (StableClasses.resHom H)

/-- The restriction sends the class of a pointed `G`-map `f : S^V → S^V` to the class of `f` as an
`H`-map. -/
theorem stemResAddHom_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (f : SphereSelfMap G V) : stemResAddHom H (stemClass f) = stemClass (f.res H) := by
  change (subgroupStemEquiv H).symm (StableClasses.res H (stemClass f)) = _
  rw [AddEquiv.symm_apply_eq, subgroupStemEquiv_stemClass]
  refine (StableClasses.res_stableClass H _).trans (congrArg stableClass ?_)
  exact congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun _ _ ↦ rfl)

/-- The degrees of the restriction of a pointed `G`-map `f : S^V → S^V` to a subgroup `H` are the
degrees of `f` at the subgroups of `H`. -/
theorem sphereFixedDegree_res {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V]
    (f : SphereSelfMap G V) (K : Subgroup H) :
    sphereFixedDegree (f.res H) K = sphereFixedDegree f (K.map H.subtype) := by
  have h1 : repFixed V K = repFixed V (K.map H.subtype) := by
    refine Submodule.ext fun v ↦ ⟨?_, fun h k hk ↦ h k ⟨k, hk, rfl⟩⟩
    rintro h _ ⟨k, hk, rfl⟩
    exact h k hk
  have h2 : (MulAction.fixedPoints K (OnePoint V) : Set (OnePoint V)) =
      MulAction.fixedPoints (K.map H.subtype) (OnePoint V) := by
    refine Set.ext fun x ↦ ⟨?_, fun h k ↦ h ⟨k.1, k.1, k.2, rfl⟩⟩
    rintro h ⟨_, k, hk, rfl⟩
    exact h ⟨k, hk⟩
  rw [sphereFixedDegree, sphereFixedDegree, h1]
  exact selfMapDegree_eq_of_semiconj (Homeomorph.setCongr h2) fun _ ↦ rfl

variable [Finite G]

/-- The degree of the restriction of `z` at a subgroup `K` of `H` is the degree of `z` at `K`. -/
theorem stemDegree_stemResAddHom (K : Subgroup H) (z : StableStem G) :
    stemDegree K (stemResAddHom H z) = stemDegree (K.map H.subtype) z := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass z z
  have h : repFixed (TrivialLine G × M.Space) (K.map H.subtype) ≤
      repFixed (TrivialLine G × M.Space) K := fun v hv k hk ↦ hv k ⟨k, hk, rfl⟩
  rw [stemResAddHom_stemClass, stemDegree_stemClass_line, stemDegree_stemClass
    ((zero_lt_two.trans_le (two_le_finrank_line (V := M.Space) _)).trans_le
      (Submodule.finrank_mono h)), sphereFixedDegree_res]

/-- **The restriction** `ω₀ᴳ → ω₀ᴴ` to a subgroup `H` of a finite group `G`, a homomorphism of
rings: a pointed `G`-map `S^V → S^V` is considered as an `H`-map. -/
def stemRes : StableStem G →+* StableStem H :=
  { stemResAddHom H with
    map_one' := stableStem_ext fun K ↦ by
      refine (stemDegree_stemResAddHom H K 1).trans ?_
      rw [map_one, map_one]
    map_mul' := fun z w ↦ stableStem_ext fun K ↦ by
      refine (stemDegree_stemResAddHom H K (z * w)).trans ?_
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (stemDegree_stemResAddHom H K z).symm
        (stemDegree_stemResAddHom H K w).symm }

/-- The restriction of the class of a pointed `G`-map is the class of the same map, considered as a
pointed `H`-map. -/
theorem stemRes_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (f : SphereSelfMap G V) : stemRes H (stemClass f) = stemClass (f.res H) :=
  stemResAddHom_stemClass H f

/-- **The degrees of a restriction**: `d_K(res z) = d_K(z)` for the subgroups `K` of `H`. -/
theorem stemDegree_stemRes (K : Subgroup H) (z : StableStem G) :
    stemDegree K (stemRes H z) = stemDegree (K.map H.subtype) z :=
  stemDegree_stemResAddHom H K z

/-- The restriction of the index `I(S)` of a finite `G`-set `S` is the index of `S` as an
`H`-set. -/
theorem stemRes_stemIndex (S : Type) [MulAction G S] [Finite S] :
    stemRes H (stemIndex G S) = stemIndex H S := by
  refine stableStem_ext fun K ↦ ?_
  rw [stemDegree_stemRes, stemDegree_stemIndex, stemDegree_stemIndex]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun s ↦
    ⟨fun h k hk ↦ h k ⟨k, hk, rfl⟩, ?_⟩))
  rintro h _ ⟨k, hk, rfl⟩
  exact h k hk

/-- **The isomorphisms `I_G` and the restriction** (T. tom Dieck, *Transformation Groups*, p. 244,
with IV.(2.12) for the inclusion of `H`): `res(I_G(x)) = I_H(res(x))`. -/
theorem stemRes_burnsideStemEquiv (x : BurnsideRing G) :
    stemRes H (burnsideStemEquiv G x) = burnsideStemEquiv H (BurnsideRing.res H.subtype x) :=
  stableStem_ext fun K ↦ by
    rw [stemDegree_stemRes, stemDegree_burnsideStemEquiv, stemDegree_burnsideStemEquiv,
      BurnsideRing.mark_res]

/-- The extension of a restriction: `ẽ(res z) = I(G/H) z`. -/
theorem stemInduction_stemRes [TopologicalSpace G] [DiscreteTopology G] (z : StableStem G) :
    stemInduction H (stemRes H z) = stemIndex G (G ⧸ H) * z :=
  stemInduction_symm_res H z

end TopComb
