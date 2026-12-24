module

public import TopComb.EquivariantHomotopy.StableStem.BurnsideIso
public import TopComb.EquivariantHomotopy.StableStemInduction.InducedSpheres
public import TopComb.EquivariantHomotopy.StableStemInduction.SmashDegree

/-!
# Multiplicative induction and the isomorphism of the Burnside ring with `ω₀ᴳ`

Let `H` be a subgroup of a finite group `G`. The multiplicative induction `ω₀ᴴ → ω₀ᴳ`, `[f] ↦ [m f]`
(`TopComb.stemMulInd`), corresponds to the multiplicative induction `A(H) → A(G)`,
`[S] ↦ [Hom_H(G, S)]`, of Burnside rings under the isomorphisms `I_H` and `I_G` (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, IV.(2.17), p. 245). Both maps are compared by means of
the degrees: for a subgroup `K` of `G` the fixed point map `(m f)^K` is the smash product of the
maps `f^{H_ω}`, where `ω` runs through the orbits of `H` on `G/K` and `H_ω` is the stabilizer of a
point of `ω`.

* `TopComb.MulIndRep.fixedEquiv`: the isomorphism `(m V)^K ≅ ⨁_ω V^{H_ω}`.
* `TopComb.sphereFixedDegree_mulIndSphereMap`, `TopComb.stemDegree_stemMulInd`:
  `d_K(m z) = ∏_ω d_{H_ω}(z)`.
* `TopComb.stemMulInd_burnsideStemEquiv`: `m(I_H(x)) = I_G(m(x))`.
* `TopComb.stemMulIndHom`: the multiplicative induction as a homomorphism of multiplicative monoids.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint MulAction TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### Fixed points of `Hom_H(G, X)` -/

/-- The orbits of `H` on the set `G/K`, that is the double cosets `H a K`. -/
abbrev CosetOrbits {G : Type*} [Group G] (H K : Subgroup G) : Type _ :=
  orbitRel.Quotient H (G ⧸ K)

/-- Each element of `G` is of the form `h b k` with `h ∈ H`, `k ∈ K` and `b` the representative of
an orbit of `H` on `G/K`. -/
theorem exists_eq_mul_out_mul {G : Type*} [Group G] (H K : Subgroup G) (a : G) :
    ∃ (ω : CosetOrbits H K) (h : H) (k : K), a = h * ω.out.out * k := by
  let ω : CosetOrbits H K := Quotient.mk _ (a : G ⧸ K)
  obtain ⟨h, hh⟩ : ∃ h : H, h • ω.out = (a : G ⧸ K) :=
    mem_orbit_iff.1 (mem_orbit_symm.1 (orbitRel_apply.1 (Quotient.mk_out _)))
  have hq : ((h * ω.out.out : G) : G ⧸ K) = (a : G ⧸ K) := by
    refine Eq.trans ?_ hh
    conv_rhs => rw [← QuotientGroup.out_eq' ω.out]
    rfl
  exact ⟨ω, h, ⟨_, QuotientGroup.eq.1 hq⟩, (mul_inv_cancel_left _ _).symm⟩

namespace Coinduced

variable {G : Type*} [Group G] {H K : Subgroup G} {X : Type*} [MulAction H X]

/-- A `K`-fixed element of `Hom_H(G, X)` is constant on the cosets `a K`. -/
theorem apply_mul_of_fixed {y : Coinduced H X} (hy : ∀ k ∈ K, k • y = y) (a : G) {k : G}
    (hk : k ∈ K) : y (a * k) = y a :=
  congrArg (fun y : Coinduced H X ↦ y a) (hy k hk)

/-- The value of a `K`-fixed element of `Hom_H(G, X)` at the representative of an orbit is fixed by
the stabilizer of the chosen point of this orbit. -/
theorem smul_apply_out {y : Coinduced H X} (hy : ∀ k ∈ K, k • y = y) (ω : CosetOrbits H K) {h : H}
    (hh : h ∈ stabilizer H ω.out) : h • y ω.out.out = y ω.out.out := by
  have hq : ((h * ω.out.out : G) : G ⧸ K) = (ω.out.out : G ⧸ K) := by
    have h' : h • ω.out = ω.out := hh
    conv_rhs at h' => rw [← QuotientGroup.out_eq' ω.out]
    conv_lhs at h' => rw [← QuotientGroup.out_eq' ω.out]
    exact h'
  rw [← y.map_mul, ← apply_mul_of_fixed hy _ (QuotientGroup.eq.1 hq), mul_inv_cancel_left]

/-- Two `K`-fixed elements of `Hom_H(G, X)` with the same values at the representatives of the
orbits of `H` on `G/K` are equal. -/
theorem ext_out {y y' : Coinduced H X} (hy : ∀ k ∈ K, k • y = y) (hy' : ∀ k ∈ K, k • y' = y')
    (h : ∀ ω : CosetOrbits H K, y ω.out.out = y' ω.out.out) : y = y' := by
  refine Coinduced.ext fun a ↦ ?_
  obtain ⟨ω, b, k, rfl⟩ := exists_eq_mul_out_mul H K a
  rw [apply_mul_of_fixed hy _ k.2, apply_mul_of_fixed hy' _ k.2, y.map_mul, y'.map_mul, h]

end Coinduced

/-! ### Fixed points of the induced representation -/

section Rep

variable {G : Type*} [Group G] [Finite G] {H : Subgroup G} (K : Subgroup G) {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction H V] [SMulCommClass H ℂ V]

/-- An element of `m V` as a function `G → S^V`. -/
def MulIndRep.toSphere (v : MulIndRep H V) : Coinduced H (OnePoint V) :=
  coindToOnePoint (MulIndRep.homeomorphCoinduced H V v)

theorem MulIndRep.toSphere_apply (v : MulIndRep H V) (a : G) :
    v.toSphere a = (v.eval a : OnePoint V) := rfl

variable {K} in
theorem MulIndRep.smul_toSphere {v : MulIndRep H V} (hv : ∀ k ∈ K, k • v = v) :
    ∀ k ∈ K, k • v.toSphere = v.toSphere := fun k hk ↦
  Coinduced.ext fun a ↦ congrArg OnePoint.some (congrArg (fun v ↦ v.eval a) (hv k hk))

variable (H V)

/-- The evaluation of the `K`-fixed vectors of `m V` at the representatives of the orbits. -/
def MulIndRep.fixedEval : repFixed (MulIndRep H V) K →ₗ[ℝ]
    ∀ ω : CosetOrbits H K, repFixed V (stabilizer H ω.out) where
  toFun v ω := ⟨v.1.eval ω.out.out, fun _ hh ↦ OnePoint.coe_injective
    (Coinduced.smul_apply_out (MulIndRep.smul_toSphere v.2) ω hh)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ V]

theorem MulIndRep.bijective_fixedEval : Function.Bijective (MulIndRep.fixedEval H K V) := by
  have := continuousConstSMul_of_complex (G := H) V
  have := FiniteDimensional.proper ℂ V
  refine ⟨fun v w h ↦ Subtype.ext (MulIndRep.ext fun a ↦ OnePoint.coe_injective ?_), fun x ↦ ?_⟩
  · refine congrArg (fun y : Coinduced H (OnePoint V) ↦ y a) (Coinduced.ext_out
      (MulIndRep.smul_toSphere v.2) (MulIndRep.smul_toSphere w.2) fun ω ↦ ?_)
    exact congrArg (fun x ↦ ((x ω).1 : OnePoint V)) h
  · obtain ⟨e, he⟩ := Coinduced.exists_homeomorph_fixedPoints H K (X := OnePoint V)
    let z (ω : CosetOrbits H K) : fixedSubMulAction (stabilizer H ω.out) (OnePoint V) :=
      ⟨((x ω).1 : OnePoint V), fun h hh ↦ congrArg OnePoint.some ((x ω).2 h hh)⟩
    have hy (ω : CosetOrbits H K) : (e.symm z).1 ω.out.out = ((x ω).1 : OnePoint V) := by
      rw [← he, e.apply_symm_apply]
    have hfix : ∀ k ∈ K, k • (e.symm z).1 = (e.symm z).1 := (e.symm z).2
    rcases exists_infty_or_exists_mulIndRep (e.symm z).1 with ⟨a, ha⟩ | ⟨v, hv⟩
    · obtain ⟨ω, b, k, rfl⟩ := exists_eq_mul_out_mul H K a
      rw [Coinduced.apply_mul_of_fixed hfix _ k.2, Coinduced.map_mul, hy] at ha
      exact absurd ha (OnePoint.coe_ne_infty _)
    · refine ⟨⟨v, fun k hk ↦ MulIndRep.ext fun a ↦ OnePoint.coe_injective ?_⟩, funext fun ω ↦
        Subtype.ext (OnePoint.coe_injective ((hv _).symm.trans (hy ω)))⟩
      exact (hv (a * k)).symm.trans ((Coinduced.apply_mul_of_fixed hfix a hk).trans (hv a))

/-- **The fixed vectors of the induced representation**: `(m V)^K ≅ ⨁_ω V^{H_ω}`, `v ↦ v(b_ω)`,
where `ω` runs through the orbits of `H` on `G/K`, `b_ω` is the representative of `ω` and `H_ω` is
the stabilizer of `b_ω K` in `H`. -/
def MulIndRep.fixedEquiv : repFixed (MulIndRep H V) K ≃ₗ[ℝ]
    ∀ ω : CosetOrbits H K, repFixed V (stabilizer H ω.out) :=
  LinearEquiv.ofBijective _ (MulIndRep.bijective_fixedEval H K V)

theorem MulIndRep.fixedEquiv_apply (v : repFixed (MulIndRep H V) K) (ω : CosetOrbits H K) :
    (MulIndRep.fixedEquiv H K V v ω).1 = v.1.eval ω.out.out := rfl

end Rep

/-! ### The degrees of `m f` -/

section Degree

variable {G : Type} [Group G] [Finite G] {H : Subgroup G} (K : Subgroup G) {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction H V]
  [SMulCommClass H ℂ V]

/-- **The degrees of `m f`** for a pointed `H`-map `f : S^V → S^V`: if `V^{H_ω} ≠ 0` for all orbits
`ω` of `H` on `G/K`, then `deg (m f)^K = ∏_ω deg f^{H_ω}`, where `H_ω` is the stabilizer in `H` of a
point of `ω`. -/
theorem sphereFixedDegree_mulIndSphereMap (f : SphereSelfMap H V)
    (hV : ∀ ω : CosetOrbits H K, 0 < finrank ℝ (repFixed V (stabilizer H ω.out))) :
    0 < finrank ℝ (repFixed (MulIndRep H V) K) ∧
      sphereFixedDegree (mulIndSphereMap f) K =
        ∏ᶠ ω : CosetOrbits H K, sphereFixedDegree f (stabilizer H ω.out) := by
  classical
  have := continuousConstSMul_of_complex (G := H) V
  let _ := Fintype.ofFinite (CosetOrbits H K)
  have : Nonempty (CosetOrbits H K) := ⟨Quotient.mk _ ((1 : G) : G ⧸ K)⟩
  let T := Equiv.Perm Empty
  choose n hn using fun ω : CosetOrbits H K ↦
    even_finrank_repFixed (E := V) (stabilizer H ω.out)
  let M (ω : CosetOrbits H K) : ComplexModule T := ⟨n ω, 1⟩
  have hM (ω) : finrank ℝ (M ω).Space = finrank ℝ (repFixed V (stabilizer H ω.out)) := by
    change finrank ℝ (Fin (n ω) → ℂ) = _
    rw [finrank_real_of_complex, finrank_fin_fun, hn, two_mul]
  let e (ω) : (M ω).Space ≃ₗ[ℝ] repFixed V (stabilizer H ω.out) :=
    LinearEquiv.ofFinrankEq _ _ (hM ω)
  let L : (∀ ω, (M ω).Space) ≃ₗ[ℝ] repFixed (MulIndRep H V) K :=
    (LinearEquiv.piCongrRight e).trans (MulIndRep.fixedEquiv H K V).symm
  have hL (u : ∀ ω, (M ω).Space) (ω : CosetOrbits H K) :
      (L u).1.eval ω.out.out = (e ω (u ω)).1 := by
    rw [← MulIndRep.fixedEquiv_apply]
    exact congrArg (fun x ↦ (x ω).1) ((MulIndRep.fixedEquiv H K V).apply_symm_apply _)
  have key (y : ∀ ω, OnePoint (M ω).Space) (y' : Coinduced H (OnePoint V))
      (hy' : ∀ k ∈ K, k • y' = y')
      (h : ∀ ω : CosetOrbits H K, y' ω.out.out = (fixedSphereOfEquiv (e ω) (y ω)).1) :
      (fixedSphereOfEquiv L (spherePiProj y)).1 = mulIndProj y' := by
    rcases exists_infty_or_exists_pi y with ⟨ω, hω⟩ | ⟨u, rfl⟩
    · rw [spherePiProj_infty ⟨ω, hω⟩, fixedSphereOfEquiv_infty]
      refine (mulIndProj_infty ⟨ω.out.out, ?_⟩).symm
      rw [h, hω, fixedSphereOfEquiv_infty]
    · rw [spherePiProj_coe, fixedSphereOfEquiv_coe]
      refine (mulIndProj_coe fun a ↦ ?_).symm
      refine congrArg (fun y : Coinduced H (OnePoint V) ↦ y a) (Coinduced.ext_out hy'
        (MulIndRep.smul_toSphere (L u).2) fun ω ↦ ?_)
      rw [h, fixedSphereOfEquiv_coe, MulIndRep.toSphere_apply, hL]
  have hmap : restrictSphere T L (mulIndSphereMap f) =
      spherePiMap fun ω ↦ restrictSphere T (e ω) f := by
    refine spherePi_ext fun y ↦ (fixedSphereOfEquiv L).injective (Subtype.ext ?_)
    obtain ⟨E, hE⟩ := Coinduced.exists_homeomorph_fixedPoints H K (X := OnePoint V)
    let z (ω : CosetOrbits H K) : fixedSubMulAction (stabilizer H ω.out) (OnePoint V) :=
      ⟨(fixedSphereOfEquiv (e ω) (y ω)).1, fun h hh ↦
        (fixedSphereOfEquiv (e ω) (y ω)).2 ⟨h, hh⟩⟩
    have hz (ω : CosetOrbits H K) :
        (E.symm z).1 ω.out.out = (fixedSphereOfEquiv (e ω) (y ω)).1 := by
      rw [← hE, E.apply_symm_apply]
    have hfix : ∀ k ∈ K, k • (E.symm z).1 = (E.symm z).1 := (E.symm z).2
    rw [fixedSphereOfEquiv_restrictSphere, key y _ hfix hz, mulIndSphereMap_proj, spherePiMap_proj]
    refine (key _ _ (fun k hk ↦ Coinduced.ext fun a ↦ ?_) fun ω ↦ ?_).symm
    · exact congrArg f.1 (Coinduced.apply_mul_of_fixed hfix a hk)
    · rw [fixedSphereOfEquiv_restrictSphere, SmashInduced.post_apply, hz]
  have htriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [DistribMulAction T E] [SMulCommClass T ℝ E] :
      finrank ℝ (repFixed E (⊤ : Subgroup T)) = finrank ℝ E := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (Submodule.eq_top_iff'.2 fun v g _ ↦ ?_))
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_smul _ v
  obtain ⟨h1, h2⟩ := sphereFixedDegree_spherePiMap (fun ω ↦ restrictSphere T (e ω) f)
    (H := ⊤) fun ω ↦ by
      rw [htriv, hM]
      exact hV ω
  refine ⟨by rwa [htriv, L.finrank_eq] at h1, ?_⟩
  rw [← sphereFixedDegree_restrictSphere (T := T) L, hmap, h2, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun ω _ ↦ sphereFixedDegree_restrictSphere (T := T) (e ω) f

/-- The degrees of the element of `ω₀ᴳ` represented by `m f`. -/
theorem stemDegree_stemClass_mulIndSphereMap (f : SphereSelfMap H V)
    (hV : ∀ ω : CosetOrbits H K, 0 < finrank ℝ (repFixed V (stabilizer H ω.out))) :
    stemDegree K (stemClass (mulIndSphereMap f)) =
      ∏ᶠ ω : CosetOrbits H K, stemDegree (stabilizer H ω.out) (stemClass f) := by
  obtain ⟨h1, h2⟩ := sphereFixedDegree_mulIndSphereMap K f hV
  rw [stemDegree_stemClass h1, h2]
  exact finprod_congr fun ω ↦ (stemDegree_stemClass (hV ω) f).symm

variable (H)

/-- **The degrees of the multiplicative induction** `m : ω₀ᴴ → ω₀ᴳ`:
`d_K(m z) = ∏_ω d_{H_ω}(z)`, the product over the orbits `ω` of `H` on `G/K`, with the stabilizer
`H_ω` in `H` of a point of `ω`. -/
theorem stemDegree_stemMulInd (z : StableStem H) :
    stemDegree K (stemMulInd H z) =
      ∏ᶠ ω : CosetOrbits H K, stemDegree (stabilizer H ω.out) z := by
  obtain ⟨M, f, -, hf, -⟩ := exists_common_stemClass z z
  have hpos (ω : CosetOrbits H K) :
      0 < finrank ℝ (repFixed (TrivialLine H × M.Space) (stabilizer H ω.out)) :=
    zero_lt_two.trans_le (two_le_finrank_line (V := M.Space) _)
  rw [← hf, stemMulInd_stemClass]
  exact (stemDegree_stemClass_mulIndSphereMap K f hpos)

/-! ### The comparison with the Burnside ring -/

/-- **The isomorphisms `I_G` and the multiplicative induction** (T. tom Dieck, *Transformation
Groups*, IV.(2.17)): `m(I_H(x)) = I_G(m(x))` for `x ∈ A(H)`. -/
theorem stemMulInd_burnsideStemEquiv (x : BurnsideRing H) :
    stemMulInd H (burnsideStemEquiv H x) = burnsideStemEquiv G (BurnsideRing.mulInd H x) :=
  stableStem_ext fun K ↦ by
    let _ := Fintype.ofFinite (orbitRel.Quotient H (G ⧸ K))
    rw [stemDegree_stemMulInd, stemDegree_burnsideStemEquiv, BurnsideRing.mark_mulInd,
      BurnsideRing.mulIndMark, finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun ω _ ↦ stemDegree_burnsideStemEquiv _ x

/-- `m(I(S)) = I(Hom_H(G, S))` for a finite `H`-set `S`. -/
theorem stemMulInd_stemIndex (S : Type) [MulAction H S] [Finite S] :
    stemMulInd H (stemIndex H S) = stemIndex G (MulInd H S) := by
  rw [← burnsideStemEquiv_classOf, stemMulInd_burnsideStemEquiv, BurnsideRing.mulInd_classOf,
    burnsideStemEquiv_classOf]

/-- **The multiplicative induction** `ω₀ᴴ → ω₀ᴳ` preserves products and the unit. -/
def stemMulIndHom : StableStem H →* StableStem G where
  toFun := stemMulInd H
  map_one' := by
    rw [← map_one (burnsideStemEquiv H), stemMulInd_burnsideStemEquiv, BurnsideRing.mulInd_one,
      map_one]
  map_mul' z w := by
    obtain ⟨x, rfl⟩ := (burnsideStemEquiv H).surjective z
    obtain ⟨y, rfl⟩ := (burnsideStemEquiv H).surjective w
    rw [← map_mul, stemMulInd_burnsideStemEquiv, BurnsideRing.mulInd_mul, map_mul,
      stemMulInd_burnsideStemEquiv, stemMulInd_burnsideStemEquiv]

theorem stemMulIndHom_apply (z : StableStem H) : stemMulIndHom H z = stemMulInd H z := rfl

end Degree

end TopComb
