module

public import TopComb.KTheory.DiscBundle
public import TopComb.KTheory.Contractible
public import TopComb.KTheory.ComplexProjectiveGeometry

@[expose] public section

/-!
# The cell decomposition of `ℂP^{k+1}` in K-theory, and `y^{k+1} = 0` in `K(ℂPᵏ)`

`ℂP^{k+1}` is the union of the closed cap `{|z_{k+1}|² ≥ 1/2}`, a closed `2(k+1)`-cell, and the
closed tube `{|z_{k+1}|² ≤ 1/2}`, which is the disc bundle `D(H)` of the tautological line bundle
`H` over the hyperplane `ℂPᵏ`; the two meet in the sphere bundle `S(H)`
(`TopComb.KTheory.cpTubeHomeomorph`). Excision for this closed cover and the homeomorphism of the
tube with `D(H)` give an isomorphism `K(ℂP^{k+1}, cap) ≅ K(D(H), S(H))` (Atiyah, *K-Theory*,
§2.4 and §2.7; Hatcher, *Vector Bundles and K-Theory*, §2.2). It is compatible with the module
structures: the action of `a ∈ K(ℂP^{k+1})` on `K(ℂP^{k+1}, cap)` becomes the action of the
restriction of `a` to the hyperplane `ℂPᵏ` on `K(D(H), S(H))`, through the bundle projection
`D(H) → ℂPᵏ`. Since the cap is contractible,
`K(ℂP^{k+1}, cap) → K(ℂP^{k+1})` is injective and `K(ℂP^{k+1}) ≅ ℤ ⊕ K(D(H), S(H))`.

The tautological bundle of `ℂP^{k+1}` restricts to the tautological bundle of the hyperplane and is
trivial on the cap. Hence `y = [H] − 1` is the image of a relative class on `(ℂP^{k+1}, cap)`, and
`y^{k+2} = y^{k+1} · y` is the image of `y^{k+1}` times that relative class, which the excision
isomorphism sends to `y^{k+1} = 0` (in `K(ℂPᵏ)`, by induction) times a class on `(D(H), S(H))`.
This proves `y^{k+1} = 0` in `K(ℂPᵏ)` for every `k` without the Thom isomorphism.

* `TopComb.KTheory.KRel.pull_smul`: pullback of relative classes is semilinear for the module
  structures;
* `TopComb.KTheory.KRel.pull_bijective_of_comp_eq_id`: pullback along a homeomorphism of pairs is
  bijective;
* `TopComb.KTheory.cpTubeIncl k`: the embedding `D(H) → ℂP^{k+1}` of the tube, which sends the
  zero section to the hyperplane (`cpTubeIncl_comp_zeroSection`);
* `TopComb.KTheory.cpExcision k`: the isomorphism `K(ℂP^{k+1}, cap) ≃+ K(D(H), S(H))`, with
  `cpExcision_smul` (module structures), `toK_cpExcision` and `toKZero_cpExcision`;
* `TopComb.KTheory.cpRelToK k`: the map `K(D(H), S(H)) ≅ K(ℂP^{k+1}, cap) → K(ℂP^{k+1})`,
  injective because the cap is contractible (`cpRelToK_injective`), semilinear
  (`cpRelToK_smul`), and equal on the hyperplane to the map to the zero section
  (`pull_cpHyperplane_cpRelToK`);
* `TopComb.KTheory.cpCellSplit k`: `K(ℂP^{k+1}) ≃+ ℤ × K(D(H), S(H))`, with inverse
  `(n, z) ↦ n + cpRelToK z` and first component the rank (`cpCellSplit_fst`);
* `TopComb.KTheory.cpY k`: `y = [H] − 1 ∈ K(ℂPᵏ)`;
* `TopComb.KTheory.pull_cpHyperplane_cpLine`, `pull_cpHyperplane_cpY`: `H` and `y` on `ℂP^{k+1}`
  restrict to `H` and `y` on the hyperplane;
* `TopComb.KTheory.pull_incl_cpCap_cpY`: `y` vanishes on the cap, and
  `TopComb.KTheory.exists_toK_eq_cpY`: it is the image of a relative class on `(ℂP^{k+1}, cap)`;
* `TopComb.KTheory.cpY_pow_eq_zero`: `y^{k+1} = 0` in `K(ℂPᵏ)`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set WithLp TauCeti.ComplexProjectiveSpace

/-! ### Pullback of relative classes -/

namespace KRel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

theorem pull_toK_smul_cls {k : ℕ} (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) (R : Proj X k)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (L : Triple X A ι κ) :
    pull f hf (R.toK • L.cls) = TopComb.KTheory.pull f R.toK • pull f hf L.cls := by
  rw [toK_smul_cls, pull_cls, pull_cls, TopComb.KTheory.pull_toK, toK_smul_cls]
  rfl

/-- Pullback of relative classes along a map of pairs `f` is semilinear over `pull f`. -/
theorem pull_smul (f : C(Y, X)) (hf : ∀ y ∈ B, f y ∈ A) (a : K X) (x : KRel X A) :
    pull f hf (a • x) = TopComb.KTheory.pull f a • pull f hf x := by
  have key : ∀ {k : ℕ} (R : Proj X k) (y : KRel X A),
      pull f hf (R.toK • y) = TopComb.KTheory.pull f R.toK • pull f hf y := by
    intro k R y
    induction y using KRel.ind with
    | h n m L => exact pull_toK_smul_cls f hf R L
    | hsub y z hy hz => rw [smul_sub, map_sub, map_sub, hy, hz, smul_sub]
  let F : K X →+ KRel Y B := (pull f hf).comp ((smulAddHom (K X) (KRel X A)).flip x)
  let G : K X →+ KRel Y B := ((smulAddHom (K Y) (KRel Y B)).flip (pull f hf x)).comp
    (TopComb.KTheory.pull f).toAddMonoidHom
  have : F = G := K.addMonoidHom_ext fun R => key R x
  exact DFunLike.congr_fun this a

theorem pull_congr {f g : C(Y, X)} (h : f = g) (hf : ∀ y ∈ B, f y ∈ A) :
    pull f hf = pull g (h ▸ hf) := by
  subst h
  rfl

theorem pull_comp_pull_eq_id {f : C(Y, X)} {g : C(X, Y)} (hf : ∀ y ∈ B, f y ∈ A)
    (hg : ∀ x ∈ A, g x ∈ B) (hfg : f.comp g = ContinuousMap.id X) :
    (pull g hg).comp (pull f hf) = AddMonoidHom.id (KRel X A) := by
  rw [← pull_comp, pull_congr hfg]
  exact pull_id

/-- Pullback along a homeomorphism of pairs is bijective. -/
theorem pull_bijective_of_comp_eq_id {f : C(Y, X)} {g : C(X, Y)} (hf : ∀ y ∈ B, f y ∈ A)
    (hg : ∀ x ∈ A, g x ∈ B) (hfg : f.comp g = ContinuousMap.id X)
    (hgf : g.comp f = ContinuousMap.id Y) : Function.Bijective (pull f hf) := by
  refine ⟨fun x x' h => ?_, fun z => ⟨pull g hg z, ?_⟩⟩
  · have e := congrArg (pull g hg) h
    rwa [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      pull_comp_pull_eq_id hf hg hfg] at e
  · rw [← AddMonoidHom.comp_apply, pull_comp_pull_eq_id hg hf hgf]
    rfl

end KRel

/-! ### Excision for the cap and the tube -/

section Excision

variable (k : ℕ)

/-- The homeomorphism `D(H) ≃ₜ tube`, as a continuous map. -/
def cpTubeMapC : C((cpLine k).discBundle, cpTube k) :=
  ⟨cpTubeHomeomorph k, (cpTubeHomeomorph k).continuous⟩

/-- The inverse homeomorphism `tube ≃ₜ D(H)`, as a continuous map. -/
def cpTubeMapCInv : C(cpTube k, (cpLine k).discBundle) :=
  ⟨(cpTubeHomeomorph k).symm, (cpTubeHomeomorph k).symm.continuous⟩

/-- The embedding `D(H) → ℂP^{k+1}` of the tube around the hyperplane. -/
def cpTubeIncl : C((cpLine k).discBundle, TauCeti.ComplexProjectiveSpace (k + 1)) :=
  (KRel.incl (cpTube k)).comp (cpTubeMapC k)

theorem cpTubeIncl_apply (p : (cpLine k).discBundle) :
    cpTubeIncl k p = (cpTubeHomeomorph k p : TauCeti.ComplexProjectiveSpace (k + 1)) := rfl

/-- The sphere bundle `S(H)` goes into the cap. -/
theorem cpTubeIncl_mem_cpCap : ∀ p ∈ (cpLine k).discRel, cpTubeIncl k p ∈ cpCap k :=
  fun p hp => (cpTubeHomeomorph_mem_cpCap_iff k p).2 hp

/-- The zero section goes to the hyperplane. -/
theorem cpTubeIncl_comp_zeroSection :
    (cpTubeIncl k).comp (cpLine k).zeroSection = cpHyperplane k :=
  ContinuousMap.ext fun x => cpTubeHomeomorph_zeroSection k x

theorem cpTube_union_cpCap : cpTube k ∪ cpCap k = univ := by
  rw [union_comm]
  exact cpCap_union_cpTube k

/-- `D(H) ≃ₜ tube` is a map of pairs `(D(H), S(H)) → (tube, tube ∩ cap)`. -/
theorem cpTubeMapC_mem_preimage_cpCap :
    ∀ p ∈ (cpLine k).discRel, cpTubeMapC k p ∈ (Subtype.val ⁻¹' cpCap k : Set (cpTube k)) :=
  fun p hp => (cpTubeHomeomorph_mem_cpCap_iff k p).2 hp

theorem cpTubeMapCInv_mem_discRel :
    ∀ q ∈ (Subtype.val ⁻¹' cpCap k : Set (cpTube k)), cpTubeMapCInv k q ∈ (cpLine k).discRel :=
  fun q hq => by
    have : ((cpTubeHomeomorph k ((cpTubeHomeomorph k).symm q) : cpTube k) :
        TauCeti.ComplexProjectiveSpace (k + 1)) ∈ cpCap k := by
      rw [Homeomorph.apply_symm_apply]
      exact hq
    exact (cpTubeHomeomorph_mem_cpCap_iff k _).1 this

theorem bijective_pull_cpTubeIncl :
    Function.Bijective (KRel.pull (cpTubeIncl k) (cpTubeIncl_mem_cpCap k)) := by
  have h1 := (KRel.excision (isClosed_cpTube k) (isClosed_cpCap k) (cpTube_union_cpCap k)).bijective
  have h2 := KRel.pull_bijective_of_comp_eq_id (cpTubeMapC_mem_preimage_cpCap k)
    (cpTubeMapCInv_mem_discRel k)
    (ContinuousMap.ext fun q => (cpTubeHomeomorph k).apply_symm_apply q)
    (ContinuousMap.ext fun p => (cpTubeHomeomorph k).symm_apply_apply p)
  have e : KRel.pull (cpTubeIncl k) (cpTubeIncl_mem_cpCap k) =
      (KRel.pull (cpTubeMapC k) (cpTubeMapC_mem_preimage_cpCap k)).comp
        (KRel.restr (cpTube k) (cpCap k)) :=
    KRel.pull_comp (KRel.incl (cpTube k)) (fun _ h => h) (cpTubeMapC k)
      (cpTubeMapC_mem_preimage_cpCap k)
  rw [e, AddMonoidHom.coe_comp]
  exact h2.comp h1

/-- **Excision for the cell decomposition of `ℂP^{k+1}`.** Restriction to the tube, read on the
disc bundle `D(H)` over `ℂPᵏ`, is an isomorphism `K(ℂP^{k+1}, cap) ≅ K(D(H), S(H))`. -/
def cpExcision :
    KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k) ≃+
      KRel (cpLine k).discBundle (cpLine k).discRel :=
  AddEquiv.ofBijective (KRel.pull (cpTubeIncl k) (cpTubeIncl_mem_cpCap k))
    (bijective_pull_cpTubeIncl k)

theorem cpExcision_apply (x : KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k)) :
    cpExcision k x = KRel.pull (cpTubeIncl k) (cpTubeIncl_mem_cpCap k) x := rfl

/-- On the tube, a class on `ℂP^{k+1}` is the pullback of its restriction to the hyperplane. -/
theorem pull_cpTubeIncl (a : K (TauCeti.ComplexProjectiveSpace (k + 1))) :
    pull (cpTubeIncl k) a = pull (cpLine k).discProj (pull (cpHyperplane k) a) := by
  conv_lhs => rw [← (cpLine k).pull_discProj_pull_zeroSection (pull (cpTubeIncl k) a)]
  rw [← RingHom.comp_apply (pull (cpLine k).zeroSection), ← pull_comp,
    cpTubeIncl_comp_zeroSection]

/-- The excision isomorphism is compatible with the module structures: `K(ℂP^{k+1})` acts on
`K(D(H), S(H))` through the restriction to the hyperplane `ℂPᵏ` and the bundle projection. -/
theorem cpExcision_smul (a : K (TauCeti.ComplexProjectiveSpace (k + 1)))
    (x : KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k)) :
    cpExcision k (a • x) = pull (cpLine k).discProj (pull (cpHyperplane k) a) • cpExcision k x := by
  rw [cpExcision_apply, KRel.pull_smul, pull_cpTubeIncl]
  rfl

theorem toK_cpExcision (x : KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k)) :
    KRel.toK (cpExcision k x) = pull (cpTubeIncl k) (KRel.toK x) :=
  KRel.toK_pull _ _ x

/-- The image of a class of `K(D(H), S(H))` in `K(ℂPᵏ)` is the restriction to the hyperplane of
the image in `K(ℂP^{k+1})` of the corresponding class of `K(ℂP^{k+1}, cap)`. -/
theorem toKZero_cpExcision (x : KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k)) :
    (cpLine k).toKZero (cpExcision k x) = pull (cpHyperplane k) (KRel.toK x) := by
  rw [Proj.toKZero_apply, toK_cpExcision, ← RingHom.comp_apply, ← pull_comp,
    cpTubeIncl_comp_zeroSection]

end Excision

/-! ### The splitting `K(ℂP^{k+1}) ≅ ℤ ⊕ K(D(H), S(H))` -/

section Split

variable (k : ℕ)

instance compactSpace_cpCap : CompactSpace (cpCap k) :=
  isCompact_iff_compactSpace.1 (isClosed_cpCap k).isCompact

/-- The image of `K(ℂP^{k+1}, cap)` in `K(ℂP^{k+1})`, read on `K(D(H), S(H))`:
`z ↦ [e⁻¹ z]` for the excision isomorphism `e`. It is injective, since the cap is contractible. -/
def cpRelToK : KRel (cpLine k).discBundle (cpLine k).discRel →+
    K (TauCeti.ComplexProjectiveSpace (k + 1)) :=
  KRel.toK.comp (cpExcision k).symm.toAddMonoidHom

theorem cpRelToK_apply (z : KRel (cpLine k).discBundle (cpLine k).discRel) :
    cpRelToK k z = KRel.toK ((cpExcision k).symm z) := rfl

theorem cpRelToK_injective : Function.Injective (cpRelToK k) :=
  (KRel.toK_injective_of_contractible (isClosed_cpCap k)
    (A := cpCap k)).comp (cpExcision k).symm.injective

/-- `cpRelToK` is semilinear: `K(ℂP^{k+1})` acts on `K(D(H), S(H))` through the restriction to the
hyperplane and the bundle projection. -/
theorem cpRelToK_smul (a : K (TauCeti.ComplexProjectiveSpace (k + 1)))
    (z : KRel (cpLine k).discBundle (cpLine k).discRel) :
    cpRelToK k (pull (cpLine k).discProj (pull (cpHyperplane k) a) • z) = a * cpRelToK k z := by
  have : (cpExcision k).symm (pull (cpLine k).discProj (pull (cpHyperplane k) a) • z) =
      a • (cpExcision k).symm z := by
    apply (cpExcision k).injective
    rw [AddEquiv.apply_symm_apply, cpExcision_smul, AddEquiv.apply_symm_apply]
  rw [cpRelToK_apply, cpRelToK_apply, this, KRel.toK_smul]

/-- Restricted to the hyperplane, `cpRelToK` is the map `K(D(H), S(H)) → K(ℂPᵏ)` to the zero
section. -/
theorem pull_cpHyperplane_cpRelToK (z : KRel (cpLine k).discBundle (cpLine k).discRel) :
    pull (cpHyperplane k) (cpRelToK k z) = (cpLine k).toKZero z := by
  rw [cpRelToK_apply, ← toKZero_cpExcision, AddEquiv.apply_symm_apply]

/-- **The cell splitting of `K(ℂP^{k+1})`**: `K(ℂP^{k+1}) ≃+ ℤ × K(D(H), S(H))`, with inverse
`(n, z) ↦ n + cpRelToK z` (the cap is a contractible closed cell, and excision identifies
`K(ℂP^{k+1}, cap)` with `K(D(H), S(H))`). -/
def cpCellSplit :
    K (TauCeti.ComplexProjectiveSpace (k + 1)) ≃+
      ℤ × KRel (cpLine k).discBundle (cpLine k).discRel :=
  (KRel.contractibleSplit (isClosed_cpCap k)).trans
    (AddEquiv.prodCongr (AddEquiv.refl ℤ) (cpExcision k))

theorem cpCellSplit_symm_apply (n : ℤ) (z : KRel (cpLine k).discBundle (cpLine k).discRel) :
    (cpCellSplit k).symm (n, z) = n + cpRelToK k z := rfl

/-- The first component of the cell splitting is the rank. -/
theorem cpCellSplit_fst (x : TauCeti.ComplexProjectiveSpace (k + 1))
    (a : K (TauCeti.ComplexProjectiveSpace (k + 1))) : (cpCellSplit k a).1 = K.rankAt x a := by
  obtain ⟨c, hc⟩ : (cpCap k).Nonempty := by
    obtain ⟨c⟩ := (inferInstance : Nonempty (cpCap k))
    exact ⟨c, c.2⟩
  rw [K.rankAt_eq_rankAt x c]
  exact KRel.contractibleSplit_fst (isClosed_cpCap k) ⟨c, hc⟩ a

/-- Every class on `ℂP^{k+1}` is its rank plus the image of a class of `K(D(H), S(H))`. -/
theorem eq_rankAt_add_cpRelToK (x : TauCeti.ComplexProjectiveSpace (k + 1))
    (a : K (TauCeti.ComplexProjectiveSpace (k + 1))) :
    a = K.rankAt x a + cpRelToK k (cpCellSplit k a).2 := by
  rw [← cpCellSplit_fst k x, ← cpCellSplit_symm_apply]
  simp

end Split

/-! ### The tautological bundle on the hyperplane and on the cap -/

section Line

variable (k : ℕ)

/-- The class `y = [H] − 1` in `K(ℂPᵏ)`. -/
def cpY : K (TauCeti.ComplexProjectiveSpace k) := (cpLine k).toK - 1

theorem mvnEquiv_cpLine_comp_cpHyperplane :
    MvNEquiv (cpLine k) ((cpLine (k + 1)).comp (cpHyperplane k)) :=
  ⟨(cpLine k).mul_self, fun _ => (cpLine (k + 1)).mul_self _, cpHyperplanePartialIsometry k,
    (cpHyperplanePartialIsometry k).continuous, conjTranspose_mul_cpHyperplanePartialIsometry k,
    cpHyperplanePartialIsometry_mul_conjTranspose k⟩

/-- `H` on `ℂP^{k+1}` restricts to `H` on the hyperplane `ℂPᵏ`. -/
theorem pull_cpHyperplane_cpLine :
    pull (cpHyperplane k) (cpLine (k + 1)).toK = (cpLine k).toK := by
  rw [pull_toK]
  exact Proj.toK_eq_of_mvnEquiv (mvnEquiv_cpLine_comp_cpHyperplane k).symm

/-- `y` on `ℂP^{k+1}` restricts to `y` on the hyperplane `ℂPᵏ`. -/
theorem pull_cpHyperplane_cpY : pull (cpHyperplane k) (cpY (k + 1)) = cpY k := by
  rw [cpY, cpY, map_sub, map_one, pull_cpHyperplane_cpLine]

/-- The cap lies in the affine chart `z_{k+1} ≠ 0`. -/
theorem cpCap_subset_affineOpen : cpCap k ⊆ affineOpen (Fin.last (k + 1)) := by
  intro x hx
  obtain ⟨z, rfl⟩ := mk_surjective (k + 1) x
  rw [mk_mem_affineOpen_iff]
  intro h0
  have hx' : (1 / 2 : ℝ) ≤ cpCoordNorm (k + 1) (Fin.last (k + 1)) (mk (k + 1) z) ^ 2 := hx
  rw [cpCoordNorm_mk, h0, norm_zero] at hx'
  norm_num at hx'

/-- The unit section of `H` over the cap, as a row matrix. -/
def cpCapRow : C(cpCap k, Matrix (Fin 1) (Fin (k + 1 + 1)) ℂ) :=
  ⟨fun a => (unitCol (cpChartSection (k + 1) (Fin.last (k + 1)) a))ᴴ,
    (continuous_unitCol.comp
      ((continuousOn_cpChartSection (k + 1) (Fin.last (k + 1))).comp_continuous
        continuous_subtype_val fun a => cpCap_subset_affineOpen k a.2)).matrix_conjTranspose⟩

/-- `H` is trivial on the cap. -/
theorem mvnEquiv_cpLine_comp_incl_cpCap :
    MvNEquiv ((cpLine (k + 1)).comp (KRel.incl (cpCap k))) (Proj.one (cpCap k) 1) := by
  refine ⟨fun x => (cpLine (k + 1)).mul_self _, fun x => (Proj.one (cpCap k) 1).mul_self x,
    cpCapRow k, (cpCapRow k).continuous, fun a => ?_, fun a => ?_⟩
  · change (unitCol _)ᴴᴴ * (unitCol _)ᴴ = cpLine (k + 1) a
    rw [conjTranspose_conjTranspose, unitCol_mul_conjTranspose,
      rankOne_cpChartSection _ _ (cpCap_subset_affineOpen k a.2)]
  · change (unitCol _)ᴴ * (unitCol _)ᴴᴴ = 1
    rw [conjTranspose_conjTranspose, conjTranspose_unitCol_mul
      (cpChartSection_dotProduct _ _ (cpCap_subset_affineOpen k a.2))]

theorem pull_incl_cpCap_cpLine :
    pull (KRel.incl (cpCap k)) (cpLine (k + 1)).toK = 1 := by
  rw [pull_toK, Proj.toK_eq_of_mvnEquiv (mvnEquiv_cpLine_comp_incl_cpCap k), Proj.toK_one,
    Nat.cast_one]

/-- `y` vanishes on the cap. -/
theorem pull_incl_cpCap_cpY : pull (KRel.incl (cpCap k)) (cpY (k + 1)) = 0 := by
  rw [cpY, map_sub, map_one, pull_incl_cpCap_cpLine, sub_self]

/-- `y` on `ℂP^{k+1}` is the image of a relative class on `(ℂP^{k+1}, cap)`. -/
theorem exists_toK_eq_cpY :
    ∃ r : KRel (TauCeti.ComplexProjectiveSpace (k + 1)) (cpCap k), KRel.toK r = cpY (k + 1) :=
  KRel.exists_toK_eq (pull_incl_cpCap_cpY k)

end Line

/-! ### Nilpotency -/

theorem cpLine_zero_apply (x : TauCeti.ComplexProjectiveSpace 0) : cpLine 0 x = 1 := by
  obtain ⟨z, rfl⟩ := mk_surjective 0 x
  rw [cpLine_mk]
  ext i j
  rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0, rankOne_apply,
    one_apply_eq,
    ← dotProduct_star_of_mem_sphere z]
  simp [dotProduct]

/-- `H` is trivial on the point `ℂP⁰`. -/
theorem cpLine_zero : cpLine 0 = Proj.one _ 1 := Proj.ext cpLine_zero_apply

theorem cpY_zero : cpY 0 = 0 := by
  rw [cpY, cpLine_zero, Proj.toK_one, Nat.cast_one, sub_self]

/-- **`y^{k+1} = 0` in `K(ℂPᵏ)`** (Atiyah, *K-Theory*, §2.7; Hatcher, *Vector Bundles and
K-Theory*, §2.2), by induction on `k` through the cell decomposition `ℂP^{k+1} = cap ∪ D(H)`. -/
theorem cpY_pow_eq_zero : ∀ k : ℕ, cpY k ^ (k + 1) = 0
  | 0 => by rw [zero_add, pow_one, cpY_zero]
  | k + 1 => by
    obtain ⟨r, hr⟩ := exists_toK_eq_cpY k
    have h1 : cpExcision k (cpY (k + 1) ^ (k + 1) • r) = 0 := by
      rw [cpExcision_smul, map_pow, pull_cpHyperplane_cpY, cpY_pow_eq_zero k, map_zero, zero_smul]
    have h2 : cpY (k + 1) ^ (k + 1) • r = 0 :=
      (cpExcision k).injective (h1.trans (map_zero _).symm)
    calc cpY (k + 1) ^ (k + 1 + 1) = cpY (k + 1) ^ (k + 1) * KRel.toK r := by rw [pow_succ, hr]
      _ = KRel.toK (cpY (k + 1) ^ (k + 1) • r) := (KRel.toK_smul _ _).symm
      _ = 0 := by rw [h2, map_zero]

end TopComb.KTheory
