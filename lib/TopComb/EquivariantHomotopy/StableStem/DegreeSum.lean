module

public import TopComb.EquivariantHomotopy.StableStem.FixedDegree
public import TopComb.EquivariantHomotopy.StableStem.Ring

/-!
# Degrees of sums and of suspensions

Let `G` be a finite group and let `V` be a complex representation of `G`. This file contains two
properties of the degrees `deg f^H` of the pointed `G`-maps `f : S^V → S^V`.

* `TopComb.sphereFixedDegree_sphereSum`: `deg (f + g)^H = deg f^H + deg g^H` for the sum of two
  self-maps of `S^{ℂ ⊕ V}`. Both maps are deformed so that they are constant near the base point;
  then `f + g` is a sum of two maps with disjoint supports.
* `TopComb.sphereFixedDegree_id_smash`: `deg (id ∧ f)^H = deg f^H` for the suspension
  `id ∧ f : S^{U ⊕ V} → S^{U ⊕ V}`, if `V^H ≠ 0`. By the Hopf theorem the map `f^H` is homotopic to
  the sum of `d = deg f^H` copies of the identity, and suspensions of sums are sums of suspensions.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]

/-! ### The dimension of `ℂ ⊕ V` -/

omit [FiniteDimensional ℂ V] in
theorem two_le_finrank_line [FiniteDimensional ℂ V] (H : Subgroup G) :
    2 ≤ finrank ℝ (repFixed (TrivialLine G × V) H) := by
  let L : TrivialLine G →ₗ[ℝ] repFixed (TrivialLine G × V) H :=
    { toFun := fun z ↦ ⟨(z, 0), fun g _ ↦ Prod.ext rfl (smul_zero g)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  have h1 : Function.Injective L := fun z w h ↦
    congrArg (fun p : repFixed (TrivialLine G × V) H ↦ p.1.1) h
  have h2 : finrank ℝ (TrivialLine G) = 2 := Complex.finrank_real_complex
  exact h2.symm.le.trans (LinearMap.finrank_le_finrank_of_injective h1)

theorem hasEvenGaps_line : HasEvenGaps G (TrivialLine G × V) :=
  hasEvenGaps_of_complex (zero_lt_two.trans_le (two_le_finrank_line ⊤))

/-! ### The degree of a sum -/

omit [SMulCommClass G ℂ V] in
theorem sphereSum_homotopic {f f' g g' : SphereSelfMap G (TrivialLine G × V)}
    (hf : PointedEquivariantHomotopic f f') (hg : PointedEquivariantHomotopic g g') :
    PointedEquivariantHomotopic (sphereSum f g) (sphereSum f' g') := by
  rw [← smashZeroClass_eq_iff] at hf hg ⊢
  rw [smashZeroClass_sphereSum, smashZeroClass_sphereSum, hf, hg]

omit [SMulCommClass G ℂ V] in
theorem complexPinch_left_homotopic :
    PointedEquivariantHomotopic (complexPinch G V).left (.id G ∞) := by
  rw [← sphereExtend_id (lineSplit G V) (lineSplit_smul G V)]
  exact sphereExtend_homotopic _ _ linePinch_left

omit [SMulCommClass G ℂ V] in
theorem complexPinch_right_homotopic :
    PointedEquivariantHomotopic (complexPinch G V).right (.id G ∞) := by
  rw [← sphereExtend_id (lineSplit G V) (lineSplit_smul G V)]
  exact sphereExtend_homotopic _ _ linePinch_right

/-- There is a self-map of `S^E` which is homotopic to the identity and maps a neighbourhood of `∞`
to `∞`. -/
theorem exists_collapse_infty [Finite G] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E] :
    ∃ c : SphereSelfMap G E, PointedEquivariantHomotopic (.id G ∞) c ∧
      ∃ W : Set (OnePoint E), IsOpen W ∧ ∞ ∈ W ∧ ∀ x ∈ W, c.1 x = ∞ := by
  have := continuousConstSMul_of_real (G := G) E
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨K, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G E
  obtain ⟨c, hc, W, hW, h0, hcW⟩ := exists_collapsing_map K.isGCofibration
  exact ⟨⟨⟨c.1, c.2⟩, hcW _ h0⟩, isPointedGHomotopic_gMap_iff.1 hc, W, hW, h0, hcW⟩

/-- **The degree of a sum**: `deg (f + g)^H = deg f^H + deg g^H` for pointed `G`-maps
`f, g : S^{ℂ ⊕ V} → S^{ℂ ⊕ V}`. -/
theorem sphereFixedDegree_sphereSum [Finite G] (f g : SphereSelfMap G (TrivialLine G × V))
    (H : Subgroup G) :
    sphereFixedDegree (sphereSum f g) H = sphereFixedDegree f H + sphereFixedDegree g H := by
  obtain ⟨c, hc, W, hW, h0, hcW⟩ := exists_collapse_infty (G := G) (TrivialLine G × V)
  have hf : PointedEquivariantHomotopic f (f.comp c) :=
    (PointedEquivariantHomotopic.refl f).comp hc
  have hg : PointedEquivariantHomotopic g (g.comp c) :=
    (PointedEquivariantHomotopic.refl g).comp hc
  let P := complexPinch G V
  have h1 : sphereFixedDegree ((f.comp c).comp P.left) H = sphereFixedDegree f H :=
    sphereFixedDegree_eq_of_homotopic (hf.symm.comp complexPinch_left_homotopic) H
  have h2 : sphereFixedDegree ((g.comp c).comp P.right) H = sphereFixedDegree g H :=
    sphereFixedDegree_eq_of_homotopic (hg.symm.comp complexPinch_right_homotopic) H
  rw [sphereFixedDegree_eq_of_homotopic (sphereSum_homotopic hf hg) H, ← h1, ← h2]
  have hf0 : ∀ x ∈ W, (f.comp c).1 x = ∞ := fun x hx ↦ (congrArg f.1 (hcW x hx)).trans f.2
  have hg0 : ∀ x ∈ W, (g.comp c).1 x = ∞ := fun x hx ↦ (congrArg g.1 (hcW x hx)).trans g.2
  let F := MulAction.fixedPoints H (OnePoint (TrivialLine G × V))
  refine selfMapDegree_eq_add (zero_lt_two.trans_le (two_le_finrank_line H))
    (E₁ := {x : F | P.left.1 x.1 ∈ Wᶜ}) (E₂ := {x : F | P.right.1 x.1 ∈ Wᶜ}) (y := ⟨∞, fun _ ↦ rfl⟩)
    (hW.isClosed_compl.preimage (P.left.1.continuous.comp continuous_subtype_val))
    (hW.isClosed_compl.preimage (P.right.1.continuous.comp continuous_subtype_val))
    (disjoint_left.2 fun x h1 h2 ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rcases P.disj x.1 with h | h
    · exact h1 ((congrArg (· ∈ W) h).mpr h0)
    · exact h2 ((congrArg (· ∈ W) h).mpr h0)
  · have hx' : P.right.1 x.1 ∈ W := not_not.1 hx
    refine ⟨Subtype.ext ?_, Subtype.ext (hg0 _ hx')⟩
    rcases P.disj x.1 with h | h
    · refine (sphereSum_of_left (f.comp c) (g.comp c) h).trans ((hg0 _ hx').trans ?_)
      exact (hf0 _ ((congrArg (· ∈ W) h).mpr h0)).symm
    · exact sphereSum_of_right (f.comp c) (g.comp c) h
  · have hx' : P.left.1 x.1 ∈ W := not_not.1 hx
    refine ⟨Subtype.ext ?_, Subtype.ext (hf0 _ hx')⟩
    rcases P.disj x.1 with h | h
    · exact sphereSum_of_left (f.comp c) (g.comp c) h
    · refine (sphereSum_of_right (f.comp c) (g.comp c) h).trans ((hf0 _ hx').trans ?_)
      exact (hg0 _ ((congrArg (· ∈ W) h).mpr h0)).symm

variable (V) in
/-- The degree `f ↦ deg f^H` as a homomorphism on the group `[S^{ℂ ⊕ V}, S^{ℂ ⊕ V}]⁰_G`. -/
def sphereFixedDegreeHom [Finite G] (H : Subgroup G) :
    RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) (TrivialLine G × V) →+ ℤ :=
  AddMonoidHom.mk' (Quotient.lift (fun F ↦ sphereFixedDegree (ofSmashZero F) H) fun F F' h ↦
    sphereFixedDegree_eq_of_homotopic (smashZeroMap_homotopic_iff.1 (by
      rw [smashZeroMap_ofSmashZero, smashZeroMap_ofSmashZero]
      exact h)) H) fun c d ↦ by
    obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
    obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq d
    rw [← smashZeroClass_sphereSum]
    exact sphereFixedDegree_sphereSum f g H

theorem sphereFixedDegreeHom_smashZeroClass [Finite G] (H : Subgroup G)
    (f : SphereSelfMap G (TrivialLine G × V)) :
    sphereFixedDegreeHom V H (smashZeroClass f) = sphereFixedDegree f H := rfl

/-! ### The degree of a suspension, without group action -/

/-- For the trivial group the degree is an injective homomorphism `[S^{ℂ ⊕ V}, S^{ℂ ⊕ V}]⁰ → ℤ`.
This is the classical theorem of Hopf. -/
theorem sphereFixedDegreeHom_injective [Subsingleton G] [Finite G] :
    Function.Injective (sphereFixedDegreeHom (G := G) V ⊤) := by
  intro c d h
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
  obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq d
  refine smashZeroClass_eq_iff.2 ((sphereSelfMap_homotopic_iff hasEvenGaps_line f g).2 fun H ↦ ?_)
  obtain rfl : H = ⊤ := Subsingleton.elim _ _
  exact h

/-- If `d : A → ℤ` is an injective homomorphism with `d a = 1`, then `A` is generated by `a`; a
homomorphism `S : A → B` with `d' (S a) = 1` satisfies `d' ∘ S = d`. -/
theorem addMonoidHom_comp_eq_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {d : A →+ ℤ} (hd : Function.Injective d) {a : A} (ha : d a = 1) {S : A →+ B} {d' : B →+ ℤ}
    (ha' : d' (S a) = 1) (c : A) : d' (S c) = d c := by
  have h : c = d c • a := hd (by rw [map_zsmul, ha, smul_eq_mul, mul_one])
  rw [h, map_zsmul, map_zsmul, map_zsmul, ha, ha']

/-- For the trivial group the suspension `id ∧ f` has the same degree as `f`. -/
theorem sphereFixedDegree_id_smash_of_subsingleton [Subsingleton G] [Finite G] {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
    [SMulCommClass G ℂ U] (f : SphereSelfMap G (TrivialLine G × V)) :
    sphereFixedDegree (sphereSmash ((lineIso (LinearEquiv.refl ℂ (U × V))).restrictScalars ℝ)
      (lineIso_smul fun _ _ ↦ rfl) (.id G ∞) f) ⊤ = sphereFixedDegree f ⊤ := by
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ (U × V) (g • p) =
    g • LinearEquiv.refl ℂ (U × V) p := fun _ _ ↦ rfl
  let S : RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) (TrivialLine G × V) →+
      RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) (TrivialLine G × (U × V)) :=
    AddMonoidHom.mk' (stab (lineIso (LinearEquiv.refl ℂ (U × V))) (lineIso_smul hr)) (stab_add hr)
  have hS (f : SphereSelfMap G (TrivialLine G × V)) : S (smashZeroClass f) = smashZeroClass
      (sphereSmash ((lineIso (LinearEquiv.refl ℂ (U × V))).restrictScalars ℝ)
        (lineIso_smul hr) (.id G ∞) f) := stab_smashZeroClass _ _ f
  have h1 : sphereFixedDegree
      (sphereSmash ((lineIso (LinearEquiv.refl ℂ (U × V))).restrictScalars ℝ)
      (lineIso_smul hr) (.id G ∞) (.id G ∞ : SphereSelfMap G (TrivialLine G × V))) ⊤ = 1 :=
    (congrArg (fun F ↦ sphereFixedDegree F ⊤) (sphereSmash_id _ _)).trans
      (sphereFixedDegree_id (two_le_finrank_line _))
  exact (congrArg (sphereFixedDegreeHom (U × V) ⊤) (hS f)).symm.trans
    (addMonoidHom_comp_eq_of_injective (d := sphereFixedDegreeHom V ⊤)
      sphereFixedDegreeHom_injective
      ((sphereFixedDegreeHom_smashZeroClass _ _).trans
        (sphereFixedDegree_id (two_le_finrank_line _)))
      (S := S) (d' := sphereFixedDegreeHom (U × V) ⊤)
      ((congrArg (sphereFixedDegreeHom (U × V) ⊤) (hS _)).trans
        ((sphereFixedDegreeHom_smashZeroClass _ _).trans h1)) (smashZeroClass f))

/-! ### Restriction to fixed point sets -/

section Restrict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Type} [Group T] [Subsingleton T] [DistribMulAction T E] {W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {H : Subgroup G}

/-- The homeomorphism `S^E ≅ (S^W)^H` given by an isomorphism `E ≅ W^H`. -/
def fixedSphereOfEquiv (e : E ≃ₗ[ℝ] repFixed W H) :
    OnePoint E ≃ₜ MulAction.fixedPoints H (OnePoint W) :=
  e.toContinuousLinearEquiv.toHomeomorph.onePointCongr.trans (onePointFixedHomeomorph H)

theorem fixedSphereOfEquiv_coe (e : E ≃ₗ[ℝ] repFixed W H) (v : E) :
    (fixedSphereOfEquiv e (v : OnePoint E)).1 = ((e v).1 : OnePoint W) := rfl

theorem fixedSphereOfEquiv_infty (e : E ≃ₗ[ℝ] repFixed W H) :
    (fixedSphereOfEquiv e ∞).1 = ∞ := rfl

variable (T) in
/-- The map `f^H : S^{W^H} → S^{W^H}`, as a self-map of `S^E` for an isomorphism `E ≅ W^H` and the
trivial group `T`. -/
def restrictSphere (e : E ≃ₗ[ℝ] repFixed W H) (f : SphereSelfMap G W) : SphereSelfMap T E :=
  ⟨⟨⟨fun z ↦ (fixedSphereOfEquiv e).symm (f.gMap.fixed H (fixedSphereOfEquiv e z)),
      (fixedSphereOfEquiv e).symm.continuous.comp
        ((f.gMap.fixed H).continuous.comp (fixedSphereOfEquiv e).continuous)⟩,
    fun g z ↦ by
      obtain rfl : g = 1 := Subsingleton.elim _ _
      rw [one_smul, one_smul]⟩,
    (fixedSphereOfEquiv e).symm_apply_eq.2 (Subtype.ext f.2)⟩

theorem fixedSphereOfEquiv_restrictSphere (e : E ≃ₗ[ℝ] repFixed W H) (f : SphereSelfMap G W)
    (z : OnePoint E) : (fixedSphereOfEquiv e ((restrictSphere T e f).1 z)).1 =
      f.1 (fixedSphereOfEquiv e z).1 :=
  congrArg Subtype.val ((fixedSphereOfEquiv e).apply_symm_apply _)

theorem sphereFixedDegree_restrictSphere [SMulCommClass T ℝ E] (e : E ≃ₗ[ℝ] repFixed W H)
    (f : SphereSelfMap G W) :
    sphereFixedDegree (restrictSphere T e f) ⊤ = sphereFixedDegree f H := by
  have h1 (v : E) (g : T) : g • v = v := by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_smul _ v
  have h2 (z : OnePoint E) (g : T) : g • z = z := by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_smul _ z
  let k : repFixed E (⊤ : Subgroup T) ≃ₗ[ℝ] E :=
    { (repFixed E (⊤ : Subgroup T)).subtype with
      invFun := fun v ↦ ⟨v, fun g _ ↦ h1 v g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let h : MulAction.fixedPoints (⊤ : Subgroup T) (OnePoint E) ≃ₜ
      MulAction.fixedPoints H (OnePoint W) :=
    ((Homeomorph.setCongr (eq_univ_of_forall fun z ↦
      MulAction.mem_fixedPoints.2 fun g ↦ h2 z g.1)).trans
      (Homeomorph.Set.univ _)).trans (fixedSphereOfEquiv e)
  rw [sphereFixedDegree, sphereFixedDegree, (k.trans e).finrank_eq]
  exact selfMapDegree_eq_of_semiconj h fun z ↦
    Subtype.ext (fixedSphereOfEquiv_restrictSphere (T := T) e f z.1)

end Restrict

/-- **Suspension does not change the degrees** `deg f^H` with `V^H ≠ 0`: the maps
`id ∧ f : S^{U ⊕ V} → S^{U ⊕ V}` and `f : S^V → S^V` have the same degree on the fixed point sets
of `H`. -/
theorem sphereFixedDegree_id_smash {U W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction G U] [SMulCommClass G ℂ U] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G V)
    {H : Subgroup G} (hH : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) H =
      sphereFixedDegree f H := by
  let M (k : ℕ) : ComplexModule (Equiv.Perm Empty) := ⟨k, 1⟩
  have hM (k : ℕ) : finrank ℝ (M k).Space = 2 * k := by
    change finrank ℝ (Fin k → ℂ) = 2 * k
    rw [finrank_real_of_complex, finrank_fin_fun]
  obtain ⟨l, hl⟩ := even_finrank_repFixed (E := U) H
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ (repFixed V H) = 2 * k + 2 := by
    obtain ⟨k, hk⟩ := even_finrank_repFixed (E := V) H
    exact ⟨k - 1, by omega⟩
  let eU : (M l).Space ≃ₗ[ℝ] repFixed U H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hM, hl, two_mul])
  let eV : (TrivialLine (Equiv.Perm Empty) × (M k).Space) ≃ₗ[ℝ] repFixed V H :=
    LinearEquiv.ofFinrankEq _ _ (by
      have h2 : finrank ℝ (TrivialLine (Equiv.Perm Empty)) = 2 := Complex.finrank_real_complex
      rw [finrank_prod, hM, h2, hk, add_comm])
  let ψ := (lineIso (G := Equiv.Perm Empty)
    (LinearEquiv.refl ℂ ((M l).Space × (M k).Space))).restrictScalars ℝ
  let eW : (TrivialLine (Equiv.Perm Empty) × ((M l).Space × (M k).Space)) ≃ₗ[ℝ] repFixed W H :=
    ψ.symm.trans ((eU.prodCongr eV).trans ((repFixedProd H).symm.trans
      (repFixedCongr (φ.restrictScalars ℝ) hφ H)))
  have hW (p : OnePoint (M l).Space × OnePoint (TrivialLine (Equiv.Perm Empty) × (M k).Space)) :
      (fixedSphereOfEquiv eW (sphereAdd ψ p)).1 = sphereAdd (φ.restrictScalars ℝ)
        ((fixedSphereOfEquiv eU p.1).1, (fixedSphereOfEquiv eV p.2).1) := by
    obtain ⟨p, q⟩ := p
    cases p with
    | infty => rfl
    | coe u =>
      cases q with
      | infty => rfl
      | coe v =>
        change (((eW (ψ (u, v))).1 : W) : OnePoint W) = ((φ ((eU u).1, (eV v).1) : W) : OnePoint W)
        refine congrArg OnePoint.some ?_
        change ((repFixedCongr (φ.restrictScalars ℝ) hφ H) ((repFixedProd H).symm
          ((eU.prodCongr eV) (ψ.symm (ψ (u, v)))))).1 = _
        rw [LinearEquiv.symm_apply_apply]
        rfl
  have key : restrictSphere (Equiv.Perm Empty) eW
      (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) =
      sphereSmash ψ (lineIso_smul fun _ _ ↦ rfl) (.id (Equiv.Perm Empty) ∞)
        (restrictSphere (Equiv.Perm Empty) eV f) := by
    refine sphereExtend_ext ψ fun p ↦ (fixedSphereOfEquiv eW).injective (Subtype.ext ?_)
    have h1 := sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ (.id G ∞) f
      ((fixedSphereOfEquiv eU p.1).1, (fixedSphereOfEquiv eV p.2).1)
    have h2 := sphereSmash_sphereAdd ψ (lineIso_smul fun _ _ ↦ rfl) (.id (Equiv.Perm Empty) ∞)
      (restrictSphere (Equiv.Perm Empty) eV f) p
    rw [fixedSphereOfEquiv_restrictSphere, hW]
    refine h1.trans (Eq.trans ?_ (congrArg (fun z ↦ (fixedSphereOfEquiv eW z).1) h2).symm)
    rw [hW]
    exact congrArg (fun z ↦ sphereAdd (φ.restrictScalars ℝ) ((fixedSphereOfEquiv eU p.1).1, z))
      (fixedSphereOfEquiv_restrictSphere eV f p.2).symm
  rw [← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) eW, key,
    ← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) eV]
  exact sphereFixedDegree_id_smash_of_subsingleton (restrictSphere (Equiv.Perm Empty) eV f)

end TopComb
