module

public import TopComb.BurnsideRingLie.OrthogonalGroupTwo
public import TopComb.Cech.TorusDensity
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso
public import TopComb.EquivariantHomotopy.StableStemLie.DegreeContinuity
public import TopComb.EquivariantHomotopy.SuspensionLie.Stability

/-!
# Suspension maps which are not bijective

Let `G` be a finite group. For pointed `G`-complexes `X` and `Y` of finite dimension there is a
representation `V` such that the suspension map
`Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective for all representations `U`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (2.11), Exercise 3, p. 110). This file
shows that for a compact Lie group `V` has to depend on `U`, already for `X = Y = S⁰`.

* `TopComb.sphereFixedDegree_id_smash_of_even`: the degrees `deg f^H` do not change under suspension
  by a real representation `U`, if `U^H` and `V^H ≠ 0` have even dimensions.
* `TopComb.exists_not_bijective_repSuspensionClasses`: let `K ≠ G` be a closed subgroup of the
  compact Lie group `G` with finite `NK/K`, and let `V` be a representation with `V^K = V^G`. Then
  there is a representation `U` such that `Σ^U` is not bijective on `[Σ^V S⁰, Σ^V S⁰]⁰_G`. The
  degrees at `K` and `G` of the maps `id ∧ g` agree, and the stable map with the degree function of
  the element `[G/K]` of the Burnside ring has different degrees at `K` and `G`.
* `TopComb.OrthogonalTwo.exists_repFixed_dihedral_eq`: for each representation `V` of `O(2)` there
  is a dihedral group `D_m` with `V^{D_m} = V^{O(2)}`.
* `TopComb.OrthogonalTwo.exists_not_bijective_repSuspensionClasses`: for each representation `V` of
  `O(2)` there is a representation `U` such that `Σ^U` is not bijective on `[Σ^V S⁰, Σ^V S⁰]⁰`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Degrees and suspensions by real representations -/

section Degree

variable {G : Type} [Group G]
  {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [DistribMulAction G U] [SMulCommClass G ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction G W] [SMulCommClass G ℝ W]
  (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The restriction of `id ∧ f` to the fixed point sets of `H` is the smash product of the identity
and the restriction of `f`. -/
theorem restrictSphere_id_smash {T E F L : Type} [Group T] [Subsingleton T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction T E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DistribMulAction T F]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction T L]
    {H : Subgroup G} (eU : E ≃ₗ[ℝ] repFixed U H) (eV : F ≃ₗ[ℝ] repFixed V H)
    (eW : L ≃ₗ[ℝ] repFixed W H) (ψ : (E × F) ≃ₗ[ℝ] L) (hψ : ∀ (t : T) p, ψ (t • p) = t • ψ p)
    (hW : ∀ u v, (eW (ψ (u, v))).1 = φ ((eU u).1, (eV v).1)) (f : SphereSelfMap G V) :
    restrictSphere T eW (sphereSmash φ hφ (.id G ∞) f) =
      sphereSmash ψ hψ (.id T ∞) (restrictSphere T eV f) := by
  have hW' (p : OnePoint E × OnePoint F) : (fixedSphereOfEquiv eW (sphereAdd ψ p)).1 =
      sphereAdd φ ((fixedSphereOfEquiv eU p.1).1, (fixedSphereOfEquiv eV p.2).1) := by
    obtain ⟨p, q⟩ := p
    cases p with
    | infty => rfl
    | coe u =>
      cases q with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (hW u v)
  refine sphereExtend_ext ψ fun p ↦ (fixedSphereOfEquiv eW).injective (Subtype.ext ?_)
  have h1 := sphereSmash_sphereAdd φ hφ (.id G ∞) f
    ((fixedSphereOfEquiv eU p.1).1, (fixedSphereOfEquiv eV p.2).1)
  have h2 := sphereSmash_sphereAdd ψ hψ (.id T ∞) (restrictSphere T eV f) p
  rw [fixedSphereOfEquiv_restrictSphere, hW']
  refine h1.trans (Eq.trans ?_ (congrArg (fun z ↦ (fixedSphereOfEquiv eW z).1) h2).symm)
  rw [hW']
  exact congrArg (fun z ↦ sphereAdd φ ((fixedSphereOfEquiv eU p.1).1, z))
    (fixedSphereOfEquiv_restrictSphere eV f p.2).symm

/-- **Suspension does not change the degrees**, for real representations: if `U^H` and `V^H ≠ 0`
have even dimensions, the maps `id ∧ f : S^{U ⊕ V} → S^{U ⊕ V}` and `f : S^V → S^V` have the same
degree on the fixed point sets of `H`. For complex representations this is
`TopComb.sphereFixedDegree_id_smash`. -/
theorem sphereFixedDegree_id_smash_of_even (f : SphereSelfMap G V) {H : Subgroup G}
    (hU : Even (finrank ℝ (repFixed U H))) (hV : Even (finrank ℝ (repFixed V H)))
    (hH : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree (sphereSmash φ hφ (.id G ∞) f) H = sphereFixedDegree f H := by
  let M (k : ℕ) : ComplexModule (Equiv.Perm Empty) := ⟨k, 1⟩
  have hM (k : ℕ) : finrank ℝ (M k).Space = k + k := by
    change finrank ℝ (Fin k → ℂ) = k + k
    rw [finrank_real_of_complex, finrank_fin_fun, two_mul]
  obtain ⟨l, hl⟩ := hU
  obtain ⟨k, hk⟩ := hV
  let eU : (M l).Space ≃ₗ[ℝ] repFixed U H := LinearEquiv.ofFinrankEq _ _ ((hM l).trans hl.symm)
  let eV : (M k).Space ≃ₗ[ℝ] repFixed V H := LinearEquiv.ofFinrankEq _ _ ((hM k).trans hk.symm)
  let eW : ((M l).Space × (M k).Space) ≃ₗ[ℝ] repFixed W H :=
    (eU.prodCongr eV).trans ((repFixedProd H).symm.trans (repFixedCongr φ hφ H))
  let ψ := LinearEquiv.refl ℂ ((M l).Space × (M k).Space)
  have hψ : ∀ (t : Equiv.Perm Empty) p, ψ (t • p) = t • ψ p := fun _ _ ↦ rfl
  have key := restrictSphere_id_smash φ hφ eU eV eW (ψ.restrictScalars ℝ) hψ (fun _ _ ↦ rfl) f
  have h0 : 0 < finrank ℝ (repFixed (M k).Space (⊤ : Subgroup (Equiv.Perm Empty))) := by
    have h1 : repFixed (M k).Space (⊤ : Subgroup (Equiv.Perm Empty)) = ⊤ :=
      eq_top_iff.2 fun _ _ _ _ ↦ rfl
    rw [h1, finrank_top, hM]
    omega
  rw [← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) eW, key,
    ← sphereFixedDegree_restrictSphere (T := Equiv.Perm Empty) eV]
  exact sphereFixedDegree_id_smash ψ hψ _ h0

omit [SMulCommClass G ℝ U] [SMulCommClass G ℝ V] [SMulCommClass G ℝ W] [FiniteDimensional ℝ W] in
/-- The stabilization of the class of `f : S^V → S^V` is the class of `id ∧ f`, for real
representations. -/
theorem stabClasses_smashZeroClass (f : SphereSelfMap G V) :
    stabClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) φ hφ (smashZeroClass f) =
      smashZeroClass (sphereSmash φ hφ (.id G ∞) f) := by
  refine congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate _ _ φ hφ _ fun u z ↦ ?_).symm
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (smashZeroMap _).2, (smashZeroMap _).2, translate_base]
  | hmk v x =>
    have h1 := sphereSmash_sphereAdd φ hφ (.id G ∞) f ((u : OnePoint U), (v : OnePoint V))
    rw [translate_mk_onePoint, smashZeroMap_mk, smashZeroMap_mk, translate_mk_onePoint]
    exact congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W (smul_infty_sphereZero G))) h1

end Degree

/-! ### Representations with `V^K = V^G` -/

section Example

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **A suspension map which is not bijective.** Let `K ≠ G` be a closed subgroup of the compact Lie
group `G` with finite `NK/K` and let `V` be a representation of `G` with `V^K = V^G`. Then there is
a representation `U` such that the suspension map
`Σ^U : [Σ^V S⁰, Σ^V S⁰]⁰_G → [Σ^U Σ^V S⁰, Σ^U Σ^V S⁰]⁰_G` is not bijective. -/
theorem exists_not_bijective_repSuspensionClasses (K : SubgroupSpace G) (hK : K.toSubgroup ≠ ⊤)
    [Finite (NormalizerQuotient K.toSubgroup)] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
    (hV : repFixed V K.toSubgroup = repFixed V (⊤ : Subgroup G)) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
      (_ : DistribMulAction G U) (_ : SMulCommClass G ℝ U) (_ : ContinuousSMul G U),
      ¬ Function.Bijective (repSuspensionClasses (G := G) U
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V
          (smul_infty_sphereZero G)) = Smash.base)
        (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V
          (smul_infty_sphereZero G)) = Smash.base)) := by
  have := hG.out.t2Space
  -- a self-map `f` of the sphere of a complex representation with the degrees of `[G/K]`
  obtain ⟨M, hM, f, -, hf, -⟩ := exists_common_stemClassOver
    (burnsideStemEquivLie G (LieBurnsideRing.orbit K)) (burnsideStemEquivLie G
      (LieBurnsideRing.orbit K))
  have hdeg (H : SubgroupSpace G) : sphereFixedDegree f H.toSubgroup =
      LieBurnsideRing.mark H (LieBurnsideRing.orbit K) := by
    rw [← stemDegreeOver_burnsideStemEquivLie, ← hf, stemDegreeOver_stemClassOver_line hM]
  let S : SubgroupSpace G := .mk ⊤ isClosed_univ
  have hdegK : sphereFixedDegree f K.toSubgroup ≠ 0 := by
    rw [hdeg, LieBurnsideRing.mark_orbit_self]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hdegG : sphereFixedDegree f ⊤ = 0 := by
    refine ((hdeg S).trans (LieBurnsideRing.mark_orbit K S)).trans ?_
    have : IsEmpty (fixedSubMulAction S.toSubgroup (G ⧸ K.toSubgroup)) := by
      refine ⟨fun x ↦ hK (eq_top_iff.2 fun g _ ↦ ?_)⟩
      obtain ⟨x, hx⟩ := x
      induction x using QuotientGroup.induction_on with
      | H a =>
        have h1 := hx (a * g * a⁻¹) (Subgroup.mem_top _)
        have h2 : ((a * g : G) : G ⧸ K.toSubgroup) = (a : G ⧸ K.toSubgroup) := by
          refine Eq.trans (congrArg _ ?_) h1
          change a * g = a * g * a⁻¹ * a
          rw [inv_mul_cancel_right]
        simpa using QuotientGroup.eq.1 h2.symm
    exact Cech.eulerChar_of_isEmpty _ _
  have := AdmissibleReps.mem_continuous_iff.1 hM
  have : ContinuousSMul G (TrivialLine G) := ⟨continuous_snd⟩
  let C := TrivialLine G × M
  let N := (TrivialLine G × V) × V
  refine ⟨C × (TrivialLine G × V), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun hbij ↦ hdegK ?_⟩
  let φ : ((C × (TrivialLine G × V)) × V) ≃ₗ[ℝ] (C × N) := LinearEquiv.prodAssoc ℝ _ _ _
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let χ : (N × C) ≃ₗ[ℝ] (C × N) := LinearEquiv.prodComm ℝ _ _
  have hχ : ∀ (g : G) p, χ (g • p) = g • χ p := fun _ _ ↦ rfl
  -- the map `f ∧ id` is homotopic to a map `id ∧ g`
  obtain ⟨c, hc⟩ := (bijective_stabClasses φ hφ hbij).2
    (smashZeroClass (sphereSmash χ hχ (.id G ∞) f))
  obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq c
  rw [stabClasses_smashZeroClass, smashZeroClass_eq_iff] at hc
  let g' : SphereSelfMap G N :=
    sphereSmash (LinearEquiv.refl ℝ ((TrivialLine G × V) × V)) (fun _ _ ↦ rfl) (.id G ∞) g
  have hg' : sphereSmash φ hφ (.id G ∞) g =
      sphereSmash (LinearEquiv.refl ℝ (C × N)) (fun _ _ ↦ rfl) (.id G ∞) g' := by
    refine sphereExtend_ext φ fun p ↦ (sphereSmash_sphereAdd φ hφ _ g p).trans ?_
    obtain ⟨u, v⟩ := p
    cases u with
    | infty => exact (sphereSmash (LinearEquiv.refl ℝ (C × N)) (fun _ _ ↦ rfl) _ g').2.symm
    | coe u =>
      have h1 : sphereAdd φ ((u : OnePoint (C × (TrivialLine G × V))), v) =
          sphereAdd (LinearEquiv.refl ℝ (C × N)) ((u.1 : OnePoint C),
            sphereAdd (LinearEquiv.refl ℝ N) ((u.2 : OnePoint (TrivialLine G × V)), v)) := by
        cases v <;> rfl
      have h2 : ∀ w : OnePoint V, sphereAdd φ ((u : OnePoint (C × (TrivialLine G × V))), w) =
          sphereAdd (LinearEquiv.refl ℝ (C × N)) ((u.1 : OnePoint C),
            sphereAdd (LinearEquiv.refl ℝ N) ((u.2 : OnePoint (TrivialLine G × V)), w)) := by
        intro w
        cases w <;> rfl
      rw [h1]
      refine (h2 _).trans (Eq.trans ?_ (sphereSmash_sphereAdd _ _ _ g' _).symm)
      exact congrArg (fun w ↦ sphereAdd (LinearEquiv.refl ℝ (C × N)) ((u.1 : OnePoint C), w))
        (sphereSmash_sphereAdd (LinearEquiv.refl ℝ N) (fun (_ : G) _ ↦ rfl) (.id G ∞) g
          ((u.2 : OnePoint (TrivialLine G × V)), v)).symm
  -- the dimensions of the fixed spaces
  have hC (H : Subgroup G) : Even (finrank ℝ (repFixed C H)) := even_finrank_repFixed (E := C) H
  have hC0 (H : Subgroup G) : 0 < finrank ℝ (repFixed C H) :=
    zero_lt_two.trans_le (two_le_finrank_line (V := M) H)
  have hL (H : Subgroup G) : finrank ℝ (repFixed (TrivialLine G) H) = 2 := by
    have h1 : repFixed (TrivialLine G) H = ⊤ := eq_top_iff.2 fun _ _ _ _ ↦ rfl
    rw [h1, finrank_top]
    exact Complex.finrank_real_complex
  have hN (H : Subgroup G) : finrank ℝ (repFixed N H) = 2 + 2 * finrank ℝ (repFixed V H) := by
    rw [finrank_repFixed_prod, finrank_repFixed_prod, hL]
    ring
  have hdeg' (H : Subgroup G) : sphereFixedDegree f H = sphereFixedDegree g' H := by
    have hN1 : Even (finrank ℝ (repFixed N H)) := by
      rw [hN]
      exact even_two.add (even_two_mul _)
    have h1 := sphereFixedDegree_id_smash_of_even χ hχ f hN1 (hC H) (hC0 H)
    have h2 := sphereFixedDegree_id_smash_of_even (LinearEquiv.refl ℝ (C × N)) (fun _ _ ↦ rfl) g'
      (hC H) hN1 (by rw [hN]; omega)
    exact h1.symm.trans ((sphereFixedDegree_eq_of_homotopic hc H).symm.trans
      ((congrArg (fun F ↦ sphereFixedDegree F H) hg').trans h2))
  rw [hdeg', ← hdegG, hdeg']
  refine sphereFixedDegree_eq_of_fixedPoints_eq g' (Set.ext fun x ↦ ?_)
  cases x with
  | infty => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | coe x =>
    have hx (H : Subgroup G) : ((x : OnePoint N) ∈ MulAction.fixedPoints H (OnePoint N)) ↔
        x.1.2 ∈ repFixed V H ∧ x.2 ∈ repFixed V H := by
      refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun h k ↦ congrArg OnePoint.some
        (Prod.ext (Prod.ext rfl (h.1 k k.2)) (h.2 k k.2))⟩
      · exact congrArg (fun y : N ↦ y.1.2) (OnePoint.coe_injective (h ⟨k, hk⟩))
      · exact congrArg (fun y : N ↦ y.2) (OnePoint.coe_injective (h ⟨k, hk⟩))
    rw [hx, hx, hV]

end Example

/-! ### The group `O(2)` -/

namespace OrthogonalTwo

/-- **Fixed points of dihedral groups.** For each representation `V` of `O(2)` there is `m > 0` with
`V^{D_m} = V^{O(2)}`. -/
theorem exists_repFixed_dihedral_eq (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction OrthogonalTwo V] [SMulCommClass OrthogonalTwo ℝ V]
    [ContinuousSMul OrthogonalTwo V] :
    ∃ m : ℕ, 0 < m ∧ repFixed V (dihedral m) = repFixed V (⊤ : Subgroup OrthogonalTwo) := by
  let P : ℕ → Prop := fun d ↦ ∃ m : ℕ, 0 < m ∧ finrank ℝ (repFixed V (dihedral m)) = d
  classical
  have hP : ∃ d, P d := ⟨_, 1, one_pos, rfl⟩
  obtain ⟨m, hm, hd⟩ := Nat.find_spec hP
  refine ⟨m, hm, le_antisymm (fun v hv g _ ↦ ?_) fun v hv g _ ↦ hv g trivial⟩
  have hv' : ∀ k : ℕ, 0 < k → v ∈ repFixed V (dihedral k) := fun k hk ↦ by
    have h1 : repFixed V (dihedral (m * k)) ≤ repFixed V (dihedral m) :=
      fun w hw g hg ↦ hw g (dihedral_mono (dvd_mul_right m k) hg)
    have h2 := Submodule.eq_of_le_of_finrank_le h1
      (hd.trans_le (Nat.find_min' hP ⟨m * k, Nat.mul_pos hm hk, rfl⟩))
    rw [← h2] at hv
    exact fun g hg ↦ hv g (dihedral_mono (dvd_mul_left k m) hg)
  have hrot : ∀ z : Circle, rotation z • v = v := fun z ↦ by
    have hcl : IsClosed {z : Circle | rotation z • v = v} :=
      isClosed_eq (continuous_rotation.smul continuous_const) continuous_const
    refine (hcl.closure_subset_iff.2 ?_) (Cech.dense_circle_pow_prime_pow_eq_one one_lt_two z)
    rintro z ⟨k, hk⟩
    exact hv' (2 ^ k) (pow_pos two_pos k) _ (rotation_mem_dihedral_iff.2 hk)
  have href : reflection • v = v := hv' 1 one_pos _ (reflection_mem_dihedral 1)
  obtain ⟨z, rfl | rfl⟩ := exists_eq g
  · exact hrot z
  · rw [mul_smul, href, hrot]

/-- **Exercise II (2.11), 3 for `O(2)`** (T. tom Dieck, *Transformation Groups*, p. 110): for each
representation `V` of `O(2)` there is a representation `U` such that the suspension map
`Σ^U : [Σ^V S⁰, Σ^V S⁰]⁰ → [Σ^U Σ^V S⁰, Σ^U Σ^V S⁰]⁰` is not bijective. For finite groups there is a
representation `V` such that `Σ^U` is bijective for all `U`. -/
theorem exists_not_bijective_repSuspensionClasses (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction OrthogonalTwo V]
    [SMulCommClass OrthogonalTwo ℝ V] [ContinuousSMul OrthogonalTwo V] :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
      (_ : DistribMulAction OrthogonalTwo U) (_ : SMulCommClass OrthogonalTwo ℝ U)
      (_ : ContinuousSMul OrthogonalTwo U),
      ¬ Function.Bijective (repSuspensionClasses (G := OrthogonalTwo) U
        (Smash.smul_base : ∀ g : OrthogonalTwo, g • (Smash.base : RepSuspension OrthogonalTwo V
          (smul_infty_sphereZero OrthogonalTwo)) = Smash.base)
        (Smash.smul_base : ∀ g : OrthogonalTwo, g • (Smash.base : RepSuspension OrthogonalTwo V
          (smul_infty_sphereZero OrthogonalTwo)) = Smash.base)) := by
  obtain ⟨m, hm, h⟩ := exists_repFixed_dihedral_eq V
  have hfin : Finite (NormalizerQuotient (dihedral m)) :=
    Nat.finite_of_card_ne_zero (by rw [card_normalizerQuotient_dihedral hm]; exact two_ne_zero)
  have htop : dihedral m ≠ ⊤ := fun h1 ↦ by
    have h2 : dihedral (2 * m) = dihedral m :=
      le_antisymm (h1 ▸ le_top) (dihedral_mono (Dvd.intro_left 2 rfl))
    have h3 := card_dihedral hm
    have h4 := card_dihedral (Nat.mul_pos two_pos hm)
    rw [h2, h3] at h4
    omega
  have : Finite (NormalizerQuotient
      (SubgroupSpace.mk (dihedral m) (isClosed_dihedral m)).toSubgroup) := hfin
  exact TopComb.exists_not_bijective_repSuspensionClasses
    (SubgroupSpace.mk (dihedral m) (isClosed_dihedral m)) htop V h

end OrthogonalTwo

end TopComb
