module

public import TopComb.Mackey.OrdinaryTheory.RingCoefficients
public import TopComb.Mackey.OrdinaryTheory.SphereProducts
public import TopComb.Cech.CircleRootsQuotient
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Circle

/-!
# Rational cohomology of circle spaces and finite subgroups of the circle

Let `(X, A)` be a relative `S¹`-complex of finite orbit type and `G` a finite group which acts on
`X` through a homomorphism `ρ : G → S¹`, for example a finite subgroup of `S¹`. If `|G|` is
invertible in the ring `R`, then the projection induces isomorphisms
`H^n(X/G, A/G; M) ≅ H^n(X, A; M)` for all `R`-modules `M` (T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, remark after II (9.15), p. 167, for `R = ℚ`).

The proof shows first that the comparison of `C_*(X, A; Abb(?/G, ℤ))` with `C_*(X/G, A/G; ℤ)` is a
quasi-isomorphism, by induction over the `S¹`-cells: as a `G`-space, `S¹/H` is a point or the unit
sphere of a one-dimensional representation. Then the theorem on invariants applies, and `G` acts
trivially on `H^n(X, A; M)` because `S¹` is path connected.

* `CircleOrbit ρ H`: the `G`-space `S¹/H`; `CircleWeight ρ m`: the representation `ρ^m` on `ℂ`;
* `eq_circleRoots_of_isClosed`: the proper closed subgroups of the circle;
* `quasiIso_orbitComparison_circle`: the comparison for relative `S¹`-complexes;
* `singularCohomologyMap_translation_circle`: the trivial action on cohomology;
* `bijective_toOrbitPair_circle`: the theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Set TopComb.Cech

namespace TopComb

open GSpacePair

/-- The proper closed subgroups of the circle are the groups of roots of unity. -/
theorem eq_circleRoots_of_isClosed {H : Subgroup Circle} (hH : IsClosed (H : Set Circle))
    (hne : H ≠ ⊤) : ∃ m : ℕ, 0 < m ∧ H = circleRoots m := by
  obtain ⟨k, hk, hHk⟩ := exists_pow_eq_one_of_isClosed_circle hH hne
  have hle : H ≤ circleRoots k := fun z hz => mem_circleRoots.2 (hHk z hz)
  have := finite_circleRoots hk
  have hfin : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  refine ⟨Nat.card H, Nat.card_pos, ?_⟩
  have h1 : H ≤ circleRoots (Nat.card H) := fun z hz => mem_circleRoots.2 (by
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hz⟩ : H))))
  have := finite_circleRoots (Nat.card_pos (α := H))
  refine Subgroup.eq_of_le_of_card_ge h1 ?_
  obtain ⟨g, hg⟩ := (isCyclic_circleRoots (Nat.card_pos (α := H))).exists_generator
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_of_pow_eq_one (Subtype.ext g.2))

variable {G : Type} [Group G] (ρ : G →* Circle)

/-- The orbit `S¹/H` as a space on which `G` acts through `ρ : G → S¹`. -/
def CircleOrbit (_ : G →* Circle) (H : Subgroup Circle) : Type :=
  Circle ⧸ H

namespace CircleOrbit

variable {ρ} (H : Subgroup Circle)

instance : TopologicalSpace (CircleOrbit ρ H) :=
  inferInstanceAs (TopologicalSpace (Circle ⧸ H))

instance : MulAction G (CircleOrbit ρ H) :=
  MulAction.compHom (Circle ⧸ H) ρ

instance : ContinuousConstSMul G (CircleOrbit ρ H) :=
  ⟨fun g => (continuous_const_smul (ρ g) : Continuous fun q : Circle ⧸ H => ρ g • q)⟩

end CircleOrbit

/-- The one-dimensional representation `g ↦ ρ(g)^m` on the complex numbers. -/
def CircleWeight (_ : G →* Circle) (_ : ℕ) : Type :=
  ℂ

namespace CircleWeight

variable {ρ} {m : ℕ}

instance : NormedAddCommGroup (CircleWeight ρ m) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance : NormedSpace ℝ (CircleWeight ρ m) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

instance : FiniteDimensional ℝ (CircleWeight ρ m) :=
  inferInstanceAs (FiniteDimensional ℝ ℂ)

instance : DistribMulAction G (CircleWeight ρ m) :=
  DistribMulAction.compHom ℂ ((powMonoidHom m : Circle →* Circle).comp ρ)

/-- The complex number of a vector. -/
def val (v : CircleWeight ρ m) : ℂ :=
  v

theorem continuous_val : Continuous (val : CircleWeight ρ m → ℂ) :=
  continuous_id

theorem val_smul (g : G) (v : CircleWeight ρ m) :
    (g • v).val = ((ρ g ^ m : Circle) : ℂ) * v.val :=
  rfl

theorem val_ne_zero {v : CircleWeight ρ m} (h : v ≠ 0) : v.val ≠ 0 :=
  h

instance : SMulCommClass G ℝ (CircleWeight ρ m) :=
  ⟨fun g r v => mul_smul_comm r ((ρ g ^ m : Circle) : ℂ) v.val⟩

instance : ContinuousConstSMul G (CircleWeight ρ m) :=
  ⟨fun g => (continuous_const_mul ((ρ g ^ m : Circle) : ℂ) :)⟩

end CircleWeight

variable [Finite G]

/-- The comparison for the product of a discrete `G`-space with `S¹/H`. -/
theorem quasiIso_orbitComparison_discrete_prod_circleOrbit {H : Subgroup Circle}
    (hH : IsClosed (H : Set Circle)) (Y : GSpacePair G) [DiscreteTopology Y.carrier]
    (hY : Y.sub = ∅) (K : Type) [AddCommGroup K] :
    QuasiIso ((orbitComparison G K).app (prodSpace (CircleOrbit ρ H) Y)) := by
  by_cases hne : H = ⊤
  · subst hne
    have h1 : Subsingleton (CircleOrbit ρ ⊤) := QuotientGroup.subsingleton_quotient_top
    have h2 : DiscreteTopology (CircleOrbit ρ ⊤) := inferInstance
    have : DiscreteTopology (prodSpace (CircleOrbit ρ ⊤) Y).carrier :=
      inferInstanceAs (DiscreteTopology (Y.carrier × CircleOrbit ρ ⊤))
    exact quasiIso_orbitComparison_of_discrete K _
  · obtain ⟨m, hm, rfl⟩ := eq_circleRoots_of_isClosed hH hne
    let e := circleRootsQuotientHomeomorph hm
    have he (z : Circle) (q : Circle ⧸ circleRoots m) : e (z • q) = z ^ m * e q := by
      induction q using QuotientGroup.induction_on with
      | H w => exact mul_pow z w m
    let i : CircleOrbit ρ (circleRoots m) → PuncturedRep (CircleWeight ρ m) := fun q =>
      ⟨((e q : Circle) : ℂ), Circle.coe_ne_zero _⟩
    let N : PuncturedRep (CircleWeight ρ m) → Circle := fun v =>
      ⟨v.1.val / (‖v.1.val‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        have h0 : ‖v.1.val‖ ≠ 0 := norm_ne_zero_iff.2 (CircleWeight.val_ne_zero v.2)
        rw [norm_div, Complex.norm_real, norm_norm, div_self h0])⟩
    have hN : Continuous N := by
      have h1 : Continuous fun v : PuncturedRep (CircleWeight ρ m) => v.1.val :=
        CircleWeight.continuous_val.comp PuncturedRep.continuous_val
      refine continuous_induced_rng.2 (h1.div₀ ?_ fun v => ?_)
      · exact Complex.continuous_ofReal.comp (continuous_norm.comp h1)
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (CircleWeight.val_ne_zero v.2))
    have hNi (q : Circle ⧸ circleRoots m) : N (i q) = e q := by
      refine Circle.ext ?_
      change ((e q : Circle) : ℂ) / (‖((e q : Circle) : ℂ)‖ : ℂ) = ((e q : Circle) : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, div_one]
    have hNg (g : G) (v : PuncturedRep (CircleWeight ρ m)) : N (g • v) = ρ g ^ m * N v := by
      refine Circle.ext ?_
      change (((ρ g ^ m : Circle) : ℂ) * v.1.val) /
        (‖((ρ g ^ m : Circle) : ℂ) * v.1.val‖ : ℂ) =
          ((ρ g ^ m : Circle) : ℂ) * (v.1.val / ‖v.1.val‖)
      rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
    refine quasiIso_orbitComparison_of_retract K
      (prodSpaceMapRight Y (⟨i, ?_⟩ : C(_, _)) fun g q => Subtype.ext ?_)
      (prodSpaceMapRight Y (⟨fun v => e.symm (N v), e.symm.continuous.comp hN⟩ : C(_, _))
        fun g v => ?_) (hom_ext fun x => Prod.ext rfl ?_)
      (quasiIso_orbitComparison_discrete_prod_punctured (V := CircleWeight ρ m) K Y hY)
    · exact continuous_induced_rng.2
        ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).comp e.continuous)
    · exact congrArg (fun z : Circle => (z : ℂ)) (he (ρ g) q)
    · refine (congrArg e.symm (hNg g v)).trans (e.symm_apply_eq.2 ?_)
      exact ((he (ρ g) _).trans (congrArg _ (e.apply_symm_apply _))).symm
    · exact (congrArg e.symm (hNi x.2)).trans (e.symm_apply_apply x.2)

section Complexes

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- The point `(j, q)` of `∐_j S¹/H_j` for `q ∈ S¹/H`, `H = H_j`. -/
def circleLabel {A B : Set X} {n : ℕ} (c : GCellAttachment.{0, 0, 0} Circle A B n) {j : c.ι}
    {H : Subgroup Circle} (hj : c.isotropy j = H) (q : CircleOrbit ρ H) : CellPairs.Labels c :=
  ⟨j, (hj.symm ▸ (q : Circle ⧸ H) : Circle ⧸ c.isotropy j)⟩

omit [Finite G] [ContinuousSMul Circle X] in
theorem continuous_circleLabel {A B : Set X} {n : ℕ} (c : GCellAttachment.{0, 0, 0} Circle A B n)
    {j : c.ι} {H : Subgroup Circle} (hj : c.isotropy j = H) : Continuous (circleLabel ρ c hj) ∧
      ∀ (g : G) q, circleLabel ρ c hj (g • q) =
        ⟨(circleLabel ρ c hj q).1, ρ g • (circleLabel ρ c hj q).2⟩ := by
  subst hj
  exact ⟨continuous_sigmaMk (σ := fun j => Circle ⧸ c.isotropy j), fun _ _ => rfl⟩

omit [ContinuousSMul Circle X] in
/-- The comparison for the labels `∐_j S¹/H_j` of the cells of an attachment with finitely many
isotropy groups. -/
theorem quasiIso_orbitComparison_circle_labels {A B : Set X} {n : ℕ}
    (c : GCellAttachment.{0, 0, 0} Circle A B n) (hfin : (range c.isotropy).Finite)
    (K : Type) [AddCommGroup K] :
    QuasiIso ((orbitComparison G K).app (CellPairs.labelsPair c ρ)) := by
  let ι := range c.isotropy
  have : Finite ι := hfin
  -- the cells with a given isotropy group, as a discrete space with trivial action
  let J (H : ι) : Type := {j : c.ι // c.isotropy j = H.1}
  let act (H : ι) : MulAction G (J H) :=
    { smul := fun _ j => j, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let Y (H : ι) : GSpacePair G := discrete (J H)
  let P (H : ι) : GSpacePair G := prodSpace (CircleOrbit ρ H.1) (Y H)
  have h1 := (excisiveClass_orbitComparison (G := G) K).sigma_of_finite P fun H => by
    obtain ⟨j, hj⟩ := H.2
    exact quasiIso_orbitComparison_discrete_prod_circleOrbit ρ (hj ▸ c.isClosed_isotropy j)
      (Y H) rfl K
  let toP : CellPairs.Labels c → Σ H, (P H).carrier := fun q => ⟨⟨_, q.1, rfl⟩, ⟨q.1, rfl⟩, q.2⟩
  have hto : Continuous toP := continuous_sigma fun j => by
    let i : ι := ⟨_, j, rfl⟩
    let y : (Y i).carrier := (⟨j, rfl⟩ : J i)
    have h2 : Continuous fun q : CircleOrbit ρ i.1 => (y, q) :=
      continuous_const.prodMk continuous_id
    exact (continuous_sigmaMk (σ := fun H => (P H).carrier) (i := i)).comp h2
  have hfrom : Continuous fun x : Σ H, (P H).carrier => circleLabel ρ c x.2.1.2 x.2.2 :=
    continuous_sigma fun H => continuous_prod_of_discrete_left.2 fun j =>
      (continuous_circleLabel ρ c j.2).1
  refine quasiIso_orbitComparison_of_retract K (Q := (absSpace G).obj (sigma P))
    ⟨⟨fun q => toP q.1, hto.comp continuous_subtype_val⟩, fun _ _ => rfl, fun h => h.elim⟩
    ⟨⟨fun x => ⟨circleLabel ρ c x.2.1.2 x.2.2, trivial⟩, hfrom.subtype_mk _⟩, fun g x => Subtype.ext
      ((continuous_circleLabel ρ c x.2.1.2).2 g x.2.2), fun h => h.elim⟩ (hom_ext fun _ => rfl) h1

variable {C D : Set X} (L : RelGCWComplex Circle C D)

/-- A relative `S¹`-complex `(X, A)` as a pair of `G`-spaces, for a homomorphism `G → S¹`. -/
def circlePair : GSpacePair G :=
  letI : MulAction G X := MulAction.compHom X ρ
  haveI : ContinuousConstSMul G X :=
    ⟨fun g => (continuous_const_smul (ρ g) : Continuous fun x : X => ρ g • x)⟩
  ofSets C D (fun g _ hx => L.smul_mem (ρ g) hx) fun g _ hx => L.smul_mem_base (ρ g) hx

/-- The skeleta of a relative `S¹`-complex as pairs of `G`-spaces. -/
def circleSkeletonPair (N : ℕ) : GSpacePair G :=
  letI : MulAction G X := MulAction.compHom X ρ
  haveI : ContinuousConstSMul G X :=
    ⟨fun g => (continuous_const_smul (ρ g) : Continuous fun x : X => ρ g • x)⟩
  ofSets (L.skeletonLT N) D (fun g _ hx => L.smul_mem_skeletonLT (ρ g) hx)
    fun g _ hx => L.smul_mem_base (ρ g) hx

/-- The inclusion of a skeleton. -/
def circleSkeletonIncl (N : ℕ) : circleSkeletonPair ρ L N ⟶ circlePair ρ L :=
  letI : MulAction G X := MulAction.compHom X ρ
  haveI : ContinuousConstSMul G X :=
    ⟨fun g => (continuous_const_smul (ρ g) : Continuous fun x : X => ρ g • x)⟩
  ofSetsMap (Set.inclusion (L.skeletonLT_subset N)) (continuous_inclusion _) (fun _ _ => rfl)
    fun _ hx => hx

/-- **The comparison for relative `S¹`-complexes of finite orbit type** and a finite group acting
through a homomorphism to the circle. -/
theorem quasiIso_orbitComparison_circle
    (hfin : (range fun p : Σ n, L.cell n => L.isotropy p.1 p.2).Finite)
    (K : Type) [AddCommGroup K] : QuasiIso ((orbitComparison G K).app (circlePair ρ L)) := by
  let _ : MulAction G X := MulAction.compHom X ρ
  have _ : ContinuousConstSMul G X :=
    ⟨fun g => (continuous_const_smul (ρ g) : Continuous fun x : X => ρ g • x)⟩
  refine quasiIso_orbitComparison_of_exhaustion K (circleSkeletonIncl ρ L)
    (fun N => Topology.IsEmbedding.inclusion (L.skeletonLT_subset N)) (fun _ _ h => h)
    (fun S hS => ?_) fun N => ?_
  · obtain ⟨N₀, hN₀⟩ := L.exists_subset_skeletonLT (S := Subtype.val '' S)
      (hS.image continuous_subtype_val) (by rintro _ ⟨z, _, rfl⟩; exact z.2)
    exact ⟨N₀, fun N hN x hx => ⟨⟨x.1, hN₀ N hN ⟨x, hx, rfl⟩⟩, rfl⟩⟩
  · exact (excisiveClass_orbitComparison K).skeletonLT ρ (fun _ _ => rfl) L N _ _ fun n _ =>
      quasiIso_orbitComparison_circle_labels ρ (L.cells n)
        (hfin.subset (by rintro _ ⟨j, rfl⟩; exact ⟨⟨n, j⟩, rfl⟩)) K

variable {R : Type} [CommRing R] {M : ModuleCat.{0} R} {n : ℕ}

omit [Finite G] in
/-- **The elements of the circle act trivially on `H^n(X, A; M)`**: their translations are homotopic
to the identity. -/
theorem singularCohomologyMap_translation_circle (g : G)
    (x : (circlePair ρ L).toTopPair.singularCohomology (ModuleCat.of R R) R M n) :
    TopPair.singularCohomologyMap ((circlePair ρ L).translation g) n x = x := by
  let P := circlePair ρ L
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (ρ g)
  let γ : C(unitInterval, Circle) := ⟨fun t => Circle.exp ((1 - (t : ℝ)) * θ), by fun_prop⟩
  let F : C(unitInterval × P.carrier, P.carrier) :=
    ⟨fun p => ⟨γ p.1 • p.2.1, L.smul_mem _ p.2.2⟩, continuous_induced_rng.2
      ((γ.continuous.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))⟩
  let F' : C(unitInterval × P.sub, P.sub) :=
    ⟨fun p => ⟨F (p.1, p.2.1), L.smul_mem_base (γ p.1) p.2.2⟩, continuous_induced_rng.2
      (F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  have h0 (x : P.carrier) : F (0, x) = g • x := Subtype.ext (by
    change Circle.exp ((1 - (0 : ℝ)) * θ) • x.1 = ρ g • x.1
    rw [sub_zero, one_mul, hθ])
  have h1 (x : P.carrier) : F (1, x) = x := Subtype.ext (by
    change Circle.exp ((1 - (1 : ℝ)) * θ) • x.1 = x.1
    rw [sub_self, zero_mul, Circle.exp_zero, one_smul])
  let H : TopPair.Homotopy (P.translation g) (𝟙 P.toTopPair) :=
    ⟨⟨F, h0, h1⟩, ⟨F', fun x => Subtype.ext (h0 x.1), fun x => Subtype.ext (h1 x.1)⟩, by
      ext x
      rfl⟩
  have h2 := ConcreteCategory.congr_hom
    (H.congr_singularCohomologyMap (ModuleCat.of R R) R M n) x
  rw [TopPair.singularCohomologyMap_id] at h2
  exact h2

/-- **The cohomology of `S¹`-complexes and of their orbit spaces under finite groups** (tom Dieck,
*Transformation Groups*, p. 167): let `(X, A)` be a relative `S¹`-complex of finite orbit type, let
`G` be a finite group acting through a homomorphism `G → S¹`, and let `|G|` be invertible in `R`.
Then `H^n(X/G, A/G; M) → H^n(X, A; M)` is an isomorphism for all `R`-modules `M`. -/
theorem bijective_toOrbitPair_circle
    (hfin : (range fun p : Σ n, L.cell n => L.isotropy p.1 p.2).Finite)
    (hM : Function.Bijective fun m : M => Nat.card G • m) :
    Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (circlePair ρ L).toOrbitPair n) := by
  have h := quasiIso_orbitComparison_circle ρ L hfin IntLift
  exact ⟨injective_toOrbitPair h hM, fun x => (mem_range_toOrbitPair_iff h hM x).2 fun g =>
    singularCohomologyMap_translation_circle ρ L g x⟩

end Complexes

end TopComb
