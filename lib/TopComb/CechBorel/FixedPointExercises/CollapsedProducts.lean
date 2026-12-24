module

public import TopComb.Cech.DiskProduct
public import TopComb.CechBorel.DualityModels
public import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology
public import Mathlib.Topology.UrysohnsLemma

/-!
# Products with a parameter space, collapsed over the zeros of a function

Let `Z` be a compact Hausdorff space, `B` a compact Hausdorff space and `ρ : B → ℝ` continuous. The
space `CollapsedProduct Z ρ` is the quotient of `Z × B` in which `Z × {b}` is a single point for
every zero `b` of `ρ`. It is realized as the image of `Z × B` under `(z, b) ↦ (b, ρ(b) · δ_z)`,
where `δ_z` is the evaluation of continuous functions at `z`.

For `B = [-1, 1]` and `ρ(t) = 1 - |t|` this is the suspension of `Z`, and for the unit disk `B = D²`
of `ℂ` and `ρ(w) = 1 - |w|` it is the join `S¹ * Z`.

* `CollapsedProduct.mk_eq_mk_iff`: the equivalence relation.
* `CollapsedProduct.cohomologyEquiv`: if `B` is contractible, then
  `Ȟⁿ(CollapsedProduct Z ρ; M) ≅ Ȟⁿ(Z × B, {ρ = 0} ∪ {z₀} × B; M)` for `n ≥ 1`.
* `CollapsedProduct.suspension_cohomology`, `CollapsedProduct.join_cohomology`: the cohomology of
  the suspension and of the join `S¹ * Z` in terms of the cohomology of `Z`, for connected `Z`.
* `CollapsedProduct.nonempty_fixedPoints_homeomorph`: let a group act on `B` such that `ρ` is
  invariant and `b₀` is the only fixed point. If `ρ(b₀) ≠ 0`, then `Z` is the fixed set of the
  induced action.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction Set Topology

universe u v

namespace TopComb.Cech

section Retracts

variable {X : Type u} [TopologicalSpace X] [T2Space X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Contractible spaces** have no Čech cohomology in positive degrees. -/
theorem subsingleton_cohomology_of_contractibleSpace [ParacompactSpace X] [ContractibleSpace X]
    (n : ℕ) : Subsingleton (cohomology PUnit.{1} X ∅ M (n + 1)) := by
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point.{u, v} M n)
  exact (cohomologyIsoOfHomotopyEquiv .rel M (n + 1)
    (ContractibleSpace.hequiv X PUnit.{u + 1}).some).toLinearEquiv.symm.toEquiv.subsingleton

omit [T2Space X] in
/-- The restriction to a retract is onto. -/
theorem surjective_cohomologyRestriction_of_retract {S : Set X} {r : X → S} (hr : Continuous r)
    (hrS : ∀ x : S, r x = x) (n : ℕ) :
    Function.Surjective (cohomologyRestriction S M n).hom := by
  intro y
  have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) (A := ∅) (B := ∅)
    (C := ∅) (continuous_subtype_val (p := (· ∈ S))) (fun _ _ => rfl) hr (fun _ _ => rfl)
    (hr.comp continuous_subtype_val) (fun _ _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _)
  rw [cohomologyMap_eq_id .rel M n _ _ (funext hrS)] at e
  exact ⟨(cohomologyMap (G := PUnit.{1}) .rel M n hr (fun _ _ => rfl) (empty_subset _)).hom y,
    (congrArg (fun φ => φ.hom y) e).symm⟩

/-- **Cohomology relative to a contractible retract**: `Ȟⁿ⁺¹(X, S; M) → Ȟⁿ⁺¹(X; M)` is
bijective. -/
theorem bijective_restrictMap_of_retract {S : Set X} (hS : IsClosed S) [ParacompactSpace S]
    [ContractibleSpace S] {r : X → S} (hr : Continuous r) (hrS : ∀ x : S, r x = x) (n : ℕ) :
    Function.Bijective
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M (n + 1)).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_closedPair₃ S M n hS y).1 hy
    obtain ⟨x, rfl⟩ := surjective_cohomologyRestriction_of_retract M hr hrS n w
    exact (exact_closedPair₂ S M n hS _).2 ⟨x, rfl⟩
  · have := subsingleton_cohomology_of_contractibleSpace (X := S) M n
    exact (exact_closedPair₁ S M (n + 1) hS z).1 (Subsingleton.elim _ _)

end Retracts

variable (Z : Type u) [TopologicalSpace Z] {B : Type} [TopologicalSpace B] (ρ : C(B, ℝ))

/-- The map `(z, b) ↦ (b, ρ(b) · δ_z)`. -/
def collapseMap (p : Z × B) : B × (C(Z, ℝ) → ℝ) := (p.2, fun f => ρ p.2 * f p.1)

theorem continuous_collapseMap : Continuous (collapseMap Z ρ) :=
  continuous_snd.prodMk (continuous_pi fun f => (ρ.continuous.comp continuous_snd).mul
    (f.continuous.comp continuous_fst))

/-- **The quotient of `Z × B` in which `Z × {b}` is a point for every zero `b` of `ρ`**, as a
subspace of `B × ℝ^{C(Z, ℝ)}`. -/
def CollapsedProduct : Type u := range (collapseMap Z ρ)

namespace CollapsedProduct

variable {Z}

instance : TopologicalSpace (CollapsedProduct Z ρ) :=
  inferInstanceAs (TopologicalSpace (range (collapseMap Z ρ)))

instance [T2Space B] : T2Space (CollapsedProduct Z ρ) :=
  inferInstanceAs (T2Space (range (collapseMap Z ρ)))

instance [CompactSpace Z] [CompactSpace B] : CompactSpace (CollapsedProduct Z ρ) :=
  isCompact_iff_compactSpace.1 (isCompact_range (continuous_collapseMap Z ρ))

/-- The projection `Z × B → CollapsedProduct Z ρ`. -/
def mk (p : Z × B) : CollapsedProduct Z ρ := ⟨collapseMap Z ρ p, p, rfl⟩

theorem continuous_mk : Continuous (mk (Z := Z) ρ) := (continuous_collapseMap Z ρ).subtype_mk _

theorem surjective_mk : Function.Surjective (mk (Z := Z) ρ) := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

/-- The projection to the parameter space. -/
def proj (x : CollapsedProduct Z ρ) : B := x.1.1

theorem continuous_proj : Continuous (proj (Z := Z) ρ) :=
  continuous_fst.comp continuous_subtype_val

theorem proj_mk (p : Z × B) : proj ρ (mk ρ p) = p.2 := rfl

variable [CompactSpace Z] [T2Space Z]

/-- **The equivalence relation**: `(z, b)` and `(z', b')` have the same image if and only if
`b = b'` and either `ρ(b) = 0` or `z = z'`. -/
theorem mk_eq_mk_iff {p q : Z × B} :
    mk ρ p = mk ρ q ↔ p.2 = q.2 ∧ (ρ p.2 = 0 ∨ p.1 = q.1) := by
  obtain ⟨z, b⟩ := p
  obtain ⟨z', b'⟩ := q
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    obtain rfl : b = b' := h1
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
    by_contra hz
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := z))
      (isClosed_singleton (x := z')) (disjoint_singleton.2 hz)
    have h3 := mul_left_cancel₀ h0 (congrFun h2 f)
    rw [hf0 rfl, hf1 rfl] at h3
    exact zero_ne_one h3
  · rintro ⟨h1, h2⟩
    obtain rfl : b = b' := h1
    refine Subtype.ext (Prod.ext rfl (funext fun f => ?_))
    rcases h2 with h2 | h2
    · change ρ b * _ = ρ b * _
      rw [show ρ b = 0 from h2, zero_mul, zero_mul]
    · rw [show z = z' from h2]

variable [CompactSpace B] [T2Space B]

omit [T2Space Z] in
theorem isClosedMap_mk : IsClosedMap (mk (Z := Z) ρ) := (continuous_mk ρ).isClosedMap

section Cohomology

variable (z₀ : Z)

/-- The section `b ↦ [z₀, b]` of the projection to `B`. -/
def sectionMap (b : B) : CollapsedProduct Z ρ := mk ρ (z₀, b)

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem continuous_sectionMap : Continuous (sectionMap ρ z₀) :=
  (continuous_mk ρ).comp (continuous_const.prodMk continuous_id)

omit [T2Space Z] [CompactSpace Z] in
theorem isClosed_range_sectionMap : IsClosed (range (sectionMap ρ z₀)) :=
  (isCompact_range (continuous_sectionMap ρ z₀)).isClosed

omit [CompactSpace B] [T2Space B] in
theorem mk_preimage_range_sectionMap :
    mk ρ ⁻¹' range (sectionMap ρ z₀) = {p : Z × B | ρ p.2 = 0} ∪ Prod.fst ⁻¹' {z₀} := by
  ext p
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨h1, h2⟩ := (mk_eq_mk_iff ρ).1 hb
    obtain rfl : b = p.2 := h1
    exact h2.imp id Eq.symm
  · exact fun h => ⟨p.2, (mk_eq_mk_iff ρ).2 ⟨rfl, h.imp id Eq.symm⟩⟩

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **Strong excision**: `Ȟⁿ(CollapsedProduct Z ρ, B; M) ≅ Ȟⁿ(Z × B, {ρ = 0} ∪ {z₀} × B; M)`, where
`B` is embedded by the section `b ↦ [z₀, b]`. -/
def relEquiv (n : ℕ) :
    cohomology PUnit.{1} (CollapsedProduct Z ρ) (range (sectionMap ρ z₀)) M n ≃ₗ[R]
      cohomology PUnit.{1} (Z × B) ({p : Z × B | ρ p.2 = 0} ∪ Prod.fst ⁻¹' {z₀}) M n :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_of_isClosedMap M n (continuous_mk ρ)
    (isClosedMap_mk ρ) (surjective_mk ρ) (mk_preimage_range_sectionMap ρ z₀)
    (fun p hp q _ h => by
      obtain ⟨h1, h2⟩ := (mk_eq_mk_iff ρ).1 h
      exact Prod.ext (h2.resolve_left fun h0 => hp (Or.inl h0)) h1))

variable [ContractibleSpace B]

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] [ContractibleSpace B] in
theorem proj_sectionMap (b : B) : proj ρ (sectionMap ρ z₀ b) = b := rfl

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem contractibleSpace_range_sectionMap : ContractibleSpace (range (sectionMap ρ z₀)) :=
  (show range (sectionMap ρ z₀) ≃ₜ B from
    { toFun := fun x => proj ρ x.1
      invFun := fun b => ⟨sectionMap ρ z₀ b, b, rfl⟩
      left_inv := by
        rintro ⟨_, b, rfl⟩
        rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_proj ρ).comp continuous_subtype_val
      continuous_invFun := (continuous_sectionMap ρ z₀).subtype_mk _ }).contractibleSpace

/-- **The cohomology of a collapsed product in positive degrees**: if `B` is contractible, then
`Ȟⁿ⁺¹(CollapsedProduct Z ρ; M) ≅ Ȟⁿ⁺¹(Z × B, {ρ = 0} ∪ {z₀} × B; M)`. -/
def cohomologyEquiv (n : ℕ) :
    cohomology PUnit.{1} (CollapsedProduct Z ρ) ∅ M (n + 1) ≃ₗ[R]
      cohomology PUnit.{1} (Z × B) ({p : Z × B | ρ p.2 = 0} ∪ Prod.fst ⁻¹' {z₀}) M (n + 1) :=
  have := contractibleSpace_range_sectionMap ρ z₀
  have := (isClosed_range_sectionMap ρ z₀).isClosedEmbedding_subtypeVal.paracompactSpace
  (LinearEquiv.ofBijective _ (bijective_restrictMap_of_retract M
    (isClosed_range_sectionMap ρ z₀) (r := fun x => ⟨sectionMap ρ z₀ (proj ρ x), _, rfl⟩)
    (((continuous_sectionMap ρ z₀).comp (continuous_proj ρ)).subtype_mk _) (by
      rintro ⟨_, b, rfl⟩
      rfl) n)).symm.trans (relEquiv ρ z₀ M (n + 1))

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem connectedSpace [ConnectedSpace Z] : ConnectedSpace (CollapsedProduct Z ρ) :=
  (surjective_mk ρ).connectedSpace (continuous_mk ρ)

end Cohomology

section Action

variable {G : Type*} [Group G] [MulAction G B] (hρ : ∀ (g : G) (b : B), ρ (g • b) = ρ b)

/-- **The action on a collapsed product** given by an action on the parameter space for which `ρ` is
invariant: `g • [z, b] = [z, g • b]`. -/
@[reducible] def mulAction : MulAction G (CollapsedProduct Z ρ) where
  smul g x := ⟨(g • x.1.1, x.1.2), by
    obtain ⟨p, hp⟩ := x.2
    exact ⟨(p.1, g • p.2), Prod.ext (congrArg (g • ·) (congrArg Prod.fst hp))
      ((funext fun f : C(Z, ℝ) => congrArg (· * f p.1) (hρ g p.2)).trans (congrArg Prod.snd hp))⟩⟩
  one_smul x := Subtype.ext (Prod.ext (one_smul G x.1.1) rfl)
  mul_smul g h x := Subtype.ext (Prod.ext (mul_smul g h x.1.1) rfl)

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem proj_smul (g : G) (x : CollapsedProduct Z ρ) :
    letI := mulAction (Z := Z) ρ hρ
    proj ρ (g • x) = g • proj ρ x := rfl

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem smul_eq_iff (g : G) (x : CollapsedProduct Z ρ) :
    letI := mulAction (Z := Z) ρ hρ
    g • x = x ↔ g • proj ρ x = proj ρ x :=
  ⟨fun h => congrArg (proj ρ) h, fun h => Subtype.ext (Prod.ext h rfl)⟩

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem continuousSMul [TopologicalSpace G] [ContinuousSMul G B] :
    letI := mulAction (Z := Z) ρ hρ
    ContinuousSMul G (CollapsedProduct Z ρ) :=
  letI := mulAction (Z := Z) ρ hρ
  ⟨((continuous_fst.smul ((continuous_proj ρ).comp continuous_snd)).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

omit [CompactSpace Z] [T2Space Z] [CompactSpace B] [T2Space B] in
theorem continuousConstSMul [ContinuousConstSMul G B] :
    letI := mulAction (Z := Z) ρ hρ
    ContinuousConstSMul G (CollapsedProduct Z ρ) :=
  letI := mulAction (Z := Z) ρ hρ
  ⟨fun g => (((continuous_proj ρ).const_smul g).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

omit [CompactSpace B] in
/-- **The fixed set of the induced action**: if `b₀` is the only fixed point in `B` and `ρ(b₀) ≠ 0`,
then the fixed set of `CollapsedProduct Z ρ` is `Z`. -/
theorem nonempty_fixedPoints_homeomorph {b₀ : B} (hb : ρ b₀ ≠ 0)
    (hfix : fixedPoints G B = {b₀}) :
    letI := mulAction (Z := Z) ρ hρ
    Nonempty (fixedPoints G (CollapsedProduct Z ρ) ≃ₜ Z) := by
  let := mulAction (Z := Z) ρ hρ
  have h1 : ∀ x : CollapsedProduct Z ρ, x ∈ fixedPoints G (CollapsedProduct Z ρ) ↔
      proj ρ x = b₀ := fun x => by
    rw [← mem_singleton_iff, ← hfix, mem_fixedPoints, mem_fixedPoints]
    exact forall_congr' fun g => smul_eq_iff ρ hρ g x
  let f : Z → fixedPoints G (CollapsedProduct Z ρ) := fun z => ⟨mk ρ (z, b₀), (h1 _).2 rfl⟩
  have hf : Continuous f :=
    ((continuous_mk ρ).comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hinj : Function.Injective f := fun z z' h =>
    ((mk_eq_mk_iff ρ).1 (congrArg Subtype.val h)).2.resolve_left hb
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨z, b⟩, rfl⟩ := surjective_mk ρ x
    obtain rfl : b = b₀ := (h1 _).1 hx
    exact ⟨z, rfl⟩
  exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

end Action

section Examples

variable [ConnectedSpace Z] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The function `1 - |t|` on `[-1, 1]`. -/
def segGap : C(Seg, ℝ) := ⟨fun t => 1 - |(t : ℝ)|, by fun_prop⟩

/-- The function `1 - |w|` on the unit disk of `ℂ`. -/
def diskGap : C(Disk, ℝ) := ⟨fun w => 1 - ‖(w : ℂ)‖, by fun_prop⟩

omit [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] in
theorem segGap_rel (z₀ : Z) :
    {p : Z × Seg | segGap p.2 = 0} ∪ Prod.fst ⁻¹' {z₀} = segRel {z₀} :=
  Set.ext fun _ => or_congr (sub_eq_zero.trans eq_comm) Iff.rfl

omit [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] in
theorem diskGap_rel (z₀ : Z) :
    {p : Z × Disk | diskGap p.2 = 0} ∪ Prod.fst ⁻¹' {z₀} = diskRel {z₀} :=
  Set.ext fun _ => or_congr (sub_eq_zero.trans eq_comm) Iff.rfl

instance : ContractibleSpace Seg :=
  (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

instance : ContractibleSpace Disk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

/-- **The cohomology of the suspension** of a connected compact Hausdorff space `Z`:
`Ȟ⁰(ΣZ; M) ≅ M`, `Ȟ¹(ΣZ; M) = 0` and `Ȟⁿ⁺²(ΣZ; M) ≅ Ȟⁿ⁺¹(Z; M)`. -/
theorem suspension_cohomology :
    Nonempty (cohomology PUnit.{1} (CollapsedProduct Z segGap) ∅ M 0 ≃ₗ[R] M) ∧
      Subsingleton (cohomology PUnit.{1} (CollapsedProduct Z segGap) ∅ M 1) ∧
        ∀ n, Nonempty (cohomology PUnit.{1} (CollapsedProduct Z segGap) ∅ M (n + 2) ≃ₗ[R]
          cohomology PUnit.{1} Z ∅ M (n + 1)) := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have := connectedSpace (Z := Z) segGap
  have e : ∀ n, Nonempty (cohomology PUnit.{1} (CollapsedProduct Z segGap) ∅ M (n + 1) ≃ₗ[R]
      cohomology PUnit.{1} Z {z₀} M n) := fun n => by
    have e := cohomologyEquiv (Z := Z) segGap z₀ M n
    rw [segGap_rel] at e
    exact ⟨e.trans (segSuspensionEquiv isClosed_singleton M n).symm⟩
  refine ⟨nonempty_cohomology_zero_equiv M, ?_, fun n => ⟨(e (n + 1)).some.trans
    (LinearEquiv.ofBijective _ (bijective_restrictMap_singleton M z₀ n))⟩⟩
  have := subsingleton_cohomology_zero_of_preconnected (singleton_nonempty z₀) M
  exact (e 0).some.toEquiv.subsingleton

/-- **The cohomology of the join `S¹ * Z`** with a connected compact Hausdorff space `Z`:
`Ȟ⁰(S¹ * Z; M) ≅ M`, `Ȟ¹(S¹ * Z; M) = Ȟ²(S¹ * Z; M) = 0` and
`Ȟⁿ⁺³(S¹ * Z; M) ≅ Ȟⁿ⁺¹(Z; M)`. -/
theorem join_cohomology :
    Nonempty (cohomology PUnit.{1} (CollapsedProduct Z diskGap) ∅ M 0 ≃ₗ[R] M) ∧
      Subsingleton (cohomology PUnit.{1} (CollapsedProduct Z diskGap) ∅ M 1) ∧
        Subsingleton (cohomology PUnit.{1} (CollapsedProduct Z diskGap) ∅ M 2) ∧
          ∀ n, Nonempty (cohomology PUnit.{1} (CollapsedProduct Z diskGap) ∅ M (n + 3) ≃ₗ[R]
            cohomology PUnit.{1} Z ∅ M (n + 1)) := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have := connectedSpace (Z := Z) diskGap
  have e : ∀ n, Nonempty (cohomology PUnit.{1} (CollapsedProduct Z diskGap) ∅ M (n + 1) ≃ₗ[R]
      cohomology PUnit.{1} (Z × Disk) (diskRel {z₀}) M (n + 1)) := fun n => by
    have e := cohomologyEquiv (Z := Z) diskGap z₀ M n
    rw [diskGap_rel] at e
    exact ⟨e⟩
  refine ⟨nonempty_cohomology_zero_equiv M, ?_, ?_, fun n => ⟨((e (n + 2)).some.trans
    (diskEquiv isClosed_singleton M (n + 1)).symm).trans
      (LinearEquiv.ofBijective _ (bijective_restrictMap_singleton M z₀ n))⟩⟩
  · have := subsingleton_cohomology_disk_one (isClosed_singleton (x := z₀)) M
    exact (e 0).some.toEquiv.subsingleton
  · have := subsingleton_cohomology_zero_of_preconnected (singleton_nonempty z₀) M
    exact ((e 1).some.trans (diskEquiv isClosed_singleton M 0).symm).toEquiv.subsingleton

end Examples

end CollapsedProduct

end TopComb.Cech
