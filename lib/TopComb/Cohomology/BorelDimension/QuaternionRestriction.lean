module

public import TopComb.Cohomology.QuaternionSphereAction
public import TopComb.Cohomology.QuaternionCenter
public import TopComb.Cohomology.PeriodicExtensions.CyclicScalars
public import TopComb.Index.FadellHusseini.Linear
public import TopComb.Volovikov.FieldAcyclic

/-!
# Restriction of the cohomology of quaternion groups to the center

Let `G` be a generalized quaternion group and `C` its subgroup of order two. The restriction
`H^a(BG; 𝔽₂) → H^a(BC; 𝔽₂)` is zero unless `a` is divisible by four. The proof compares the
operators of the four-periodic resolution for the quaternion group of order eight with the operators
of the resolution for `C` on the contractible space `EG`; no computation of `H*(BG; 𝔽₂)` is used.

* `TopComb.QuaternionAction.transgresses_zero_of_contractible`;
* `TopComb.QuaternionAction.restrict_center_eq_zero`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler
open FadellHusseini (pb_classifyingSpaceMap_comp)

section Contractible

variable {X : Type} [TopologicalSpace X] [ContractibleSpace X] {i : ℕ}

theorem negligible_of_contractible {x : Co X i} (hx : dC x = 0) : negligible i x := by
  cases i with
  | zero =>
    let z := (cochains 2 (TopCat.of X)).moduleCatCyclesMk x 1 (by simp) hx
    have he : (cochains 2 (TopCat.of X)).iCycles 0 z = x :=
      HomologicalComplex.iCycles_moduleCatCyclesMk ..
    have h1 := (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one (ZMod 2)
      (TopCat.of X)).1 inferInstance
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _
      (Volovikov.singularCohomologyZeroOne_ne_zero (F := ZMod 2) (X := TopCat.of X)
        (Classical.arbitrary X))).1 h1 ((cochains 2 (TopCat.of X)).homologyπ 0 z)
    rw [← he, negligible_iff, reducedClass, LinearMap.comp_apply, reduce, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine Eq.subst (motive := fun y ↦ y ∈ constants 2 X 0) hc ?_
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | succ i => exact PeriodicExtensions.primitive_contractible (E := TopCat.of X) x hx

variable [MulAction Q X] [ContinuousConstSMul Q X]

omit [ContractibleSpace X] in
theorem act_constant {x : Co X 0} (h : negligible 0 x) (g : Q) : actQ g x = x := by
  obtain ⟨c, rfl⟩ := h
  unfold actQ
  exact (map_smul (pullC _ 0) c _).trans (congrArg (c • ·) (pbC_one _))

omit [ContractibleSpace X] in
theorem restrict_constant (s : Column) (hs : s ≠ .a) (v : Co X 0 × Co X 0) (hv : Both v) :
    restrictQ s v = 0 := by
  cases s with
  | a => contradiction
  | b => rw [restrictQ, step, act_constant hv.1, twice]
  | c =>
    rw [restrictQ, step, step, act_constant hv.1, act_constant hv.2, twice, twice, act_zero,
      add_zero]
  | d => rw [restrictQ, act_constant hv.1, twice]

variable [MulAction (Cg 2) X] [ContinuousConstSMul (Cg 2) X]
  (hz : ∀ x : X, generator • x = qz • x)

include hz in
/-- On a contractible space the operators of the resolution for the center, applied to the
restriction of a cocycle for the quaternion group, end in zero unless the degree is divisible by
four. -/
theorem transgresses_zero_of_contractible (s : Column) (hgap : ¬ 4 ∣ s.index + (i + 1)) (a : Bool)
    (v : Co X i × Co X i) (hd : vertical (horizontal s v) = 0) :
    transgresses a i (restrictQ s v) 0 := by
  have hb {j : ℕ} {u : Co X j × Co X j} (hu : vertical u = 0) : Both u :=
    ⟨negligible_of_contractible (congrArg Prod.fst hu),
      negligible_of_contractible (congrArg Prod.snd hu)⟩
  induction i generalizing s a with
  | zero =>
    have hmod := s.index_next
    rw [Nat.ModEq] at hmod
    have hs : s.next ≠ .a := by
      intro he
      rw [he, Column.index] at hmod
      omega
    rw [transgresses, cyclic_eq_diff, diff_eq_step hz, ← (operator_identities s v).2]
    exact restrict_constant s.next hs _ (hb hd)
  | succ i ih =>
    obtain ⟨w, hw⟩ := exists_next _ (hb hd)
    have hmod := s.index_next
    rw [Nat.ModEq] at hmod
    refine ⟨restrictQ s.next w, ?_, ih s.next (by omega) (!a) w ?_⟩
    · rw [cyclic_eq_diff, diff_eq_step hz, vertical_restrict, hw, (operator_identities s v).2]
    · rw [vertical_horizontal, hw, (operator_identities s v).1]

end Contractible

/-! ### Restriction to the center -/

/-- The inclusion of the center of the quaternion group of order eight. -/
def centerQ : Cg 2 →* Q := MonoidHom.mk' (fun a ↦ if a = 1 then 1 else qz) (by decide)

theorem centerQ_generator : centerQ generator = qz := by decide

theorem centerQ_injective : Function.Injective centerQ := by decide

/-- The restriction from the quaternion group of order eight to its center is zero in the degrees
not divisible by four. -/
theorem restrict_centerQ_eq_zero {a : ℕ} (ha : ¬ 4 ∣ a)
    (x : H 2 (TopCat.of (classifyingSpace Q)) a) :
    TopCat.singularCohomologyMap (TopCat.ofHom centerQ.classifyingSpaceMap) a x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  let T := universalGSpace Q
  let _ : MulAction (Cg 2) T := MulAction.compHom T centerQ
  have : ContinuousConstSMul (Cg 2) T := ⟨fun g ↦ continuous_const_smul (centerQ g)⟩
  have hz (y : T) : generator • y = qz • y := congrArg (· • y) centerQ_generator
  let B := MulAction.orbitRel.Quotient (Cg 2) T
  let q : TopCat.of T ⟶ TopCat.of B := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hq : IsQuotientCoveringMap q (Cg 2) := by
    have h := isQuotientCoveringMap_classifyingSpaceProj Q
    refine isQuotientCoveringMap_quotientMk_of_smul_disjoint fun e ↦ ?_
    obtain ⟨U, hU, hd⟩ := h.disjoint e
    exact ⟨U, hU, fun k hk ↦ centerQ_injective ((hd (centerQ k) hk).trans (map_one _).symm)⟩
  let r : TopCat.of B ⟶ TopCat.of (classifyingSpace Q) := TopCat.ofHom
    ⟨Quotient.lift (classifyingSpaceProj Q) (by
      rintro y _ ⟨g, rfl⟩
      exact classifyingSpaceProj_smul _ _), (continuous_classifyingSpaceProj Q).quotient_lift _⟩
  let j : TopCat.of (classifyingSpace (Cg 2)) ⟶ TopCat.of B := TopCat.ofHom
    (classifyingSpaceLift ((⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(T, B)).comp
      centerQ.universalGSpaceMap) fun g y ↦ Quotient.sound
        ⟨g, (centerQ.universalGSpaceMap_smul g y).symm⟩)
  have hj : j ≫ r = TopCat.ofHom centerQ.classifyingSpaceMap := by
    refine TopCat.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj (Cg 2)).surjective y
    refine Eq.trans ?_ (centerQ.classifyingSpaceMap_proj y).symm
    exact congrArg r (classifyingSpaceLift_apply _ _ y)
  suffices h : TopCat.singularCohomologyMap r (n + 1) x = 0 by
    rw [← hj, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ h).trans (map_zero _)
  obtain ⟨z, rfl⟩ := (cochains 2 _).moduleCat_homologyπ_surjective (n + 1) x
  let z' := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap r) (n + 1) z
  have hz' : (cochains 2 (TopCat.of B)).iCycles (n + 1) z' =
      pbC r ((cochains 2 (TopCat.of (classifyingSpace Q))).iCycles (n + 1) z) := by
    unfold z'
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have hc : (cochains 2 (TopCat.of B)).homologyπ (n + 1) z' =
      TopCat.singularCohomologyMap r (n + 1) ((cochains 2 _).homologyπ (n + 1) z) := by
    unfold z'
    change _ = TopCat.singularCohomologyMap r (n + 1)
      ((cochains 2 (TopCat.of (classifyingSpace Q))).homologyπ (n + 1) z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  refine hc.symm.trans ?_
  let v : Cc 2 (TopCat.of (classifyingSpace Q)) (n + 1) := (cochains 2 _).iCycles (n + 1) z
  have hv : dC v = 0 := (cochains 2 _).moduleCat_d_iCycles_apply _ (n + 2) z
  have hV : dC (pbC q (pbC r v)) = 0 := by
    rw [← pbC_dC, ← pbC_dC, hv, pbC_zero, pbC_zero]
  obtain ⟨w, hw⟩ := PeriodicExtensions.primitive_contractible (E := TopCat.of T) _ hV
  obtain ⟨σ, hσ⟩ := PeriodicExtensions.exists_normC_eq_one hq
  refine class_zero_of_transgresses_zero hq hσ z' w (hw.trans (congrArg (pbC q) hz'.symm)) ?_
  have hstep (g : Q) : dC (step g w) = 0 := by
    have h : TopCat.ofHom (⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩ : C(T, T)) ≫ q ≫ r = q ≫ r :=
      TopCat.ext fun y ↦ classifyingSpaceProj_smul _ _
    rw [step, dC_add, ← act_d, hw, actQ, pbC_comp, pbC_comp, h, twice]
  exact transgresses_zero_of_contractible hz .a (by simpa [Column.index] using ha) true (w, 0)
    (Prod.ext (hstep qi) (hstep qj))

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

/-- **Restriction to the center**: for a generalized quaternion group `G` and its subgroup `C` of
order two `H^a(BG; 𝔽₂) → H^a(BC; 𝔽₂)` is zero unless `a` is divisible by four. -/
theorem restrict_center_eq_zero {a : ℕ} (ha : ¬ 4 ∣ a)
    (x : H 2 (TopCat.of (classifyingSpace G)) a) :
    TopCat.singularCohomologyMap (TopCat.ofHom (centralHom e).classifyingSpaceMap) a x = 0 := by
  obtain ⟨f, _, hf⟩ := order_eight_subgroup e (centralElement_spec e).1 (centralElement_spec e).2
  have h : centralHom e = f.comp centerQ := by
    refine MonoidHom.ext fun a ↦ ?_
    rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) a with rfl | rfl
    · rw [map_one, map_one]
    · rw [centralHom_generator, MonoidHom.comp_apply, centerQ_generator, hf]
  rw [h]
  exact (pb_classifyingSpaceMap_comp f centerQ a x).trans (restrict_centerQ_eq_zero ha _)

end TopComb.QuaternionAction
