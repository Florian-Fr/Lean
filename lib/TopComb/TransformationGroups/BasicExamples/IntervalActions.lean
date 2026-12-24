module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightNhds
public import TopComb.TransformationGroups.MappingSpaces

/-!
# Compact groups of homeomorphisms of an interval

* `smul_eq_of_strictMono_smul`: a compact group which acts on an ordered space by strictly
  increasing maps acts trivially;
* `subsingleton_of_faithfulSMul_Ico`: a compact group acting effectively on `[0, 1)` is trivial;
* `subsingleton_or_exists_reflection`: an effective action of a compact group `G ≠ {e}` on `[0, 1]`
  is isomorphic to the action of `ℤ/2` by `x ↦ 1 - x`;
* `connectedComponent_one_unitInterval`, `contractibleSpace_increasingHomeo`: the homeomorphisms
  of `[0, 1]` which fix `0` form the component of the identity of the homeomorphism group with
  the compact-open topology; this component is contractible, and there is exactly one other.

## References

* T. tom Dieck, *Transformation Groups*, Chapter I, (3.25), Exercises 9, 10, 11.
-/

@[expose] public section

open Set Topology MulAction unitInterval

namespace TopComb

section Increasing

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [LinearOrder X]
  [TopologicalSpace X] [ClosedIciTopology X] [MulAction G X] [ContinuousSMul G X]

/-- A compact group acting by strictly increasing maps on an ordered space acts trivially: the
largest element of each orbit is a fixed point. -/
theorem smul_eq_of_strictMono_smul (h : ∀ g : G, StrictMono fun x : X => g • x) (g : G) (x : X) :
    g • x = x := by
  have hc : IsCompact (orbit G x) := isCompact_range (by fun_prop)
  obtain ⟨m, hm, hmax⟩ := hc.exists_isGreatest (nonempty_orbit x)
  have hle : ∀ g : G, g • m ≤ m := fun g => hmax (by
    rw [← orbit_eq_iff.2 hm]
    exact mem_orbit m g)
  have hfix : ∀ g : G, g • m = m := fun g =>
    le_antisymm (hle g) (by simpa using (h g).monotone (hle g⁻¹))
  obtain ⟨k, rfl⟩ := hm
  have hx : k • x = x := by
    have h1 : k⁻¹ • k • x = k • x := hfix k⁻¹
    rw [inv_smul_smul] at h1
    exact h1.symm
  have := hfix g
  rwa [show (fun m : G => m • x) k = x from hx] at this

/-- A compact group which acts effectively on the half-open interval `[0, 1)` is trivial. -/
theorem subsingleton_of_faithfulSMul_Ico [MulAction G (Ico (0 : ℝ) 1)]
    [ContinuousSMul G (Ico (0 : ℝ) 1)] [FaithfulSMul G (Ico (0 : ℝ) 1)] : Subsingleton G := by
  have : Inhabited (Ico (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  have hmono : ∀ g : G, StrictMono fun x : Ico (0 : ℝ) 1 => g • x := fun g => by
    have hc : Continuous fun x : Ico (0 : ℝ) 1 => g • x := continuous_const_smul g
    refine (hc.strictMono_of_inj (MulAction.injective g)).resolve_right fun ha => ?_
    obtain ⟨y, hy⟩ := exists_gt (g • (⟨0, by simp⟩ : Ico (0 : ℝ) 1))
    obtain ⟨x, rfl⟩ := MulAction.surjective g y
    exact absurd (ha.lt_iff_gt.1 hy) (not_lt.2 (show (0 : ℝ) ≤ x from x.2.1))
  have h1 : ∀ g : G, g = 1 := fun g => FaithfulSMul.eq_of_smul_eq_smul fun x : Ico (0 : ℝ) 1 => by
    rw [smul_eq_of_strictMono_smul hmono, one_smul]
  exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩

end Increasing

section Homeomorphisms

/-- A continuous strictly increasing map `[0, 1] → [0, 1]` which fixes the end points, as a
homeomorphism. -/
noncomputable def homeoOfStrictMono (f : I → I) (hf : Continuous f) (hm : StrictMono f)
    (h0 : f 0 = 0) (h1 : f 1 = 1) : I ≃ₜ I :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hm.injective, fun y =>
    intermediate_value_univ 0 1 hf (by rw [h0, h1]; exact ⟨bot_le, le_top⟩)⟩) hf

@[simp]
theorem homeoOfStrictMono_apply (f : I → I) (hf : Continuous f) (hm : StrictMono f)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (x : I) : homeoOfStrictMono f hf hm h0 h1 x = f x :=
  rfl

/-- A homeomorphism of `[0, 1]` which fixes `0` is strictly increasing and fixes `1`; every other
homeomorphism is strictly decreasing and interchanges `0` and `1`. -/
theorem homeoInterval_cases (h : I ≃ₜ I) :
    (h 0 = 0 ∧ h 1 = 1 ∧ StrictMono h) ∨ (h 0 = 1 ∧ h 1 = 0 ∧ StrictAnti h) := by
  obtain ⟨x, hx⟩ := h.surjective 0
  obtain ⟨y, hy⟩ := h.surjective 1
  rcases h.continuous.strictMono_of_inj_boundedOrder' h.injective with hm | hm
  · refine .inl ⟨le_antisymm ?_ bot_le, le_antisymm le_top ?_, hm⟩
    · exact (hm.monotone (show (0 : I) ≤ x from bot_le)).trans_eq hx
    · exact hy.symm.trans_le (hm.monotone (show y ≤ (1 : I) from le_top))
  · refine .inr ⟨le_antisymm le_top ?_, le_antisymm ?_ bot_le, hm⟩
    · exact hy.symm.trans_le (hm.antitone (show (0 : I) ≤ y from bot_le))
    · exact (hm.antitone (show x ≤ (1 : I) from le_top)).trans_eq hx

end Homeomorphisms

section Reflection

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G I]
  [ContinuousSMul G I] [FaithfulSMul G I]

/-- If a compact group `G` acts effectively on `[0, 1]`, then `G` is trivial, or `G` has two
elements and the action is isomorphic to the action of `ℤ/2` by the reflection `x ↦ 1 - x`. -/
theorem subsingleton_or_exists_reflection :
    Subsingleton G ∨ ∃ (e : G ≃* ℤˣ) (h : I ≃ₜ I),
      ∀ (g : G) (x : I), h (g • x) = if e g = 1 then h x else σ (h x) := by
  have hinj : ∀ g : G, (∀ x : I, g • x = x) → g = 1 := fun g hg =>
    FaithfulSMul.eq_of_smul_eq_smul fun x : I => by rw [hg, one_smul]
  have hstab : ∀ g : G, g • (0 : I) = 0 → g = 1 := by
    intro g hg
    have : CompactSpace (stabilizer G (0 : I)) := by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      exact isClosed_eq (by fun_prop : Continuous fun g : G => g • (0 : I)) continuous_const
    refine hinj g fun x => smul_eq_of_strictMono_smul (G := stabilizer G (0 : I)) (fun k => ?_)
      ⟨g, hg⟩ x
    rcases homeoInterval_cases (Homeomorph.smul (k : G)) with h | h
    · exact h.2.2
    · exact absurd (h.1.symm.trans k.2) one_ne_zero
  have hone : ∀ g : G, g ≠ 1 → g • (0 : I) = 1 ∧ g • (1 : I) = 0 ∧ StrictAnti (g • · : I → I) := by
    intro g hg
    rcases homeoInterval_cases (Homeomorph.smul g) with h | h
    · exact absurd (hstab g h.1) hg
    · exact h
  by_cases hG : ∀ g : G, g = 1
  · exact .inl ⟨fun a b => (hG a).trans (hG b).symm⟩
  push Not at hG
  obtain ⟨s, hs⟩ := hG
  obtain ⟨hs0, hs1, hanti⟩ := hone s hs
  have huniq : ∀ g : G, g ≠ 1 → g = s := fun g hg => by
    have : g⁻¹ * s = 1 := hstab _ (by rw [mul_smul, hs0, inv_smul_eq_iff, (hone g hg).1])
    exact (inv_mul_eq_one.1 this)
  have hss : s * s = 1 := hstab _ (by rw [mul_smul, hs0, hs1])
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  classical
  let e : G ≃* ℤˣ :=
    { toFun := fun g => if g = 1 then 1 else -1
      invFun := fun u => if u = 1 then 1 else s
      left_inv := fun g => by
        by_cases hg : g = 1
        · simp [hg]
        · simp [huniq g hg, hs]
      right_inv := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · simp [hs]
      map_mul' := fun a b => by
        by_cases ha : a = 1
        · simp [ha]
        by_cases hb : b = 1
        · simp [hb]
        rw [huniq a ha, huniq b hb]
        simp [hss, hs] }
  have he : ∀ g, e g = 1 ↔ g = 1 := fun g => by simp
  have hcs : Continuous fun x : I => ((s • x : I) : ℝ) := by fun_prop
  let f : I → I := fun x => ⟨((x : ℝ) + 1 - (s • x : I)) / 2, by
    have h1 := x.2; have h2 := (s • x : I).2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hfm : StrictMono f := fun x y hxy => by
    have h1 : (x : ℝ) < y := hxy
    have h2 : ((s • y : I) : ℝ) < (s • x : I) := hanti hxy
    change ((x : ℝ) + 1 - (s • x : I)) / 2 < ((y : ℝ) + 1 - (s • y : I)) / 2
    linarith
  refine .inr ⟨e, homeoOfStrictMono f hf hfm (Subtype.ext (by simp [f, hs0]))
    (Subtype.ext (by simp [f, hs1])), fun g x => ?_⟩
  by_cases hg : g = 1
  · simp [hg]
  · rw [ite_eq_right (mt (he g).1 hg), huniq g hg]
    refine Subtype.ext ?_
    have h2 : s • s • x = x := by rw [smul_smul, hss, one_smul]
    simp only [homeoOfStrictMono_apply, f, h2, coe_symm_eq]
    ring

end Reflection

section HomeoInterval

open CompactOpenHomeo

/-- The homeomorphisms of `[0, 1]` which fix `0`; these are the increasing ones. -/
def increasingHomeo : Set (CompactOpenHomeo I) := {h | h.toHomeomorph 0 = 0}

theorem continuous_eval_const (x : I) :
    Continuous fun h : CompactOpenHomeo I => h.toHomeomorph x :=
  CompactOpenHomeo.continuous_eval.comp (continuous_id.prodMk continuous_const)

theorem isClopen_increasingHomeo : IsClopen increasingHomeo := by
  refine ⟨isClosed_eq (continuous_eval_const 0) continuous_const, ?_⟩
  have : increasingHomeo = {h : CompactOpenHomeo I | h.toHomeomorph 0 ≠ 1} := by
    ext h
    change h.toHomeomorph 0 = 0 ↔ h.toHomeomorph 0 ≠ 1
    rcases homeoInterval_cases h.toHomeomorph with h1 | h1 <;> simp [h1.1]
  rw [this]
  exact isOpen_ne_fun (continuous_eval_const 0) continuous_const

/-- The space of the homeomorphisms of `[0, 1]` which fix `0` is contractible, by the homotopy
`(1 - t) h + t id`. -/
instance contractibleSpace_increasingHomeo : ContractibleSpace increasingHomeo := by
  have hinc : ∀ h : increasingHomeo, h.1.toHomeomorph 0 = 0 ∧ h.1.toHomeomorph 1 = 1 ∧
      StrictMono h.1.toHomeomorph := fun h => by
    rcases homeoInterval_cases h.1.toHomeomorph with h1 | h1
    · exact h1
    · exact absurd (h1.1.symm.trans h.2) one_ne_zero
  let f : I × increasingHomeo → I → I := fun p x =>
    ⟨(1 - p.1 : ℝ) * p.2.1.toHomeomorph x + p.1 * x, by
      have h1 := p.1.2; have h2 := x.2; have h3 := (p.2.1.toHomeomorph x).2
      constructor
      · nlinarith [mul_nonneg h1.1 h2.1, mul_nonneg (sub_nonneg.2 h1.2) h3.1]
      · nlinarith [mul_nonneg h1.1 (sub_nonneg.2 h2.2),
          mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h3.2)]⟩
  have hf : Continuous fun q : (I × increasingHomeo) × I => f q.1 q.2 := by
    have h1 : Continuous fun q : (I × increasingHomeo) × I => q.1.2.1.toHomeomorph q.2 :=
      CompactOpenHomeo.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)
    exact Continuous.subtype_mk (by fun_prop) _
  have hfm : ∀ p, StrictMono (f p) := fun p x y hxy => by
    have h1 : (x : ℝ) < y := hxy
    have h2 : (p.2.1.toHomeomorph x : ℝ) < p.2.1.toHomeomorph y := (hinc p.2).2.2 hxy
    have h3 := p.1.2
    change (1 - p.1 : ℝ) * p.2.1.toHomeomorph x + p.1 * x <
      (1 - p.1 : ℝ) * p.2.1.toHomeomorph y + p.1 * y
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [← h4]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h4,
        mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 h3.2)]
  let F : I × increasingHomeo → increasingHomeo := fun p =>
    ⟨ofHomeomorph (homeoOfStrictMono (f p) (hf.comp (continuous_const.prodMk continuous_id)) (hfm p)
      (Subtype.ext (by simp [f, (hinc p.2).1])) (Subtype.ext (by simp [f, (hinc p.2).2.1]))),
      Subtype.ext (by
        change (1 - p.1 : ℝ) * p.2.1.toHomeomorph 0 + p.1 * (0 : I) = (0 : I)
        simp [(hinc p.2).1])⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (isInducing_toContinuousMap.continuous_iff.2 ?_) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ hf
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨1, rfl⟩, ⟨⟨⟨F, hF⟩, fun h => ?_, fun h => ?_⟩⟩⟩
  · refine Subtype.ext (Homeomorph.ext fun x => Subtype.ext ?_)
    change (1 - (0 : I) : ℝ) * h.1.toHomeomorph x + (0 : I) * x = _
    simp
    rfl
  · refine Subtype.ext (Homeomorph.ext fun x => Subtype.ext ?_)
    change (1 - (1 : I) : ℝ) * h.1.toHomeomorph x + (1 : I) * x = _
    simp
    rfl

theorem isPreconnected_increasingHomeo : IsPreconnected increasingHomeo :=
  isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- The component of the identity in the homeomorphism group of `[0, 1]` consists of the
homeomorphisms which fix `0`. -/
theorem connectedComponent_one_unitInterval :
    connectedComponent (1 : CompactOpenHomeo I) = increasingHomeo :=
  (isClopen_increasingHomeo.connectedComponent_subset rfl).antisymm
    (isPreconnected_increasingHomeo.subset_connectedComponent rfl)

/-- The homeomorphisms of `[0, 1]` which do not fix `0` form the component of the reflection
`x ↦ 1 - x`. -/
theorem connectedComponent_reflection_unitInterval :
    connectedComponent (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) = increasingHomeoᶜ := by
  have hmem : ∀ h : CompactOpenHomeo I, h ∈ increasingHomeoᶜ ↔
      (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) * h ∈ increasingHomeo := fun h => by
    change ¬ h.toHomeomorph 0 = 0 ↔ σ (h.toHomeomorph 0) = 0
    rcases homeoInterval_cases h.toHomeomorph with h1 | h1 <;> simp [h1.1]
  have hσ : (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) *
      (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) = 1 :=
    Homeomorph.ext fun x => symm_symm x
  have himage : increasingHomeoᶜ =
      (fun h => (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) * h) '' increasingHomeo := by
    ext h
    rw [hmem]
    refine ⟨fun hh => ⟨_, hh, ?_⟩, ?_⟩
    · change _ * (_ * h) = h
      rw [← mul_assoc, hσ, one_mul]
    · rintro ⟨k, hk, rfl⟩
      change _ * (_ * k) ∈ _
      rwa [← mul_assoc, hσ, one_mul]
  have hx : (ofHomeomorph symmHomeomorph : CompactOpenHomeo I) ∈ increasingHomeoᶜ :=
    (hmem _).2 (hσ ▸ rfl)
  refine (isClopen_increasingHomeo.compl.connectedComponent_subset hx).antisymm
    (IsPreconnected.subset_connectedComponent ?_ hx)
  rw [himage]
  exact isPreconnected_increasingHomeo.image _ (continuous_const_mul _).continuousOn

end HomeoInterval

end TopComb
