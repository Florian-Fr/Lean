module

public import TopComb.Dimension.Refinement

/-!
# Finitely many closed sets with local sections

For the extension problem of Kushkuley and Balanov, Theorem 1.3, the open
orbit stratum need not be compact. A bound on covering dimension nevertheless
gives a *finite* closed cover admitting sections. On the locus of maximum
multiplicity of a locally finite closed cover, the set of incident indices is
locally constant. Shrinking and removing such a locus reduces the multiplicity.
-/

@[expose] public section

open Set Topology Filter

namespace TopComb

variable {B X ι : Type*} [TopologicalSpace B] [ParacompactSpace B] [T2Space B]
  [TopologicalSpace X]

omit [ParacompactSpace B] [T2Space B] in
private theorem closed_low_multiplicity {V : ι → Set B} (ho : ∀ i, IsOpen (V i))
    (hl : LocallyFinite V) (m : ℕ) : IsClosed {x | {i | x ∈ V i}.ncard ≤ m} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(biInter_mem (hl.point_finite x)).mpr
    (fun i hi => (ho i).mem_nhds (show x ∈ V i from hi))] with y hy
  exact fun hn => hx ((ncard_le_ncard
    (show {i | x ∈ V i} ⊆ {i | y ∈ V i} from fun i hi => mem_iInter₂.mp hy i hi)
    (hl.point_finite y)).trans hn)

private theorem sections_of_multiplicity (R : B → X → Prop) (U : ι → Set B)
    (s : ∀ i, C(U i, X)) (hs : ∀ i (b : U i), R b (s i b)) (m : ℕ)
    (F : Set B) (hF : IsClosed F) (V : ι → Set B) (ho : ∀ i, IsOpen (V i))
    (hle : ∀ i, V i ⊆ U i) (hl : LocallyFinite V) (hcov : ⋃ i, V i = univ)
    (hm : ∀ x ∈ F, {i | x ∈ V i}.ncard ≤ m) :
    ∃ K : Fin m → Set B, F ⊆ ⋃ i, K i ∧
      ∀ i, IsClosed (K i) ∧ ∃ t : C(K i, X), ∀ b : K i, R b (t b) := by
  classical
  induction m generalizing F V with
  | zero =>
    refine ⟨Fin.elim0, fun x hx => ?_, fun i => Fin.elim0 i⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
    exact False.elim ((ncard_pos (hl.point_finite x)).mpr ⟨i, hi⟩ |>.not_ge (hm x hx))
  | succ m ih =>
    obtain ⟨W, hW, hWo, hWV⟩ := exists_iUnion_eq_closure_subset ho hl.point_finite hcov
    let J (x : B) := {i | x ∈ closure (W i)}
    have hfin : LocallyFinite (fun i => closure (W i)) := hl.subset hWV
    let D := F ∩ {x | m < (J x).ncard}
    have hc : IsClosed D := by
      refine hF.inter ?_
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [hfin.eventually_subset (fun _ => isClosed_closure) x] with y hy
      exact fun hn => hx (lt_of_lt_of_le hn (ncard_le_ncard hy (hfin.point_finite x)))
    have hb (x : D) : (J x).ncard ≤ m + 1 :=
      (ncard_le_ncard (fun i hi => hWV i hi) (hl.point_finite x)).trans (hm x x.2.1)
    have he (x : D) : ∀ᶠ y : D in 𝓝 x, J y = J x := by
      filter_upwards [(continuousAt_subtype_val (x := x)).eventually
        (hfin.eventually_subset (fun _ => isClosed_closure) x)] with y hy
      exact eq_of_subset_of_ncard_le hy ((hb x).trans y.2.2) (hfin.point_finite x)
    have hn (x : D) : (J x).Nonempty :=
      nonempty_of_ncard_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) x.2.2))
    let k (x : D) := (hn x).choose
    have hk (x : D) : (x : B) ∈ U (k x) := hle _ (hWV _ (hn x).choose_spec)
    have hsD : ∃ t : C(D, X), ∀ b : D, R b (t b) := by
      refine ⟨⟨fun x => s (k x) ⟨x, hk x⟩, continuous_iff_continuousAt.mpr ?_⟩,
        fun x => hs (k x) ⟨x, hk x⟩⟩
      intro x
      have hk' : ∀ᶠ y in 𝓝 x, k y = k x := by
        filter_upwards [he x] with y hy
        exact congrArg (fun A : {A : Set ι // A.Nonempty} => A.2.choose)
          (show (⟨J y, hn y⟩ : {A : Set ι // A.Nonempty}) = ⟨J x, hn x⟩ from Subtype.ext hy)
      let P : Set D := {y | k y = k x}
      have hv (y : P) : (y.val : B) ∈ U (k x) := (show k y = k x from y.2) ▸ hk y
      have ht : Continuous fun y : P => s (k x) ⟨y.val, hv y⟩ :=
        (s _).continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      apply ContinuousWithinAt.continuousAt _ (show P ∈ 𝓝 x from hk')
      apply ContinuousOn.continuousWithinAt _ (show x ∈ P from rfl)
      apply continuousOn_iff_continuous_domRestrict.mpr
      refine ht.congr fun y => ?_
      have aux (i j : ι) (e : i = j) (a : (y.val : B) ∈ U i) (b : (y.val : B) ∈ U j) :
          s i ⟨y.val, a⟩ = s j ⟨y.val, b⟩ := by subst j; rfl
      exact aux (k x) (k y) y.2.symm (hv y) (hk y)
    let L := {x | {i | x ∈ W i}.ncard ≤ m}
    have hw (i : ι) : W i ⊆ V i := subset_closure.trans (hWV i)
    obtain ⟨K, hK, hKs⟩ := ih (F ∩ L)
      (hF.inter (closed_low_multiplicity hWo (hl.subset hw) m)) W hWo
      (fun i => (hw i).trans (hle i)) (hl.subset hw) hW (fun x hx => hx.2)
    refine ⟨Fin.cons D K, fun x hx => ?_, ?_⟩
    · by_cases hxL : x ∈ L
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hK ⟨hx, hxL⟩)
        exact mem_iUnion.mpr ⟨i.succ, by simpa using hi⟩
      · exact mem_iUnion.mpr ⟨0, by
          rw [Fin.cons_zero]
          exact ⟨hx, lt_of_lt_of_le (lt_of_not_ge hxL)
            (ncard_le_ncard (show {i | x ∈ W i} ⊆ J x from fun i hi => subset_closure hi) (hfin.point_finite x))⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hc, hsD⟩
      | succ j => rw [Fin.cons_succ]; exact hKs j

/-- On a paracompact Hausdorff base of dimension at most n, any relation admitting
local continuous choices admits continuous choices on n+1 closed sets covering it. -/
theorem exists_finite_closed_sections {n : ℕ} (hdim : HasCoveringDimLE B n)
    (R : B → X → Prop) (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ s : C(U, X), ∀ u : U, R u (s u)) :
    ∃ (K : Fin (n + 1) → Set B) (s : ∀ i, C(K i, X)), (∀ i, IsClosed (K i)) ∧
      (⋃ i, K i) = univ ∧ ∀ i (b : K i), R b (s i b) := by
  choose U ho hu s hs using h
  have hcov : ⋃ i, U i = univ := eq_univ_of_forall fun b => mem_iUnion.mpr ⟨b, hu b⟩
  obtain ⟨V, hVo, hVU, hl, hV, hm⟩ :=
    HasCoveringDimLE.exists_locallyFinite_shrinking hdim U ho hcov
  obtain ⟨K, hK, hKs⟩ := sections_of_multiplicity R U s hs (n + 1) univ isClosed_univ
    V hVo hVU hl hV (fun x _ => by
      rw [← Nat.cast_le (α := ℕ∞), (hl.point_finite x).cast_ncard_eq, Nat.cast_add, Nat.cast_one]
      exact hm x)
  choose hKc t ht using hKs
  exact ⟨K, t, hKc, eq_univ_of_univ_subset hK, ht⟩

end TopComb
