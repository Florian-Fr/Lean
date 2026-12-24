module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Locally connected spaces and maps on simplices

T. tom Dieck, *Transformation Groups*, p. 159: a space is locally `(n - 1)`-connected if every
neighbourhood `V` of a point `x` contains a neighbourhood `W` of `x` such that every map
`Sʲ → W`, `j < n`, is null-homotopic in `V`.

* `TopComb.IsLocallyConnBelow n X`: the space `X` is locally `(n - 1)`-connected.
* `TopComb.IsLocallyConnBelow.of_locallyContractibleSpace`: a locally contractible space is locally
  `(n - 1)`-connected for every `n`.
* `TopComb.simplexFace τ`: the simplex with vertex set a finite set `τ ⊆ ι`, as a set of functions
  `ι → ℝ` (barycentric coordinates).
* `TopComb.exists_extension_simplexFace`: a map from the boundary of a simplex of dimension `k + 1`
  into `W` extends over the simplex with values in `V`, if every map `Sᵏ → W` is null-homotopic
  in `V`.
-/

@[expose] public section

open Set Topology Metric ContinuousMap

namespace TopComb

/-- **Locally `(n - 1)`-connected spaces** (tom Dieck, *Transformation Groups*, p. 159): every
neighbourhood `V` of a point contains a neighbourhood `W` of the point such that every map
`Sᵏ → W` with `k < n` is null-homotopic in `V`. -/
def IsLocallyConnBelow (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ (W : Set X) (h : W ⊆ V), W ∈ 𝓝 x ∧
    ∀ k < n, ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, W),
      ((ContinuousMap.inclusion h).comp f).Nullhomotopic

/-- Local `(n - 1)`-connectedness for a smaller `n`. -/
theorem IsLocallyConnBelow.mono {m n : ℕ} {X : Type*} [TopologicalSpace X] (h : m ≤ n)
    (hX : IsLocallyConnBelow n X) : IsLocallyConnBelow m X := fun x V hV ↦
  let ⟨W, hWV, hW, hf⟩ := hX x V hV
  ⟨W, hWV, hW, fun k hk ↦ hf k (hk.trans_le h)⟩

/-- A locally contractible space is locally `(n - 1)`-connected for every `n`. -/
theorem IsLocallyConnBelow.of_locallyContractibleSpace {X : Type*} [TopologicalSpace X]
    (hX : LocallyContractibleSpace X) (n : ℕ) : IsLocallyConnBelow n X := fun x V hV ↦
  let ⟨W, hWV, hW, hf⟩ := hX x V hV
  ⟨W, hWV, hW, fun _ _ f ↦ hf.comp_left f⟩

section Face

variable {ι : Type*}

/-- The simplex with vertex set `τ`, in barycentric coordinates: the functions `w : ι → ℝ` with
nonnegative values, zero outside `τ`, with sum `1`. -/
def simplexFace (τ : Finset ι) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ τ → w i = 0) ∧ ∑ i ∈ τ, w i = 1}

theorem isClosed_simplexFace (τ : Finset ι) : IsClosed (simplexFace τ) := by
  have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    rw [show {w : ι → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w | 0 ≤ w i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {w : ι → ℝ | ∀ i, i ∉ τ → w i = 0} := by
    rw [show {w : ι → ℝ | ∀ i, i ∉ τ → w i = 0} = ⋂ i, ⋂ (_ : i ∉ τ), {w | w i = 0} by
      ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  exact h1.inter (h2.inter (isClosed_eq (by fun_prop) continuous_const))

theorem simplexFace_mono {σ τ : Finset ι} (h : σ ⊆ τ) : simplexFace σ ⊆ simplexFace τ := by
  rintro w ⟨h0, h1, h2⟩
  refine ⟨h0, fun i hi ↦ h1 i fun hs ↦ hi (h hs), ?_⟩
  rw [← h2]
  exact (Finset.sum_subset h fun i _ hi ↦ h1 i hi).symm

/-- A point of the simplex `τ` with vanishing coordinate `i` lies in the face opposite to `i`. -/
theorem mem_simplexFace_erase [DecidableEq ι] {τ : Finset ι} {w : ι → ℝ} (hw : w ∈ simplexFace τ)
    {i : ι} (hi : w i = 0) : w ∈ simplexFace (τ.erase i) := by
  refine ⟨hw.1, fun j hj ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · rw [hji, hi]
    · exact hw.2.1 j fun h ↦ hj (Finset.mem_erase.2 ⟨hji, h⟩)
  · rw [← hw.2.2]
    refine Finset.sum_subset (Finset.erase_subset i τ) fun j hj hj' ↦ ?_
    have : j = i := by
      by_contra h
      exact hj' (Finset.mem_erase.2 ⟨h, hj⟩)
    rw [this, hi]

theorem simplexFace_nonempty_of_mem {τ : Finset ι} {w : ι → ℝ} (hw : w ∈ simplexFace τ) :
    τ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := hw.2.2
  simp [h] at this

/-- **Extension over a simplex.** Let `τ` have `k + 2` elements, and let every map `Sᵏ → W` be
null-homotopic in `V`. A map from the boundary of the simplex `τ` into `W` extends over the simplex
with values in `V`. -/
theorem exists_extension_simplexFace {X : Type*} [TopologicalSpace X] {k : ℕ} {τ : Finset ι}
    (hτ : τ.card = k + 2) {V W : Set X} (hWV : W ⊆ V)
    (hnull : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, W),
      ((ContinuousMap.inclusion hWV).comp f).Nullhomotopic)
    {g : (ι → ℝ) → X} (hg : ContinuousOn g {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0})
    (hgW : MapsTo g {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} W) :
    ∃ h : (ι → ℝ) → X, ContinuousOn h (simplexFace τ) ∧ MapsTo h (simplexFace τ) V ∧
      EqOn h g {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} := by
  classical
  let e : Fin (k + 2) ≃ τ := (Fintype.equivFinOfCardEq (by simpa using hτ)).symm
  -- the projection onto the coordinate simplex and its inverse
  let p : (ι → ℝ) → Fin (k + 1) → ℝ := fun w j ↦ w (e j.succ)
  have hp : Continuous p := continuous_pi fun j ↦ continuous_apply _
  let q : (Fin (k + 1) → ℝ) → Fin (k + 2) → ℝ := fun x ↦ Fin.cons (1 - ∑ j, x j) x
  have hq : Continuous q := by
    refine continuous_pi fun m ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) m
    · change Continuous fun x : Fin (k + 1) → ℝ ↦ 1 - ∑ j, x j
      fun_prop
    · change Continuous fun x : Fin (k + 1) → ℝ ↦ x j
      fun_prop
  let s : (Fin (k + 1) → ℝ) → ι → ℝ := fun x i ↦ if h : i ∈ τ then q x (e.symm ⟨i, h⟩) else 0
  have hs : Continuous s := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i ∈ τ
    · simpa only [s, h, dite_true, Function.comp_def] using (continuous_apply _).comp hq
    · simpa only [s, h, dite_false] using continuous_const
  have hsum : ∀ w : ι → ℝ, ∑ i ∈ τ, w i = w (e 0) + ∑ j, p w j := fun w ↦ by
    rw [← Finset.sum_coe_sort, ← e.sum_comp fun i : τ ↦ w i, Fin.sum_univ_succ]
  have hse : ∀ x m, s x (e m) = q x m := fun x m ↦ by simp [s]
  have hps : ∀ x, p (s x) = x := fun x ↦ funext fun j ↦ by
    change s x (e j.succ) = x j
    rw [hse]
    exact Fin.cons_succ _ _ _
  have hsp : ∀ w ∈ simplexFace τ, s (p w) = w := fun w hw ↦ funext fun i ↦ by
    by_cases h : i ∈ τ
    · obtain ⟨m, hm⟩ := e.surjective ⟨i, h⟩
      have hi : i = e m := by rw [hm]
      rw [hi, hse]
      refine Fin.cases ?_ (fun j ↦ Fin.cons_succ _ _ _) m
      have := hsum w
      rw [hw.2.2] at this
      change 1 - ∑ j, p w j = w (e 0)
      linarith
    · simp only [s, h, dite_false, hw.2.1 i h]
  have hsmem : ∀ x ∈ TauCeti.coordinateSimplex (Fin (k + 1)), s x ∈ simplexFace τ := by
    intro x hx
    rw [TauCeti.mem_coordinateSimplex] at hx
    refine ⟨fun i ↦ ?_, fun i hi ↦ dite_eq_right_iff.2 fun h ↦ (hi h).elim, ?_⟩
    · by_cases h : i ∈ τ
      · obtain ⟨m, hm⟩ := e.surjective ⟨i, h⟩
        have hi : i = e m := by rw [hm]
        rw [hi, hse]
        refine Fin.cases ?_ (fun j ↦ ?_) m
        · change 0 ≤ 1 - ∑ j, x j
          linarith [hx.2]
        · exact (hx.1 j).trans_eq (Fin.cons_succ (α := fun _ ↦ ℝ) _ _ _).symm
      · simp only [s, h, dite_false, le_refl]
    · rw [hsum, hps, hse]
      change 1 - ∑ j, x j + ∑ j, x j = 1
      ring
  have hpmem : ∀ w ∈ simplexFace τ, p w ∈ TauCeti.coordinateSimplex (Fin (k + 1)) := fun w hw ↦ by
    rw [TauCeti.mem_coordinateSimplex]
    refine ⟨fun j ↦ hw.1 _, ?_⟩
    have := hsum w
    rw [hw.2.2] at this
    linarith [hw.1 (e 0)]
  obtain ⟨H, hH, -, hHf⟩ := TauCeti.exists_homeomorph_coordinateSimplex (Fin (k + 1))
  -- the boundary map on the sphere
  have hbd : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      s (H.symm y) ∈ {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0} := by
    intro y hy
    rw [← hHf] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [H.symm_apply_apply]
    rw [TauCeti.mem_frontier_coordinateSimplex] at hx
    refine ⟨hsmem x ((TauCeti.mem_coordinateSimplex _ _).2 hx.1), ?_⟩
    rcases hx.2 with ⟨j, hj⟩ | h
    · exact ⟨e j.succ, (e j.succ).2, (hse x _).trans ((Fin.cons_succ _ _ _).trans hj)⟩
    · refine ⟨e 0, (e 0).2, (hse x _).trans ?_⟩
      change 1 - ∑ j, x j = 0
      rw [h, sub_self]
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, W) :=
    ⟨fun y ↦ ⟨g (s (H.symm y)), hgW (hbd y y.2)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact hg.comp_continuous (hs.comp (H.symm.continuous.comp continuous_subtype_val))
        fun y ↦ hbd y y.2⟩
  obtain ⟨F, hF⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 (hnull f)
  have hball : ∀ w ∈ simplexFace τ, H (p w) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun w hw ↦ hH ▸ mem_image_of_mem H (hpmem w hw)
  let h : (ι → ℝ) → X := fun w ↦
    if hw : H (p w) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 then (F ⟨_, hw⟩ : X)
    else g w
  have hhF : ∀ w (hw : w ∈ simplexFace τ), h w = F ⟨H (p w), hball w hw⟩ := fun w hw ↦
    dite_eq_left (hball w hw)
  refine ⟨h, ?_, fun w hw ↦ hhF w hw ▸ (F _).2, fun w hw ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (simplexFace τ).domRestrict h =
        fun w : simplexFace τ ↦ (F ⟨H (p w), hball w w.2⟩ : X) := funext fun w ↦ hhF w w.2
    rw [this]
    exact continuous_subtype_val.comp (F.continuous.comp (Continuous.subtype_mk
      (H.continuous.comp (hp.comp continuous_subtype_val)) _))
  · have hy : H (p w) ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rw [← hHf]
      refine mem_image_of_mem H ?_
      rw [TauCeti.mem_frontier_coordinateSimplex]
      refine ⟨(TauCeti.mem_coordinateSimplex _ _).1 (hpmem w hw.1), ?_⟩
      obtain ⟨i, hi, hwi⟩ := hw.2
      obtain ⟨m, hm⟩ := e.surjective ⟨i, hi⟩
      have hi' : i = e m := by rw [hm]
      rw [hi'] at hwi
      revert hwi
      refine Fin.cases (fun hwi ↦ Or.inr ?_) (fun j hwi ↦ Or.inl ⟨j, hwi⟩) m
      have := hsum w
      rw [hw.1.2.2, hwi, zero_add] at this
      exact this.symm
    rw [hhF w hw.1]
    refine (congrArg Subtype.val (hF ⟨_, hy⟩)).trans ?_
    change g (s (H.symm (H (p w)))) = g w
    rw [H.symm_apply_apply, hsp w hw.1]

end Face

end TopComb
