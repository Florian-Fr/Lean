import SphericalRips.RipsStackTransPair

/-!
# The pentagonal facets of the stack polytope on the boundary sphere `∂P_s`

Manuscript, proof of Proposition `prop:stacksphere`, third paragraph. The fibre of the stack
bundle `D_s` is the balancing polytope `P_s = P(Σ)`, and its boundary sphere `∂P_s` (the
`sphereIn` of the gauge `μs`, `Sph`) consists of the weight vectors `w = ctr + v` of `P_s` with a
vanishing coordinate (`Wt`). The facet of `vₖ` (`k = 0, 1, 2`) is the pentagon `P(Σ ∖ {vₖ})`
(`Fk k`: `w (vₖ) = 0`). With the labeling `fk k = (u₀, u₁, u₂, v_{k+1}, v_{k+2}, z)` of
`Σ ∖ {vₖ}` and the adjacent vertices `{u₀,u₁,u₂,v_{k+1}}`, `{u₀,u₁,u₂,v_{k+2}}` (which miss `z`),
the radial map of module `RipsStackTransDisk` parametrizes the facet by the round disk `D ⊂ ℝ²`:

* `hk k : D → ∂P_s`, a homeomorphism onto the facet (`hk_injective`, `range_hk`), with
  `γₖ(hk k s) = ‖s‖` for the gauge `γₖ` of the pentagon about its centre (`gk_hkW`);
* `pk k = hk k 0`, the centre of the facet; the points of `∂P_s` whose only zero coordinate is
  `vₖ` form an open set (`isOpen_intF`) inside the facet;
* `K'` (`Kset`): the points of `∂P_s` that are not interior points of a pentagonal facet; the
  quadrilateral and triangular facets and the edges of the pentagons lie in `K'`, and `hk k`
  maps the unit circle into `K'`;
* `Aset k` (the points outside `{γₖ ≤ 1/2}` of the facet of `vₖ`) and `Nset = ⋂ₖ Aset k`;
* `rhoH`: a deformation of `∂P_s` pushing each facet radially from its centre (`pushFactor`),
  fixing the points with two zero coordinates; it keeps `K'` and `N` and ends with `N ⊆ K'`;
* `contractibleSpace_compl`: `∂P_s ∖ {pₖ}` is contractible.
-/

noncomputable section

open Finset Topology Filter Module Set
open SphericalRips.Law SphericalRips.AttHom SphericalRips.Attach SphericalRips.Marked
open SphericalRips.StackSphere

namespace SphericalRips.StackTrans

/-! ### The model disk -/

/-- The Euclidean norm of `ℝ²`, the gauge of the model disk. -/
abbrev μ0 : Eu 2 → ℝ := fun s => ‖s‖

theorem hμ0 : IsDiskGauge μ0 :=
  ⟨continuous_norm, fun ht v => by simp [norm_smul, abs_of_nonneg ht], fun hv => norm_pos_iff.2 hv⟩

/-- The round disk `D = {‖s‖ ≤ 1} ⊂ ℝ²`. -/
abbrev D0 : Type := Disk μ0

theorem norm_le_one (s : D0) : ‖(s : Eu 2)‖ ≤ 1 := s.2

/-! ### Labelings of the pentagonal facets -/

/-- The labeling `(u₀, u₁, u₂, v_{k+1}, v_{k+2}, z)` of `Σ ∖ {vₖ}`. -/
def fk (k : Fin 3) : Fin 6 → StackIdx := ![uS 0, uS 1, uS 2, vS (k + 1), vS (k + 2), zS]

theorem fk_injective (k : Fin 3) : Function.Injective (fk k) := by
  fin_cases k <;> decide

theorem fk_ne (k : Fin 3) (j : Fin 6) : fk k j ≠ vS k := by
  fin_cases k <;> fin_cases j <;> decide

theorem fk_surj (k : Fin 3) (I : StackIdx) (hI : I ≠ vS k) : ∃ j, fk k j = I := by
  fin_cases k <;> revert I <;> decide

theorem vS_ne_fk_of_ne {k k' : Fin 3} (h : k' ≠ k) : ∃ j, fk k j = vS k' :=
  fk_surj k _ fun e => h (by simpa using e)

/-- The pentagonal six-tuple `Σ ∖ {vₖ}`. -/
abbrev xk (k : Fin 3) : Fin 6 → Eu 3 := stack ∘ fk k

/-- The vertex `{u₀, u₁, u₂, v_{k+1}}`. -/
abbrev Bk1 : Finset (Fin 6) := {0, 1, 2, 3}

/-- The vertex `{u₀, u₁, u₂, v_{k+2}}`. -/
abbrev Bk2 : Finset (Fin 6) := {0, 1, 2, 4}

theorem xk_mem_band (k : Fin 3) : xk k ∈ bandTup 3 (Fin 6) (aP 9) :=
  stack_comp_mem_bandTup (fk_injective k)

theorem noSmall_stack : NoSmall stack univ :=
  bandParam_aP_nine.noSmall stack_mem_bandTup univ

theorem noSmall_xk (k : Fin 3) : NoSmall (xk k) univ :=
  bandParam_aP_nine.noSmall (xk_mem_band k) univ

theorem isPosBasis_xk (k : Fin 3) {B : Finset (Fin 6)}
    (h : B.map ⟨fk k, fk_injective k⟩ ∈ stackBases) : IsPosBasis (xk k) B := by
  rw [isPosBasis_comp_iff (fk_injective k) noSmall_stack (noSmall_xk k), ← mem_posBasesOf,
    posBasesOf_stack]
  exact h

/-- **The frame of the facet of `vₖ`.** -/
theorem polyFrame_xk (k : Fin 3) : PolyFrame (xk k) Bk1 Bk2 5 := by
  refine ⟨isPosBasis_xk k ?_, isPosBasis_xk k ?_, by decide, by decide, by decide⟩ <;>
    fin_cases k <;> decide

theorem finrank_xk (k : Fin 3) : finrank ℝ (depSub (xk k) univ) = 2 := by
  rw [finrank_depSub (noSmall_xk k) (cenW_isBal (polyFrame_xk k).pos₁)]
  simp

/-! ### Extension by zero -/

/-- The weights `p` on `Σ ∖ {vₖ}`, extended by `0` at `vₖ`. -/
def extk (k : Fin 3) (p : Fin 6 → ℝ) : StackIdx → ℝ := Function.extend (fk k) p 0

theorem extk_fk (k : Fin 3) (p : Fin 6 → ℝ) (j : Fin 6) : extk k p (fk k j) = p j :=
  (fk_injective k).extend_apply p 0 j

theorem extk_vS (k : Fin 3) (p : Fin 6 → ℝ) : extk k p (vS k) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => fk_ne k j hj

theorem sum_extk {M : Type*} [AddCommMonoid M] (k : Fin 3) (p : Fin 6 → ℝ)
    (F : StackIdx → ℝ → M) (hF : ∀ I, F I 0 = 0) :
    ∑ I, F I (extk k p I) = ∑ j, F (fk k j) (p j) := by
  refine (Fintype.sum_of_injective (fk k) (fk_injective k) _ _ (fun I hI => ?_)
    fun j => by rw [extk_fk]).symm
  by_cases h : I = vS k
  · rw [h, extk_vS, hF]
  · exact absurd (fk_surj k I h) hI

theorem continuous_extk (k : Fin 3) : Continuous (extk k) := by
  refine continuous_pi fun I => ?_
  by_cases h : ∃ j, fk k j = I
  · obtain ⟨j, rfl⟩ := h
    simp only [extk_fk]; exact continuous_apply j
  · simp only [extk, Function.extend_apply' _ _ _ h]; exact continuous_const

theorem isBal_extk (k : Fin 3) {p : Fin 6 → ℝ} (hp : IsBal (xk k) univ p) :
    IsBal stack univ (extk k p) := by
  refine ⟨fun I => ?_, fun I hI => absurd (Finset.mem_univ I) hI, ?_, ?_⟩
  · by_cases h : ∃ j, fk k j = I
    · obtain ⟨j, rfl⟩ := h; rw [extk_fk]; exact hp.1 j
    · simp [extk, Function.extend_apply' _ _ _ h]
  · rw [sum_extk k p (fun _ w => w) fun _ => rfl]; exact hp.2.2.1
  · rw [sum_extk k p (fun I w => w • stack I) fun _ => zero_smul _ _]; exact hp.2.2.2

theorem extk_comp (k : Fin 3) {w : StackIdx → ℝ} (hw : w (vS k) = 0) : extk k (w ∘ fk k) = w := by
  funext I
  by_cases h : I = vS k
  · rw [h, extk_vS, hw]
  · obtain ⟨j, rfl⟩ := fk_surj k I h
    rw [extk_fk]; rfl

theorem isBal_comp_fk (k : Fin 3) {w : StackIdx → ℝ} (hw : IsBal stack univ w)
    (h0 : w (vS k) = 0) : IsBal (xk k) univ (w ∘ fk k) := by
  refine ⟨fun j => hw.1 _, fun j hj => absurd (Finset.mem_univ j) hj, ?_, ?_⟩
  · have := sum_extk k (w ∘ fk k) (fun _ v => v) fun _ => rfl
    rw [extk_comp k h0] at this; rw [← this]; exact hw.2.2.1
  · have := sum_extk k (w ∘ fk k) (fun I v => v • stack I) fun _ => zero_smul _ _
    rw [extk_comp k h0] at this
    change ∑ j, (w ∘ fk k) j • stack (fk k j) = 0
    rw [← this]; exact hw.2.2.2

/-! ### The gauge of a radial map -/

theorem radG_zero {ι : Type} [Fintype ι] [Nonempty ι] (c : ι → ℝ) : radG c 0 = 0 := by
  simp [radG]

theorem radG_radMap_sub {ι : Type} [Fintype ι] [Nonempty ι] {c u₁ u₂ : ι → ℝ}
    (hc : ∀ i, 0 < c i) (h₁ : ∑ i, u₁ i = 0) (h₂ : ∑ i, u₂ i = 0)
    (hT : Function.Injective (frameL u₁ u₂)) (s : Eu 2) :
    radG c (radMap c u₁ u₂ s - c) = ‖s‖ := by
  by_cases h0 : s = 0
  · rw [h0, radMap_zero, sub_self, radG_zero, norm_zero]
  have hg := radG_frameL_pos hc h₁ h₂ hT h0
  simp only [radMap, add_sub_cancel_left]
  rw [radG_smul c _ (div_nonneg (norm_nonneg s) hg.le), div_mul_cancel₀ _ hg.ne']

/-! ### The boundary sphere `∂P_s` -/

/-- The boundary sphere `∂P_s` of the fibre of `D_s`. -/
abbrev Sph : Set (Disk μs) := sphereIn μs

/-- The weight vector `ctr + v` of a point of the fibre `P_s`. -/
def Wt (v : Disk μs) : StackIdx → ℝ :=
  Attach.ctr attData_stack.inj + ((v : plane stack) : StackIdx → ℝ)

theorem Wt_isBal (v : Disk μs) : IsBal stack univ (Wt v) :=
  (mem_diskSet_pGauge_iff attData_stack.inj attData_stack.intPt v.1).mp v.2

theorem continuous_Wt : Continuous Wt :=
  continuous_const.add (continuous_subtype_val.comp continuous_subtype_val)

theorem Wt_injective : Function.Injective Wt := by
  intro v v' h
  apply Subtype.ext; apply Subtype.ext
  have := congrArg (fun w => w - Attach.ctr attData_stack.inj) h
  simpa [Wt] using this

theorem mem_Sph_iff (v : Disk μs) : v ∈ Sph ↔ ∃ I, Wt v I = 0 :=
  pGauge_eq_one_iff attData_stack.inj attData_stack.intPt v.1 (Wt_isBal v)

theorem exists_Wt_zero (w : Sph) : ∃ I, Wt w I = 0 := (mem_Sph_iff w.1).1 w.2

/-- The point of `P_s` with a given balanced weight vector. -/
def toDisk (w : StackIdx → ℝ) (hw : IsBal stack univ w) : Disk μs :=
  ⟨⟨w - Attach.ctr attData_stack.inj, sub_mem_depSub hw (Attach.ctr_isBal _ attData_stack.intPt)⟩,
    (mem_diskSet_pGauge_iff attData_stack.inj attData_stack.intPt _).mpr (by simpa using hw)⟩

@[simp] theorem Wt_toDisk (w : StackIdx → ℝ) (hw : IsBal stack univ w) : Wt (toDisk w hw) = w := by
  simp [Wt, toDisk]

theorem toDisk_Wt (v : Disk μs) : toDisk (Wt v) (Wt_isBal v) = v :=
  Wt_injective (Wt_toDisk _ _)

theorem continuous_toDisk {T : Type} [TopologicalSpace T] {f : T → StackIdx → ℝ}
    (hf : Continuous f) (hb : ∀ t, IsBal stack univ (f t)) :
    Continuous fun t => toDisk (f t) (hb t) :=
  ((hf.sub continuous_const).subtype_mk _).subtype_mk _

/-! ### The facet maps -/

/-- The centre of the facet of `vₖ`. -/
abbrev cenk (k : Fin 3) : Fin 6 → ℝ := cenW (xk k)

theorem cenk_pos (k : Fin 3) (j : Fin 6) : 0 < cenk k j := cenW_pos (polyFrame_xk k).pos₁ j

/-- The gauge of the pentagon of `vₖ` about its centre. -/
def gk (k : Fin 3) (w : StackIdx → ℝ) : ℝ := radG (cenk k) (w ∘ fk k - cenk k)

theorem continuous_gk (k : Fin 3) : Continuous (gk k) := by
  unfold gk radG
  refine Continuous.finset_sup'_apply _ fun j _ => ?_
  exact (((continuous_apply (fk k j)).sub continuous_const).neg).div_const _

/-- The radial parametrization of the facet of `vₖ`, as weights on `Σ`. -/
def hkW (k : Fin 3) (s : Eu 2) : StackIdx → ℝ := extk k (polyMap (xk k) Bk1 Bk2 s)

theorem hkW_isBal (k : Fin 3) (s : D0) : IsBal stack univ (hkW k s) :=
  isBal_extk k (polyMap_isBal (polyFrame_xk k) (norm_le_one s))

theorem continuous_polyMap_xk (k : Fin 3) : Continuous (polyMap (xk k) Bk1 Bk2) :=
  continuous_radMap (cenW_pos (polyFrame_xk k).pos₁) (cenW_isBal (polyFrame_xk k).pos₁).2.2.1
    (sum_polyU₁ (polyFrame_xk k).pos₁) (sum_polyU₁ (polyFrame_xk k).pos₂)
    (frameL_poly_injective (polyFrame_xk k))

theorem continuous_hkW (k : Fin 3) : Continuous (hkW k) :=
  (continuous_extk k).comp (continuous_polyMap_xk k)

theorem hkW_vS (k : Fin 3) (s : Eu 2) : hkW k s (vS k) = 0 := extk_vS k _

theorem hkW_fk (k : Fin 3) (s : Eu 2) (j : Fin 6) :
    hkW k s (fk k j) = polyMap (xk k) Bk1 Bk2 s j := extk_fk k _ j

theorem hkW_comp (k : Fin 3) (s : Eu 2) : hkW k s ∘ fk k = polyMap (xk k) Bk1 Bk2 s :=
  funext fun j => hkW_fk k s j

theorem gk_hkW (k : Fin 3) (s : Eu 2) : gk k (hkW k s) = ‖s‖ := by
  rw [gk, hkW_comp]
  exact radG_radMap_sub (cenk_pos k) (sum_polyU₁ (polyFrame_xk k).pos₁)
    (sum_polyU₁ (polyFrame_xk k).pos₂) (frameL_poly_injective (polyFrame_xk k)) s

/-- The facet map into the fibre `P_s`. -/
def hkD (k : Fin 3) : C(D0, Disk μs) :=
  ⟨fun s => toDisk (hkW k s) (hkW_isBal k s),
    continuous_toDisk (f := fun s : D0 => hkW k s) ((continuous_hkW k).comp continuous_subtype_val)
      (hkW_isBal k)⟩

theorem hkD_mem (k : Fin 3) (s : D0) : hkD k s ∈ Sph :=
  (mem_Sph_iff _).2 ⟨vS k, by
    change Wt (toDisk (hkW k s) (hkW_isBal k s)) (vS k) = 0
    rw [Wt_toDisk]; exact hkW_vS k s⟩

/-- **The facet map `D → ∂P_s`** of the pentagon of `vₖ`. -/
def hk (k : Fin 3) : C(D0, Sph) :=
  ⟨fun s => ⟨hkD k s, hkD_mem k s⟩, (hkD k).continuous.subtype_mk _⟩

@[simp] theorem Wt_hk (k : Fin 3) (s : D0) : Wt (hk k s) = hkW k s :=
  Wt_toDisk _ (hkW_isBal k s)

theorem hk_injective (k : Fin 3) : Function.Injective (hk k) := by
  intro s s' h
  have h1 : hkW k s = hkW k s' := by rw [← Wt_hk, ← Wt_hk, h]
  have h2 : polyMap (xk k) Bk1 Bk2 s = polyMap (xk k) Bk1 Bk2 s' := by
    rw [← hkW_comp, ← hkW_comp, h1]
  exact Subtype.ext (polyMap_injective (polyFrame_xk k) h2)

/-- The pentagonal facet of `vₖ`. -/
def Fk (k : Fin 3) : Set Sph := {w | Wt w (vS k) = 0}

theorem isClosed_Fk (k : Fin 3) : IsClosed (Fk k) :=
  isClosed_eq ((continuous_apply _).comp (continuous_Wt.comp continuous_subtype_val))
    continuous_const

/-- **The facet map is onto the facet.** -/
theorem range_hk (k : Fin 3) : Set.range (hk k) = Fk k := by
  ext w
  constructor
  · rintro ⟨s, rfl⟩
    change Wt (hk k s) (vS k) = 0
    rw [Wt_hk]; exact hkW_vS k s
  · intro hw
    have hb := isBal_comp_fk k (Wt_isBal w.1) hw
    obtain ⟨s, hs, hps⟩ := exists_polyMap_eq (polyFrame_xk k) (finrank_xk k) hb
    refine ⟨⟨s, hs⟩, Subtype.ext (Wt_injective ?_)⟩
    rw [Wt_hk]
    show extk k (polyMap (xk k) Bk1 Bk2 s) = Wt w
    rw [hps]
    exact extk_comp k hw

/-- The facet map is a homeomorphism onto the facet. -/
def hkHomeo (k : Fin 3) : D0 ≃ₜ Fk k :=
  have : CompactSpace D0 := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : Eu 2) 1 |>.of_isClosed_subset
      (isClosed_le continuous_norm continuous_const) fun s hs => by
        have h1 : ‖s‖ ≤ 1 := hs
        simpa using h1)
  (((hk k).continuous.isClosedEmbedding (hk_injective k)).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_hk k))

@[simp] theorem hkHomeo_apply (k : Fin 3) (s : D0) : ((hkHomeo k s : Fk k) : Sph) = hk k s := rfl

/-- The interior of the facet of `vₖ`: the points whose only zero coordinate is `vₖ`. -/
def intF (k : Fin 3) : Set Sph := {w | ∀ I, I ≠ vS k → 0 < Wt w I}

theorem isOpen_intF (k : Fin 3) : IsOpen (intF k) := by
  have : intF k = ⋂ I : StackIdx, {w : Sph | I ≠ vS k → 0 < Wt w I} := by
    ext w; simp [intF]
  rw [this]
  refine isOpen_iInter_of_finite fun I => ?_
  by_cases h : I = vS k
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, forall_const]
    exact isOpen_lt continuous_const ((continuous_apply I).comp
      (continuous_Wt.comp continuous_subtype_val))

theorem intF_subset (k : Fin 3) : intF k ⊆ Fk k := by
  intro w hw
  obtain ⟨I, hI⟩ := exists_Wt_zero w
  by_contra h
  have hIk : I ≠ vS k := by rintro rfl; exact h hI
  exact (hw I hIk).ne' hI

theorem gk_le_one (k : Fin 3) (w : Sph) : gk k (Wt w) ≤ 1 := by
  unfold gk radG
  refine (Finset.sup'_le_iff _ _).2 fun j _ => ?_
  rw [div_le_iff₀ (cenk_pos k j), one_mul]
  have := (Wt_isBal w.1).1 (fk k j)
  simp only [Pi.sub_apply, Function.comp_apply]
  linarith

theorem mem_intF_of_gk_lt (k : Fin 3) {w : Sph} (hg : gk k (Wt w) < 1) :
    w ∈ intF k := by
  intro I hI
  obtain ⟨j, rfl⟩ := fk_surj k I hI
  have h1 := (le_radG (cenk k) (Wt w ∘ fk k - cenk k) j).trans_lt hg
  rw [div_lt_iff₀ (cenk_pos k j), one_mul] at h1
  simp only [Pi.sub_apply, Function.comp_apply] at h1
  linarith

theorem gk_eq_one_of_zero (k : Fin 3) {w : Sph} (j : Fin 6) (h : Wt w (fk k j) = 0) :
    gk k (Wt w) = 1 := by
  refine le_antisymm (gk_le_one k w) ?_
  have := le_radG (cenk k) (Wt w ∘ fk k - cenk k) j
  simp only [Pi.sub_apply, Function.comp_apply, h, zero_sub, neg_neg,
    div_self (cenk_pos k j).ne'] at this
  exact this

theorem hk_mem_intF_iff (k : Fin 3) (s : D0) : hk k s ∈ intF k ↔ ‖(s : Eu 2)‖ < 1 := by
  constructor
  · intro h
    by_contra hs
    have h1 : ‖(s : Eu 2)‖ = 1 := le_antisymm (norm_le_one s) (not_lt.1 hs)
    obtain ⟨j, hj⟩ := (polyMap_eq_zero_iff (polyFrame_xk k) (norm_le_one s)).2 h1
    have := h (fk k j) (fk_ne k j)
    rw [Wt_hk, hkW_fk, hj] at this
    exact lt_irrefl 0 this
  · intro hs I hI
    obtain ⟨j, rfl⟩ := fk_surj k I hI
    rw [Wt_hk, hkW_fk]
    exact radMap_pos_of_lt (cenk_pos k) (sum_polyU₁ (polyFrame_xk k).pos₁)
      (sum_polyU₁ (polyFrame_xk k).pos₂) (frameL_poly_injective (polyFrame_xk k)) hs j

/-- The centre of the facet of `vₖ`. -/
def pk (k : Fin 3) : Sph := hk k ⟨0, show ‖(0 : Eu 2)‖ ≤ 1 by simp⟩

theorem pk_mem_intF (k : Fin 3) : pk k ∈ intF k :=
  (hk_mem_intF_iff k _).2 (by simp)

theorem pk_mem_Fk (k : Fin 3) : pk k ∈ Fk k := intF_subset k (pk_mem_intF k)

theorem pk_not_mem_Fk {k k' : Fin 3} (h : k' ≠ k) : pk k ∉ Fk k' := by
  intro hm
  exact (pk_mem_intF k (vS k') fun e => h (by simpa using e)).ne' hm

/-! ### The subspaces `K'` and `N` -/

/-- `K'`: the points of `∂P_s` that are not interior points of a pentagonal facet. -/
def Kset : Set Sph := {w | ∀ k, Wt w (vS k) = 0 → ∃ I, I ≠ vS k ∧ Wt w I = 0}

/-- The points outside the disk `{γₖ ≤ 1/2}` of the facet of `vₖ`. -/
def Aset (k : Fin 3) : Set Sph := {w | Wt w (vS k) = 0 → 1 / 2 < gk k (Wt w)}

/-- `N = ⋂ₖ Aset k`. -/
def Nset : Set Sph := {w | ∀ k, Wt w (vS k) = 0 → 1 / 2 < gk k (Wt w)}

theorem isOpen_Aset (k : Fin 3) : IsOpen (Aset k) := by
  have : Aset k = ({w : Sph | Wt w (vS k) = 0} ∩ {w | gk k (Wt w) ≤ 1 / 2})ᶜ := by
    ext w; simp only [Aset, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, not_and, not_le]
  rw [this, isOpen_compl_iff]
  have hW : Continuous fun w : Sph => Wt w := continuous_Wt.comp continuous_subtype_val
  exact (isClosed_eq ((continuous_apply _).comp hW) continuous_const).inter
    (isClosed_le ((continuous_gk k).comp hW) continuous_const)

theorem Nset_eq : Nset = Aset 0 ∩ (Aset 1 ∩ Aset 2) := by
  ext w
  simp only [Nset, Aset, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption

theorem Kset_subset_Nset : Kset ⊆ Nset := by
  intro w hw k hk
  obtain ⟨I, hI, h0⟩ := hw k hk
  obtain ⟨j, rfl⟩ := fk_surj k I hI
  rw [gk_eq_one_of_zero k j h0]; norm_num

theorem not_mem_Aset_iff (k : Fin 3) (w : Sph) :
    w ∉ Aset k ↔ w ∈ Fk k ∧ gk k (Wt w) ≤ 1 / 2 := by
  simp [Aset, Fk]

theorem mem_intF_of_not_mem_Aset {k : Fin 3} {w : Sph} (h : w ∉ Aset k) : w ∈ intF k := by
  rw [not_mem_Aset_iff] at h
  exact mem_intF_of_gk_lt k (by linarith [h.2])

theorem Fk_inter {k k' : Fin 3} (h : k' ≠ k) {w : Sph} (hw : w ∈ intF k) : w ∉ Fk k' := by
  intro hm
  exact (hw (vS k') fun e => h (by simpa using e)).ne' hm

theorem Aset_union_Aset_inter (k : Fin 3) (k₁ k₂ : Fin 3) (h₁ : k₁ ≠ k) (h₂ : k₂ ≠ k) :
    Aset k ∪ (Aset k₁ ∩ Aset k₂) = univ := by
  ext w
  simp only [mem_union, mem_inter_iff, mem_univ, iff_true]
  by_cases hw : w ∈ Aset k
  · exact Or.inl hw
  · right
    have hi := mem_intF_of_not_mem_Aset hw
    exact ⟨fun h0 => absurd h0 (Fk_inter h₁ hi), fun h0 => absurd h0 (Fk_inter h₂ hi)⟩

theorem hk_sphere_mem_Kset (k : Fin 3) (s : D0) (hs : s ∈ sphereIn μ0) : hk k s ∈ Kset := by
  have h1 : ‖(s : Eu 2)‖ = 1 := hs
  obtain ⟨j, hj⟩ := (polyMap_eq_zero_iff (polyFrame_xk k) (norm_le_one s)).2 h1
  intro k' _
  by_cases hk' : k' = k
  · subst hk'
    exact ⟨fk k' j, fk_ne k' j, by rw [Wt_hk, hkW_fk, hj]⟩
  · exact ⟨vS k, fun e => hk' (by simpa using e.symm), by rw [Wt_hk]; exact hkW_vS k s⟩

theorem hk_mem_Aset_iff (k : Fin 3) (s : D0) : hk k s ∈ Aset k ↔ 1 / 2 < ‖(s : Eu 2)‖ := by
  simp only [Aset, mem_ofPred_eq, Wt_hk, hkW_vS, gk_hkW, forall_const]

theorem hk_mem_Aset_of_ne {k k' : Fin 3} (h : k' ≠ k) (s : D0) : hk k s ∈ Aset k' := by
  intro _
  obtain ⟨j, hj⟩ := vS_ne_fk_of_ne (Ne.symm h)
  have h0 : Wt (hk k s) (fk k' j) = 0 := by rw [hj, Wt_hk]; exact hkW_vS k s
  rw [gk_eq_one_of_zero k' j h0]; norm_num

/-! ### The radial push of the pentagonal facets -/

theorem gk_nonneg (k : Fin 3) {p : StackIdx → ℝ} (hp : IsBal stack univ p) (hk0 : p (vS k) = 0)
    : 0 ≤ gk k p := by
  obtain ⟨j, hj⟩ := fk_surj k (vS ((k + 1 : Fin 3))) (by fin_cases k <;> decide)
  have hu : ∑ j, (p ∘ fk k - cenk k) j = 0 := by
    have h1 := (isBal_comp_fk k hp hk0).2.2.1
    have h2 := (cenW_isBal (polyFrame_xk k).pos₁).2.2.1
    simp only [Pi.sub_apply, sum_sub_distrib, h1, h2, sub_self]
  by_contra hneg
  push Not at hneg
  have hall : ∀ j, 0 < (p ∘ fk k - cenk k) j := fun j => by
    have := (le_radG (cenk k) (p ∘ fk k - cenk k) j).trans_lt hneg
    rw [div_lt_iff₀ (cenk_pos k j), zero_mul] at this
    linarith
  have : 0 < ∑ j, (p ∘ fk k - cenk k) j := sum_pos (fun j _ => hall j) univ_nonempty
  linarith

theorem gk_le_one' (k : Fin 3) {p : StackIdx → ℝ} (hp : ∀ I, 0 ≤ p I) : gk k p ≤ 1 := by
  unfold gk radG
  refine (Finset.sup'_le_iff _ _).2 fun j _ => ?_
  rw [div_le_iff₀ (cenk_pos k j), one_mul]
  have := hp (fk k j)
  simp only [Pi.sub_apply, Function.comp_apply]
  linarith

theorem gk_eq_one_of_zero' (k : Fin 3) {p : StackIdx → ℝ} (hp : ∀ I, 0 ≤ p I) (j : Fin 6)
    (h : p (fk k j) = 0) : gk k p = 1 := by
  refine le_antisymm (gk_le_one' k hp) ?_
  have := le_radG (cenk k) (p ∘ fk k - cenk k) j
  simp only [Pi.sub_apply, Function.comp_apply, h, zero_sub, neg_neg,
    div_self (cenk_pos k j).ne'] at this
  exact this

theorem exists_zero_of_gk_eq_one (k : Fin 3) {p : StackIdx → ℝ} (h : gk k p = 1) :
    ∃ j, p (fk k j) = 0 := by
  obtain ⟨j, hj⟩ := exists_radG_eq (cenk k) (p ∘ fk k - cenk k)
  refine ⟨j, ?_⟩
  have : gk k p = -(p (fk k j) - cenk k j) / cenk k j := hj
  rw [h, eq_div_iff (cenk_pos k j).ne'] at this
  linarith

theorem gk_lt_one_of_mem_intF (k : Fin 3) {w : Sph} (hw : w ∈ intF k) : gk k (Wt w) < 1 := by
  obtain ⟨j, hj⟩ := exists_radG_eq (cenk k) (Wt w ∘ fk k - cenk k)
  have h1 := hw (fk k j) (fk_ne k j)
  change radG (cenk k) (Wt w ∘ fk k - cenk k) < 1
  rw [hj, div_lt_iff₀ (cenk_pos k j), one_mul]
  simp only [Pi.sub_apply, Function.comp_apply]
  linarith

/-- The push of the facet of `vₖ` at time `t`, on weight vectors. -/
def pushW (k : Fin 3) (t : unitInterval) (w : StackIdx → ℝ) : StackIdx → ℝ :=
  extk k (cenk k + pushFactor t (gk k w) • (w ∘ fk k - cenk k))

theorem continuous_pushW (k : Fin 3) :
    Continuous fun q : unitInterval × (StackIdx → ℝ) => pushW k q.1 q.2 := by
  have h1 : Continuous fun q : unitInterval × (StackIdx → ℝ) => pushFactor q.1 (gk k q.2) := by
    have := continuous_pushFactor.comp (continuous_fst.prodMk ((continuous_gk k).comp
      (continuous_snd (X := unitInterval) (Y := StackIdx → ℝ))))
    exact this.congr fun q => rfl
  have h0 : Continuous fun w : StackIdx → ℝ => w ∘ fk k := continuous_pi fun j => continuous_apply _
  have h2 : Continuous fun q : unitInterval × (StackIdx → ℝ) => q.2 ∘ fk k - cenk k := by
    refine Continuous.sub ?_ continuous_const
    exact h0.comp continuous_snd
  have h3 : Continuous fun q : unitInterval × (StackIdx → ℝ) =>
      cenk k + pushFactor q.1 (gk k q.2) • (q.2 ∘ fk k - cenk k) :=
    continuous_const.add (h1.smul h2)
  exact (continuous_extk k).comp h3

theorem pushW_comp (k : Fin 3) (t : unitInterval) (w : StackIdx → ℝ) :
    pushW k t w ∘ fk k = cenk k + pushFactor t (gk k w) • (w ∘ fk k - cenk k) :=
  funext fun j => extk_fk k _ j

theorem pushW_vS (k : Fin 3) (t : unitInterval) (w : StackIdx → ℝ) : pushW k t w (vS k) = 0 :=
  extk_vS k _

theorem pushW_eq_self (k : Fin 3) (t : unitInterval) {w : StackIdx → ℝ} (hw : w (vS k) = 0)
    (hg : gk k w = 1) : pushW k t w = w := by
  rw [pushW, hg, pushFactor_of_one, one_smul, add_sub_cancel, extk_comp k hw]

theorem pushW_zero (k : Fin 3) {w : StackIdx → ℝ} (hw : w (vS k) = 0) : pushW k 0 w = w := by
  rw [pushW, pushFactor_zero, one_smul, add_sub_cancel, extk_comp k hw]

theorem gk_pushW (k : Fin 3) (t : unitInterval) {w : StackIdx → ℝ} (hw : ∀ I, 0 ≤ w I) :
    gk k (pushW k t w) = pushFactor t (gk k w) * gk k w := by
  have hlam : 0 ≤ pushFactor t (gk k w) := zero_le_one.trans (one_le_pushFactor t (gk_le_one' k hw))
  rw [gk, pushW_comp, add_sub_cancel_left, radG_smul _ _ hlam]
  rfl

theorem pushW_isBal (k : Fin 3) (t : unitInterval) {w : StackIdx → ℝ} (hw : IsBal stack univ w)
    (h0 : w (vS k) = 0) : IsBal stack univ (pushW k t w) := by
  have hb := isBal_comp_fk k hw h0
  have hc := cenW_isBal (polyFrame_xk k).pos₁
  have hu : w ∘ fk k - cenk k ∈ depSub (xk k) univ := sub_mem_depSub hb hc
  have hg1 := gk_le_one' k hw.1
  have hlam1 := pushFactor_mul_le t hg1
  have hlam : 0 ≤ pushFactor t (gk k w) := zero_le_one.trans (one_le_pushFactor t hg1)
  refine isBal_extk k (isBal_of_sub_mem hc ?_ fun j => ?_)
  · rw [add_sub_cancel_left]; exact (depSub (xk k) univ).smul_mem _ hu
  · have h1 := le_radG (cenk k) (w ∘ fk k - cenk k) j
    rw [div_le_iff₀ (cenk_pos k j)] at h1
    change 0 ≤ cenk k j + pushFactor t (gk k w) * (w (fk k j) - cenk k j)
    have h2 : -(w (fk k j) - cenk k j) ≤ gk k w * cenk k j := h1
    have h3 := cenk_pos k j
    nlinarith

/-- The deformation of `∂P_s`, on weight vectors: push the first pentagonal facet containing the
point, fix the points outside the pentagonal facets. -/
def rhoW (t : unitInterval) (w : StackIdx → ℝ) : StackIdx → ℝ :=
  if w (vS 0) = 0 then pushW 0 t w else if w (vS 1) = 0 then pushW 1 t w else
    if w (vS 2) = 0 then pushW 2 t w else w

theorem rhoW_eq_pushW (t : unitInterval) {w : StackIdx → ℝ} (hw : IsBal stack univ w)
    {k : Fin 3} (hk : w (vS k) = 0) : rhoW t w = pushW k t w := by
  have key : ∀ k' : Fin 3, w (vS k') = 0 → k' ≠ k → pushW k' t w = pushW k t w := by
    intro k' hk' hne
    obtain ⟨j, hj⟩ := vS_ne_fk_of_ne hne
    obtain ⟨j', hj'⟩ := vS_ne_fk_of_ne (Ne.symm hne)
    rw [pushW_eq_self k' t hk' (gk_eq_one_of_zero' k' hw.1 j' (by rw [hj']; exact hk)),
      pushW_eq_self k t hk (gk_eq_one_of_zero' k hw.1 j (by rw [hj]; exact hk'))]
  unfold rhoW
  split_ifs with h0 h1 h2
  · by_cases e : (0 : Fin 3) = k
    · subst e; rfl
    · exact key 0 h0 e
  · by_cases e : (1 : Fin 3) = k
    · subst e; rfl
    · exact key 1 h1 e
  · by_cases e : (2 : Fin 3) = k
    · subst e; rfl
    · exact key 2 h2 e
  · exfalso; fin_cases k <;> simp_all

theorem rhoW_of_forall (t : unitInterval) {w : StackIdx → ℝ} (h : ∀ k, w (vS k) ≠ 0) :
    rhoW t w = w := by
  simp [rhoW, h]

theorem rhoW_isBal (t : unitInterval) {w : StackIdx → ℝ} (hw : IsBal stack univ w) :
    IsBal stack univ (rhoW t w) := by
  by_cases h : ∃ k, w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    rw [rhoW_eq_pushW t hw hk]; exact pushW_isBal k t hw hk
  · push Not at h; rw [rhoW_of_forall t h]; exact hw

theorem exists_rhoW_zero (t : unitInterval) {w : StackIdx → ℝ} (hw : IsBal stack univ w)
    (hz : ∃ I, w I = 0) : ∃ I, rhoW t w I = 0 := by
  by_cases h : ∃ k, w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    exact ⟨vS k, by rw [rhoW_eq_pushW t hw hk]; exact pushW_vS k t w⟩
  · push Not at h; rw [rhoW_of_forall t h]; exact hz

/-- The points outside the open pentagonal facets. -/
def Cset : Set Sph := {w | ∀ k, Wt w (vS k) = 0 → gk k (Wt w) = 1}

theorem Cset_eq : Cset = ⋂ k, (intF k)ᶜ := by
  ext w
  simp only [Cset, mem_ofPred_eq, mem_iInter, mem_compl_iff]
  constructor
  · intro h k hk
    exact (gk_lt_one_of_mem_intF k hk).ne (h k (intF_subset k hk))
  · intro h k hk
    by_contra hne
    exact h k (mem_intF_of_gk_lt k (lt_of_le_of_ne (gk_le_one k w) hne))

theorem isClosed_Cset : IsClosed Cset := by
  rw [Cset_eq]; exact isClosed_iInter fun k => (isOpen_intF k).isClosed_compl

theorem rhoW_of_Cset (t : unitInterval) {w : Sph} (hw : w ∈ Cset) : rhoW t (Wt w) = Wt w := by
  by_cases h : ∃ k, Wt w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    rw [rhoW_eq_pushW t (Wt_isBal w.1) hk, pushW_eq_self k t hk (hw k hk)]
  · push Not at h; exact rhoW_of_forall t h

theorem continuous_rhoW :
    Continuous fun q : unitInterval × Sph => rhoW q.1 (Wt q.2) := by
  have hW : Continuous fun q : unitInterval × Sph => Wt q.2 :=
    continuous_Wt.comp (continuous_subtype_val.comp continuous_snd)
  have hF (k : Fin 3) : ContinuousOn (fun q : unitInterval × Sph => rhoW q.1 (Wt q.2))
      (univ ×ˢ Fk k) := by
    refine ContinuousOn.congr ((continuous_pushW k).comp (continuous_fst.prodMk hW)).continuousOn
      fun q hq => ?_
    exact rhoW_eq_pushW q.1 (Wt_isBal q.2.1) hq.2
  have hC : ContinuousOn (fun q : unitInterval × Sph => rhoW q.1 (Wt q.2)) (univ ×ˢ Cset) :=
    hW.continuousOn.congr fun q hq => rhoW_of_Cset q.1 hq.2
  have hcl (s : Set Sph) (hs : IsClosed s) : IsClosed (univ ×ˢ s : Set (unitInterval × Sph)) :=
    isClosed_univ.prod hs
  have hall : ContinuousOn (fun q : unitInterval × Sph => rhoW q.1 (Wt q.2))
      (univ ×ˢ Fk 0 ∪ univ ×ˢ Fk 1 ∪ univ ×ˢ Fk 2 ∪ univ ×ˢ Cset) := by
    have h01 := (hF 0).union_of_isClosed (hF 1) (hcl _ (isClosed_Fk 0)) (hcl _ (isClosed_Fk 1))
    have c01 := (hcl _ (isClosed_Fk 0)).union (hcl _ (isClosed_Fk 1))
    have h012 := h01.union_of_isClosed (hF 2) c01 (hcl _ (isClosed_Fk 2))
    exact h012.union_of_isClosed hC (c01.union (hcl _ (isClosed_Fk 2))) (hcl _ isClosed_Cset)
  have hu : (univ ×ˢ Fk 0 ∪ univ ×ˢ Fk 1 ∪ univ ×ˢ Fk 2 ∪ univ ×ˢ Cset :
      Set (unitInterval × Sph)) = univ := by
    ext ⟨t, w⟩
    simp only [mem_union, mem_prod, mem_univ, true_and, iff_true]
    by_cases h : ∃ k, w ∈ Fk k ∧ gk k (Wt w) ≠ 1
    · obtain ⟨k, hk, -⟩ := h
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
    · push Not at h; exact Or.inr h
  rw [hu] at hall
  exact continuousOn_univ.mp hall

/-- **The deformation of `∂P_s`** pushing each pentagonal facet radially from its centre. -/
def rhoH : C(unitInterval × Sph, Sph) :=
  ⟨fun q => ⟨toDisk (rhoW q.1 (Wt q.2)) (rhoW_isBal q.1 (Wt_isBal q.2.1)), (mem_Sph_iff _).2 (by
      rw [Wt_toDisk]; exact exists_rhoW_zero q.1 (Wt_isBal q.2.1) (exists_Wt_zero q.2))⟩,
    ((continuous_toDisk continuous_rhoW fun q => rhoW_isBal q.1 (Wt_isBal q.2.1)).subtype_mk _)⟩

theorem Wt_rhoH (t : unitInterval) (w : Sph) : Wt (rhoH (t, w)) = rhoW t (Wt w) :=
  Wt_toDisk _ (rhoW_isBal t (Wt_isBal w.1))

theorem rhoH_zero (w : Sph) : rhoH (0, w) = w := by
  refine Subtype.ext (Wt_injective ?_)
  rw [Wt_rhoH]
  by_cases h : ∃ k, Wt w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    rw [rhoW_eq_pushW 0 (Wt_isBal w.1) hk, pushW_zero k hk]
  · push Not at h; exact rhoW_of_forall 0 h

theorem rhoH_of_Kset (t : unitInterval) {w : Sph} (hw : w ∈ Kset) : rhoH (t, w) = w := by
  refine Subtype.ext (Wt_injective ?_)
  rw [Wt_rhoH]
  by_cases h : ∃ k, Wt w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    obtain ⟨I, hI, h0⟩ := hw k hk
    obtain ⟨j, rfl⟩ := fk_surj k I hI
    rw [rhoW_eq_pushW t (Wt_isBal w.1) hk,
      pushW_eq_self k t hk (gk_eq_one_of_zero' k (Wt_isBal w.1).1 j h0)]
  · push Not at h; exact rhoW_of_forall t h

theorem rhoH_mem_Nset (t : unitInterval) {w : Sph} (hw : w ∈ Nset) : rhoH (t, w) ∈ Nset := by
  intro k' hk'
  rw [Wt_rhoH] at hk' ⊢
  have hb := Wt_isBal w.1
  by_cases h : ∃ k, Wt w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    rw [rhoW_eq_pushW t hb hk] at hk' ⊢
    have hpb := pushW_isBal k t hb hk
    by_cases e : k' = k
    · subst e
      rw [gk_pushW k' t hb.1]
      have h1 := hw k' hk
      have h2 := one_le_pushFactor t (gk_le_one' k' hb.1)
      nlinarith
    · obtain ⟨j, hj⟩ := vS_ne_fk_of_ne (Ne.symm e)
      rw [gk_eq_one_of_zero' k' hpb.1 j (by rw [hj]; exact pushW_vS k t _)]; norm_num
  · push Not at h
    rw [rhoW_of_forall t h] at hk' ⊢
    exact hw k' hk'

theorem rhoH_one_mem_Kset {w : Sph} (hw : w ∈ Nset) : rhoH (1, w) ∈ Kset := by
  intro k' hk'
  rw [Wt_rhoH] at hk' ⊢
  have hb := Wt_isBal w.1
  by_cases h : ∃ k, Wt w (vS k) = 0
  · obtain ⟨k, hk⟩ := h
    rw [rhoW_eq_pushW 1 hb hk] at hk' ⊢
    have hg : gk k (pushW k 1 (Wt w)) = 1 := by
      rw [gk_pushW k 1 hb.1]; exact pushFactor_one_mul (hw k hk)
    obtain ⟨j, hj⟩ := exists_zero_of_gk_eq_one k hg
    by_cases e : k' = k
    · subst e; exact ⟨fk k' j, fk_ne k' j, hj⟩
    · exact ⟨vS k, fun e' => e (by simpa using e'.symm), pushW_vS k 1 _⟩
  · push Not at h
    exact absurd (by rw [rhoW_of_forall 1 h] at hk'; exact hk') (h k')

/-! ### The sphere minus a point is contractible -/

section Contract

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : F → ℝ} (hμ : IsDiskGauge μ)
  (p : sphereIn μ)

include hμ in
theorem sub_ne_zero_of_ne {w : sphereIn μ} (hw : w ≠ p) (t : unitInterval) :
    (1 - (t : ℝ)) • ((w : Disk μ) : F) - (t : ℝ) • ((p : Disk μ) : F) ≠ 0 := by
  intro h
  have hw1 : μ ((w : Disk μ) : F) = 1 := w.2
  have hp1 : μ ((p : Disk μ) : F) = 1 := p.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have he : (1 - (t : ℝ)) • ((w : Disk μ) : F) = (t : ℝ) • ((p : Disk μ) : F) := sub_eq_zero.1 h
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · rw [h1, sub_self, zero_smul, one_smul] at he
    rw [← he, hμ.map_zero] at hp1; exact zero_ne_one hp1
  · have hne : (1 - (t : ℝ)) ≠ 0 := by linarith
    have hw' : ((w : Disk μ) : F) = ((t : ℝ) / (1 - t)) • ((p : Disk μ) : F) := by
      rw [div_eq_inv_mul, mul_smul, ← he, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hc : (t : ℝ) / (1 - t) = 1 := by
      have := congrArg μ hw'
      rw [hμ.smul (div_nonneg ht0 (by linarith)), hw1, hp1, mul_one] at this
      exact this.symm
    rw [hc, one_smul] at hw'
    exact hw (Subtype.ext (Subtype.ext hw'))

/-- The normalization of a nonzero vector onto the boundary sphere. -/
def normS (v : F) (hv : v ≠ 0) : sphereIn μ :=
  ⟨⟨(μ v)⁻¹ • v, by
      change μ _ ≤ 1
      rw [hμ.smul (inv_nonneg.2 (hμ.nonneg v)), inv_mul_cancel₀ (hμ.pos hv).ne']⟩, by
    change μ _ = 1
    rw [hμ.smul (inv_nonneg.2 (hμ.nonneg v)), inv_mul_cancel₀ (hμ.pos hv).ne']⟩

include hμ in
/-- **The boundary sphere minus a point is contractible.** -/
theorem contractibleSpace_compl (p : sphereIn μ) :
    ContractibleSpace ({p}ᶜ : Set (sphereIn μ)) := by
  rw [contractible_iff_id_nullhomotopic]
  have hne : ∀ q : unitInterval × ({p}ᶜ : Set (sphereIn μ)),
      (1 - (q.1 : ℝ)) • (((q.2 : sphereIn μ) : Disk μ) : F) - (q.1 : ℝ) • ((p : Disk μ) : F) ≠ 0 :=
    fun q => sub_ne_zero_of_ne hμ p q.2.2 q.1
  have hv : Continuous fun q : unitInterval × ({p}ᶜ : Set (sphereIn μ)) =>
      (1 - (q.1 : ℝ)) • (((q.2 : sphereIn μ) : Disk μ) : F) - (q.1 : ℝ) • ((p : Disk μ) : F) := by
    fun_prop
  have hμc : Continuous fun q : unitInterval × ({p}ᶜ : Set (sphereIn μ)) =>
      μ ((1 - (q.1 : ℝ)) • (((q.2 : sphereIn μ) : Disk μ) : F) - (q.1 : ℝ) • ((p : Disk μ) : F)) :=
    hμ.continuous.comp hv
  have hp1 : μ ((p : Disk μ) : F) = 1 := p.2
  have hnp : ∀ q : unitInterval × ({p}ᶜ : Set (sphereIn μ)), normS hμ _ (hne q) ≠ p := by
    intro q h
    have hw1 : μ (((q.2 : sphereIn μ) : Disk μ) : F) = 1 := q.2.1.2
    set v := (1 - (q.1 : ℝ)) • (((q.2 : sphereIn μ) : Disk μ) : F) - (q.1 : ℝ) • ((p : Disk μ) : F)
    have hμv := hμ.pos (hne q)
    have hv : v = μ v • ((p : Disk μ) : F) := by
      have := congrArg (fun x : sphereIn μ => ((x : Disk μ) : F)) h
      simp only [normS] at this
      rw [← this, smul_smul, mul_inv_cancel₀ hμv.ne', one_smul]
    have he : (1 - (q.1 : ℝ)) • (((q.2 : sphereIn μ) : Disk μ) : F) =
        (μ v + q.1) • ((p : Disk μ) : F) := by
      rw [add_smul, ← hv]; simp [v]
    have ht0 := q.1.2.1
    have ht1 := q.1.2.2
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · rw [h1, sub_self, zero_smul] at he
      have hp0 : ((p : Disk μ) : F) = 0 := by
        rcases smul_eq_zero.1 he.symm with h2 | h2
        · linarith
        · exact h2
      rw [hp0, hμ.map_zero] at hp1; exact zero_ne_one hp1
    · have hne1 : (1 - (q.1 : ℝ)) ≠ 0 := by linarith
      have hw' : (((q.2 : sphereIn μ) : Disk μ) : F) =
          ((μ v + q.1) / (1 - q.1)) • ((p : Disk μ) : F) := by
        rw [div_eq_inv_mul, mul_smul, ← he, smul_smul, inv_mul_cancel₀ hne1, one_smul]
      have hc : (μ v + q.1) / (1 - q.1) = 1 := by
        have := congrArg μ hw'
        rw [hμ.smul (div_nonneg (by linarith) (by linarith)), hw1, hp1, mul_one] at this
        exact this.symm
      rw [hc, one_smul] at hw'
      exact q.2.2 (Subtype.ext (Subtype.ext hw'))
  let H : C(unitInterval × ({p}ᶜ : Set (sphereIn μ)), ({p}ᶜ : Set (sphereIn μ))) :=
    ⟨fun q => ⟨normS hμ _ (hne q), hnp q⟩,
      ((((hμc.inv₀ fun q => (hμ.pos (hne q)).ne').smul hv).subtype_mk _).subtype_mk _).subtype_mk _⟩
  have hp0 : -((p : Disk μ) : F) ≠ 0 := by
    intro h; rw [neg_eq_zero] at h; rw [h, hμ.map_zero] at hp1; exact zero_ne_one hp1
  have hy : normS hμ _ hp0 ≠ p := by
    intro h
    have := congrArg (fun x : sphereIn μ => ((x : Disk μ) : F)) h
    simp only [normS] at this
    have hpos := hμ.pos hp0
    have h2 : (1 + (μ (-((p : Disk μ) : F)))⁻¹) • ((p : Disk μ) : F) = 0 := by
      rw [add_smul, one_smul]
      nth_rewrite 1 [← this]
      rw [smul_neg, neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have : 0 < 1 + (μ (-((p : Disk μ) : F)))⁻¹ := by positivity
      linarith
    · rw [h3, hμ.map_zero] at hp1; exact zero_ne_one hp1
  refine ⟨⟨normS hμ _ hp0, hy⟩, ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩⟩
  · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    have hx1 : μ (((x : sphereIn μ) : Disk μ) : F) = 1 := x.1.2
    simp [H, normS, hx1]
  · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    simp [H, normS]

end Contract

end SphericalRips.StackTrans
