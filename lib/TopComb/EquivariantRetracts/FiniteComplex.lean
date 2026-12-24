module

public import TopComb.EquivariantRetracts.Characterization
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler
public import TopComb.TransformationGroups.ToralSubgroups

/-!
# Finite `G`-complexes are `G`-ENRs

T. tom Dieck, *Transformation Groups*, II (8.12), p. 159: for a compact Lie group `G`, a finite
`G`-complex is a `G`-ENR (`TopComb.FiniteGComplex.isGENR`). A finite `G`-complex is compact,
metrizable and finite-dimensional, with finitely many orbit types. It contracts locally to its
orbits: near a point of the `(n-1)`-skeleton, first push the open `n`-cells radially into the
`(n-1)`-skeleton and then use the contraction there; near a point `g • φ(x₀)` of an open cell
`G/H × int Dⁿ`, use the straight line to `x₀` in `Dⁿ`.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace unitInterval

namespace TopComb

universe u v w

/-! ### Images of compact metrizable spaces -/

/-- A Hausdorff space which is a continuous image of a compact second countable space is second
countable. -/
theorem secondCountableTopology_of_surjective {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [TopologicalSpace X] [T2Space X] {f : K → X} (hf : Continuous f)
    (hs : Function.Surjective f) : SecondCountableTopology X := by
  classical
  have hcl : IsClosedMap f := hf.isClosedMap
  let B : Finset (countableBasis K) → Set X := fun s ↦ (f '' (⋃ U ∈ s, (U : Set K))ᶜ)ᶜ
  have hUo : ∀ s : Finset (countableBasis K), IsOpen (⋃ U ∈ s, (U : Set K)) := fun s ↦
    isOpen_biUnion fun U _ ↦ isOpen_of_mem_countableBasis U.2
  have hB : IsTopologicalBasis (range B) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x V hx hV ↦ ?_
    · rintro _ ⟨s, rfl⟩
      exact (hcl _ (hUo s).isClosed_compl).isOpen_compl
    · have hK : IsCompact (f ⁻¹' {x}) := (isClosed_singleton.preimage hf).isCompact
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover
        (fun U : {U : countableBasis K // (U : Set K) ⊆ f ⁻¹' V} ↦ ((U : countableBasis K) : Set K))
        (fun U ↦ isOpen_of_mem_countableBasis U.1.2) (fun z hz ↦ by
          have hz' : z ∈ f ⁻¹' V := by
            rw [mem_preimage, show f z = x from hz]
            exact hx
          obtain ⟨U, hU, hzU, hUV⟩ := (isBasis_countableBasis K).exists_subset_of_mem_open hz'
            (hV.preimage hf)
          exact mem_iUnion.2 ⟨⟨⟨U, hU⟩, hUV⟩, hzU⟩)
      refine ⟨_, ⟨t.image Subtype.val, rfl⟩, ?_, ?_⟩
      · rintro ⟨z, hz, hzx⟩
        obtain ⟨U, hU, hzU⟩ := mem_iUnion₂.1 (ht hzx)
        exact hz (mem_iUnion₂.2 ⟨U, Finset.mem_image_of_mem _ hU, hzU⟩)
      · intro y hy
        by_contra hyV
        obtain ⟨z, rfl⟩ := hs y
        refine hy ⟨z, fun hz ↦ ?_, rfl⟩
        obtain ⟨U, hU, hzU⟩ := mem_iUnion₂.1 hz
        obtain ⟨U', -, rfl⟩ := Finset.mem_image.1 hU
        exact hyV (U'.2 hzU)
  exact hB.secondCountableTopology (countable_range B)

/-! ### The radial push in a cell attachment -/

/-- The factor `φ(r)` with `φ(r) r = 1` for `1/2 ≤ r ≤ 1` and `φ(r) = 1` for `r ≥ 1`. -/
private noncomputable def pushFactor (r : ℝ) : ℝ := (max (1 / 2) (min 1 r))⁻¹

private theorem continuous_pushFactor : Continuous pushFactor := by
  refine (by fun_prop : Continuous fun r : ℝ ↦ max (1 / 2) (min 1 r)).inv₀ fun r ↦ ?_
  exact (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'

private theorem pushFactor_mul_le {r : ℝ} (hr : r ≤ 1) : pushFactor r * r ≤ 1 := by
  rw [pushFactor, min_eq_right hr]
  have h : (0 : ℝ) < max (1 / 2) r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

private theorem pushFactor_mul_eq {r : ℝ} (hr : r ≤ 1) (hr' : 1 / 2 ≤ r) :
    pushFactor r * r = 1 := by
  rw [pushFactor, min_eq_right hr, max_eq_right hr']
  exact inv_mul_cancel₀ (by linarith)

private theorem pushFactor_pos (r : ℝ) : 0 < pushFactor r :=
  inv_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

/-- The radial push `((1 - t) + t φ(‖x‖)) x` of the disk. -/
private noncomputable def diskPush (n : ℕ) (p : I × CubeDisk n) : CubeDisk n :=
  ⟨((1 - (p.1 : ℝ)) + p.1 * pushFactor ‖(p.2 : Fin n → ℝ)‖) • (p.2 : Fin n → ℝ), by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hx := CubeDisk.norm_le_one p.2
    have h2 := pushFactor_mul_le hx
    have h3 := pushFactor_pos ‖(p.2 : Fin n → ℝ)‖
    have h4 : 0 ≤ (1 - (p.1 : ℝ)) + p.1 * pushFactor ‖(p.2 : Fin n → ℝ)‖ := by
      have := mul_nonneg h0 h3.le
      linarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h4]
    nlinarith [mul_le_mul_of_nonneg_left h2 h0]⟩

private theorem continuous_diskPush (n : ℕ) : Continuous (diskPush n) := by
  have := continuous_pushFactor
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul (this.comp (continuous_norm.comp
      (continuous_subtype_val.comp continuous_snd))))).smul
        (continuous_subtype_val.comp continuous_snd)

private theorem diskPush_zero {n : ℕ} (x : CubeDisk n) : diskPush n (0, x) = x :=
  Subtype.ext (by simp [diskPush])

private theorem diskPush_sphere {n : ℕ} (t : I) {x : CubeDisk n}
    (hx : ‖(x : Fin n → ℝ)‖ = 1) : diskPush n (t, x) = x :=
  Subtype.ext (by
    have h : pushFactor 1 = 1 := by simpa using pushFactor_mul_eq (r := 1) le_rfl (by norm_num)
    simp [diskPush, hx, h])

private theorem norm_diskPush_one {n : ℕ} {x : CubeDisk n}
    (hx : 1 / 2 ≤ ‖(x : Fin n → ℝ)‖) : ‖(diskPush n (1, x) : Fin n → ℝ)‖ = 1 := by
  have h3 := pushFactor_pos ‖(x : Fin n → ℝ)‖
  simp only [diskPush, Icc.coe_one, sub_self, one_mul, zero_add]
  rw [norm_smul, Real.norm_of_nonneg h3.le]
  exact pushFactor_mul_eq (CubeDisk.norm_le_one x) hx

section Attachment

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {A B : Set X} {n : ℕ}

/-- **The radial push.** If `B` arises from the closed set `A` by attaching equivariant `n`-cells,
then there is an equivariant homotopy `D` of `B`, starting at the identity and relative to `A`,
which at time `1` maps the complement of the parts `|x| < 1/2` of the cells to `A`. -/
theorem GCellAttachment.exists_radialPush [ContinuousSMul G X]
    (c : GCellAttachment.{u, v, w} G A B n) (hA : IsClosed A) :
    ∃ D : I × X → X, ContinuousOn D (univ ×ˢ B) ∧
      (∀ (g : G) t, ∀ b ∈ B, D (t, g • b) = g • D (t, b)) ∧ (∀ t, ∀ x ∈ A, D (t, x) = x) ∧
      (∀ b ∈ B, D (0, b) = b) ∧ (∀ t, ∀ b ∈ B, D (t, b) ∈ B) ∧
      ∀ b ∈ B, (∀ j, ¬ ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ ≤ 1 / 2 ∧
        g • c.charMap j x = b) → D (1, b) ∈ A := by
  obtain ⟨D, hDc, hDG, hDA, hDcell⟩ := c.exists_extend_prod hA (W := I) (fun p ↦ p.2)
    continuous_snd.continuousOn (fun _ _ _ _ ↦ rfl)
    (fun j ↦ (c.charMap j).comp ⟨diskPush n, continuous_diskPush n⟩)
    (fun j h hh p ↦ c.smul_charMap j h hh _)
    (fun j t x hx ↦ congrArg (c.charMap j) (diskPush_sphere t hx))
  refine ⟨D, hDc, hDG, hDA, fun b hb ↦ ?_, fun t b hb ↦ ?_, fun b hb hbj ↦ ?_⟩
  · by_cases hbA : b ∈ A
    · exact hDA 0 b hbA
    · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [hDcell]
      exact congrArg (fun y ↦ g • c.charMap j y) (diskPush_zero x)
  · by_cases hbA : b ∈ A
    · rw [hDA t b hbA]
      exact hb
    · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [hDcell]
      exact c.smul_charMap_mem j g _
  · by_cases hbA : b ∈ A
    · rw [hDA 1 b hbA]
      exact hbA
    · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [hDcell]
      refine c.smul_mem_base g _ (c.charMap_mem_base j _ (norm_diskPush_one ?_))
      by_contra h
      exact hbj j ⟨g, x, (not_le.1 h).le, rfl⟩

/-- A subset `S` of a `G`-space contracts locally to its orbits: relative version of
`TopComb.IsLocallyOrbitContractible` for a subset of an ambient `G`-space. -/
def IsLocallyOrbitContractibleOn (G : Type v) [Group G] [MulAction G X] (S : Set X) : Prop :=
  ∀ y ∈ S, ∀ O : Set X, IsOpen O → (∀ g : G, ∀ z ∈ O, g • z ∈ O) → y ∈ O →
    ∃ (W : Set X) (h : X × I → X), IsOpen W ∧ (∀ g : G, ∀ z ∈ W, g • z ∈ W) ∧ y ∈ W ∧
      ContinuousOn h ((W ∩ S) ×ˢ univ) ∧ (∀ w ∈ W ∩ S, ∀ t, h (w, t) ∈ O ∩ S) ∧
      (∀ w ∈ W ∩ S, h (w, 0) = w) ∧ (∀ w ∈ W ∩ S, h (w, 1) ∈ orbit G y) ∧
      (∀ z ∈ orbit G y, ∀ t, h (z, t) = z) ∧
      ∀ g : G, ∀ w ∈ W ∩ S, ∀ t, h (g • w, t) = g • h (w, t)

omit [TopologicalSpace G] in
theorem isLocallyOrbitContractibleOn_univ_iff :
    IsLocallyOrbitContractibleOn G (univ : Set X) ↔ IsLocallyOrbitContractible G X := by
  simp only [IsLocallyOrbitContractibleOn, IsLocallyOrbitContractible, inter_univ, mem_univ,
    forall_true_left]

omit [TopologicalSpace G] in
/-- The points of a relatively open invariant part `V` of a closed invariant set `B` whose path
under an equivariant homotopy stays in an open set form the trace on `B` of an open invariant
set. -/
private theorem exists_isOpen_inter_eq {B V O : Set X} (hB : IsClosed B)
    (hBG : ∀ g : G, ∀ x ∈ B, g • x ∈ B) (hBV : IsClosed (B \ V)) (hVB : V ⊆ B)
    (hVG : ∀ g : G, ∀ x ∈ V, g • x ∈ V) {h : X × I → X} (hc : ContinuousOn h (V ×ˢ univ))
    (hhG : ∀ g : G, ∀ w ∈ V, ∀ t, h (g • w, t) = g • h (w, t)) (hO : IsOpen O)
    (hOG : ∀ g : G, ∀ x ∈ O, g • x ∈ O) :
    ∃ W : Set X, IsOpen W ∧ (∀ g : G, ∀ x ∈ W, g • x ∈ W) ∧
      W ∩ B = {w | w ∈ V ∧ ∀ t, h (w, t) ∈ O} := by
  set S : Set X := {w | w ∈ V ∧ ∀ t, h (w, t) ∈ O} with hS
  have hSG : ∀ g : G, ∀ x ∈ S, g • x ∈ S := fun g x hx ↦
    ⟨hVG g x hx.1, fun t ↦ by rw [hhG g x hx.1]; exact hOG g _ (hx.2 t)⟩
  have hc' : Continuous fun p : V × I ↦ h (p.1, p.2) :=
    hc.comp_continuous (by fun_prop) fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hSV : IsOpen {w : V | ∀ t, h (w, t) ∈ O} := by
    have : {w : V | ∀ t, h (w, t) ∈ O} = {w : V | ∀ t ∈ (univ : Set I), h (w, t) ∈ O} := by
      simp
    rw [this, isOpen_iff_mem_nhds]
    intro w hw
    exact isCompact_univ.eventually_forall_of_forall_eventually fun t ht ↦
      (hO.preimage hc').mem_nhds (hw t ht)
  obtain ⟨N, hN, hNS⟩ := isOpen_induced_iff.1 hSV
  have hSN : S = V ∩ N := by
    ext w
    refine ⟨fun hw ↦ ⟨hw.1, ?_⟩, fun hw ↦ ⟨hw.1, ?_⟩⟩
    · have : (⟨w, hw.1⟩ : V) ∈ Subtype.val ⁻¹' N := hNS ▸ hw.2
      exact this
    · have : (⟨w, hw.1⟩ : V) ∈ {w : V | ∀ t, h (w, t) ∈ O} := hNS ▸ hw.2
      exact this
  have hcl : IsClosed (B \ S) := by
    have : B \ S = (B \ V) ∪ (B ∩ Nᶜ) := by
      ext w
      simp only [hSN, mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
      tauto
    rw [this]
    exact hBV.union (hB.inter hN.isClosed_compl)
  refine ⟨(B \ S)ᶜ, hcl.isOpen_compl, fun g x hx hgx ↦ hx ⟨?_, fun h' ↦ hgx.2 (hSG g x h')⟩, ?_⟩
  · simpa using hBG g⁻¹ _ hgx.1
  · ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
    exact ⟨fun hw ↦ hw.1 hw.2, fun hw ↦ ⟨fun _ ↦ hw, hVB hw.1⟩⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- Near a point of an open cell, `B` contracts to the orbit along straight lines of the disk. -/
private theorem exists_contraction_openCell (c : GCellAttachment.{u, v, w} G A B n)
    (hA : IsClosed A) (hB : IsClosed B) (j : c.ι) {y : X} (hy : y ∈ c.openCell j) {O : Set X}
    (hO : IsOpen O) (hOG : ∀ g : G, ∀ z ∈ O, g • z ∈ O) (hyO : y ∈ O) :
    ∃ (W : Set X) (h : X × I → X), IsOpen W ∧ (∀ g : G, ∀ z ∈ W, g • z ∈ W) ∧ y ∈ W ∧
      ContinuousOn h ((W ∩ B) ×ˢ univ) ∧ (∀ w ∈ W ∩ B, ∀ t, h (w, t) ∈ O ∩ B) ∧
      (∀ w ∈ W ∩ B, h (w, 0) = w) ∧ (∀ w ∈ W ∩ B, h (w, 1) ∈ orbit G y) ∧
      (∀ z ∈ orbit G y, ∀ t, h (z, t) = z) ∧
      ∀ g : G, ∀ w ∈ W ∩ B, ∀ t, h (g • w, t) = g • h (w, t) := by
  let x₀ : CubeDisk n := (c.openCellCoord j y).2
  let L : CubeDisk n × I → CubeDisk n := fun p ↦
    ⟨(1 - (p.2 : ℝ)) • (p.1 : Fin n → ℝ) + (p.2 : ℝ) • (x₀ : Fin n → ℝ),
      convex_closedBall _ _ p.1.2 x₀.2 (by linarith [p.2.2.2]) p.2.2.1 (by ring)⟩
  have hL : Continuous L := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let h : X × I → X := fun p ↦ c.cellQuotMap j ((c.openCellCoord j p.1).1,
    L ((c.openCellCoord j p.1).2, p.2))
  have hq := c.continuousOn_openCellCoord hA j
  have hqc : ContinuousOn (fun p : X × I ↦ c.openCellCoord j p.1) (c.openCell j ×ˢ univ) :=
    hq.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hc : ContinuousOn h (c.openCell j ×ˢ univ) :=
    (c.continuous_cellQuotMap j).comp_continuousOn
      ((continuous_fst.comp_continuousOn hqc).prodMk (hL.comp_continuousOn
        ((continuous_snd.comp_continuousOn hqc).prodMk continuous_snd.continuousOn)))
  have hG : ∀ (g : G), ∀ w ∈ c.openCell j, ∀ t, h (g • w, t) = g • h (w, t) := fun g w hw t ↦ by
    simp only [h]
    rw [c.openCellCoord_smul hw, c.smul_cellQuotMap]
  have hcG : ∀ g : G, ∀ x ∈ c.openCell j, g • x ∈ c.openCell j := fun g x hx ↦
    c.smul_mem_openCell_iff.2 hx
  obtain ⟨W, hW, hWG, hWB⟩ := exists_isOpen_inter_eq hB (fun g x hx ↦ c.smul_mem (g := g) hx)
    (c.isClosed_diff_openCell hA j) (c.openCell_subset j) hcG hc hG hO hOG
  have hyh : ∀ t, h (y, t) = y := fun t ↦ by
    have : L (x₀, t) = x₀ := Subtype.ext (by
      change (1 - (t : ℝ)) • (x₀ : Fin n → ℝ) + (t : ℝ) • (x₀ : Fin n → ℝ) = x₀
      rw [← add_smul, sub_add_cancel, one_smul])
    change c.cellQuotMap j ((c.openCellCoord j y).1, L (x₀, t)) = y
    rw [this]
    exact c.cellQuotMap_openCellCoord hy
  have hWc : ∀ w ∈ W ∩ B, w ∈ c.openCell j ∧ ∀ t, h (w, t) ∈ O := fun w hw ↦ by
    rw [hWB] at hw
    exact hw
  refine ⟨W, h, hW, hWG, ?_, hc.mono (prod_mono (fun w hw ↦ (hWc w hw).1) subset_rfl),
    fun w hw t ↦ ⟨(hWc w hw).2 t, c.cellQuotMap_mem j _⟩, fun w hw ↦ ?_, fun w hw ↦ ?_, ?_,
    fun g w hw t ↦ hG g w (hWc w hw).1 t⟩
  · have : y ∈ W ∩ B := by
      rw [hWB]
      exact ⟨hy, fun t ↦ by rw [hyh]; exact hyO⟩
    exact this.1
  · have : L ((c.openCellCoord j w).2, 0) = (c.openCellCoord j w).2 := Subtype.ext (by simp [L])
    change c.cellQuotMap j ((c.openCellCoord j w).1, L ((c.openCellCoord j w).2, 0)) = w
    rw [this]
    exact c.cellQuotMap_openCellCoord (hWc w hw).1
  · have : L ((c.openCellCoord j w).2, 1) = x₀ := Subtype.ext (by simp [L])
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (c.openCellCoord j y).1 (c.openCellCoord j w).1
    refine ⟨g, ?_⟩
    change g • y = c.cellQuotMap j ((c.openCellCoord j w).1, L ((c.openCellCoord j w).2, 1))
    rw [this, ← hg]
    conv_lhs => rw [← c.cellQuotMap_openCellCoord hy, c.smul_cellQuotMap]
  · rintro _ ⟨g, rfl⟩ t
    exact (hG g y hy t).trans (congrArg (g • ·) (hyh t))

/-- **Attaching finitely many cells.** If `A` is closed and contracts locally to its orbits, then so
does a space `B` obtained from `A` by attaching finitely many equivariant `n`-cells. -/
theorem IsLocallyOrbitContractibleOn.of_gCellAttachment (h : IsLocallyOrbitContractibleOn G A)
    (c : GCellAttachment.{u, v, w} G A B n) [Finite c.ι] (hA : IsClosed A) (hB : IsClosed B) :
    IsLocallyOrbitContractibleOn G B := by
  classical
  intro y hyB O hO hOG hyO
  by_cases hyA : y ∈ A
  swap
  · obtain ⟨j, hj⟩ := c.exists_mem_openCell hyB hyA
    exact exists_contraction_openCell c hA hB j hj hO hOG hyO
  obtain ⟨W₀, h₀, hW₀, hW₀G, hyW₀, hc₀, hO₀, h₀0, h₀1, h₀y, h₀G⟩ := h y hyA O hO hOG hyO
  obtain ⟨D, hDc, hDG, hDA, hD0, hDB, hD1⟩ := c.exists_radialPush hA
  let P : c.ι → Set X := fun j ↦
    {b | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ ≤ 1 / 2 ∧ g • c.charMap j x = b}
  let V : Set X := B \ ⋃ j, P j
  have hPG : ∀ (g : G) j, ∀ x, g • x ∈ P j → x ∈ P j := by
    rintro g j x ⟨a, z, hz, hzx⟩
    exact ⟨g⁻¹ * a, z, hz, by rw [mul_smul, hzx, inv_smul_smul]⟩
  have hBG : ∀ g : G, ∀ x ∈ B, g • x ∈ B := fun g x hx ↦ c.smul_mem (g := g) hx
  have hVG : ∀ g : G, ∀ x ∈ V, g • x ∈ V := fun g x hx ↦ ⟨hBG g x hx.1, fun hg ↦ hx.2 (by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hg
    exact mem_iUnion.2 ⟨j, hPG g j x hj⟩)⟩
  have hVB : V ⊆ B := sdiff_subset
  have hBV : IsClosed (B \ V) := by
    have : B \ V = B ∩ ⋃ j, P j := by
      ext x
      simp only [V, mem_sdiff, mem_inter_iff]
      tauto
    rw [this]
    exact hB.inter (isClosed_iUnion_of_finite fun j ↦ c.isClosed_cellPart j (by norm_num))
  have hyV : y ∈ V := by
    refine ⟨hyB, fun hy ↦ ?_⟩
    obtain ⟨j, g, x, hx, hxy⟩ := mem_iUnion.1 hy
    have : ‖(x : Fin n → ℝ)‖ = 1 := (c.smul_charMap_mem_base_iff j g x).1 (hxy ▸ hyA)
    norm_num [this] at hx
  have hDV : ∀ b ∈ V, D (1, b) ∈ A := fun b hb ↦
    hD1 b hb.1 fun j hj ↦ hb.2 (mem_iUnion.2 ⟨j, hj⟩)
  -- the points whose radial push stays in `O` and ends in `W₀`
  have hDc1 : ContinuousOn (fun p : X × I ↦ D (p.2, p.1)) (V ×ˢ univ) :=
    hDc.comp continuous_swap.continuousOn fun p hp ↦ ⟨mem_univ _, hVB hp.1⟩
  have hDc2 : ContinuousOn (fun p : X × I ↦ D (1, p.1)) (V ×ˢ univ) :=
    hDc.comp (by fun_prop) fun p hp ↦ ⟨mem_univ _, hVB hp.1⟩
  obtain ⟨W₁, hW₁, hW₁G, hW₁B⟩ := exists_isOpen_inter_eq hB hBG hBV hVB hVG hDc1
    (fun g w hw t ↦ hDG g t w (hVB hw)) hO hOG
  obtain ⟨W₂, hW₂, hW₂G, hW₂B⟩ := exists_isOpen_inter_eq hB hBG hBV hVB hVG hDc2
    (fun g w hw t ↦ hDG g 1 w (hVB hw)) hW₀ hW₀G
  have hw1 : ∀ w ∈ (W₁ ∩ W₂) ∩ B, w ∈ V ∧ (∀ t, D (t, w) ∈ O) ∧ D (1, w) ∈ W₀ ∩ A := by
    intro w hw
    have h1 : w ∈ W₁ ∩ B := ⟨hw.1.1, hw.2⟩
    have h2 : w ∈ W₂ ∩ B := ⟨hw.1.2, hw.2⟩
    rw [hW₁B] at h1
    rw [hW₂B] at h2
    exact ⟨h1.1, h1.2, h2.2 0, hDV w h1.1⟩
  let s₁ : I → I := fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let s₂ : I → I := fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hs₁ : Continuous s₁ := continuous_projIcc.comp (by fun_prop)
  have hs₂ : Continuous s₂ := continuous_projIcc.comp (by fun_prop)
  let H : X × I → X := fun p ↦
    if (p.2 : ℝ) ≤ 1 / 2 then D (s₁ p.2, p.1) else h₀ (D (1, p.1), s₂ p.2)
  have hyO' : ∀ z ∈ orbit G y, ∀ t, H (z, t) = z := by
    rintro _ ⟨g, rfl⟩ t
    have h1 : g • y ∈ A := c.smul_mem_base g y hyA
    change H (g • y, t) = g • y
    simp only [H]
    split_ifs
    · exact hDA _ _ h1
    · rw [hDA _ _ h1]
      exact h₀y _ ⟨g, rfl⟩ _
  refine ⟨W₁ ∩ W₂, H, hW₁.inter hW₂, fun g z hz ↦ ⟨hW₁G g z hz.1, hW₂G g z hz.2⟩, ?_, ?_, ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_, hyO', fun g w hw t ↦ ?_⟩
  · have h1 : y ∈ W₁ ∩ B := by
      rw [hW₁B]
      exact ⟨hyV, fun t ↦ by rw [hDA t y hyA]; exact hyO⟩
    have h2 : y ∈ W₂ ∩ B := by
      rw [hW₂B]
      exact ⟨hyV, fun t ↦ by rw [hDA 1 y hyA]; exact hyW₀⟩
    exact ⟨h1.1, h2.1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous fun q : ((W₁ ∩ W₂ ∩ B) ×ˢ (univ : Set I) : Set (X × I)) ↦
      ((q.1.2 : I) : ℝ) := by fun_prop
    have h1 : Continuous fun q : ((W₁ ∩ W₂ ∩ B) ×ˢ (univ : Set I) : Set (X × I)) ↦
        D (s₁ q.1.2, q.1.1) :=
      hDc.comp_continuous (by fun_prop) fun q ↦ ⟨mem_univ _, q.2.1.2⟩
    have h2 : Continuous fun q : ((W₁ ∩ W₂ ∩ B) ×ˢ (univ : Set I) : Set (X × I)) ↦
        D (1, q.1.1) :=
      hDc.comp_continuous (by fun_prop) fun q ↦ ⟨mem_univ _, q.2.1.2⟩
    have h3 : Continuous fun q : ((W₁ ∩ W₂ ∩ B) ×ˢ (univ : Set I) : Set (X × I)) ↦
        h₀ (D (1, q.1.1), s₂ q.1.2) :=
      hc₀.comp_continuous (h2.prodMk (by fun_prop)) fun q ↦ ⟨(hw1 _ q.2.1).2.2, mem_univ _⟩
    refine Continuous.if_le h1 h3 hval continuous_const fun q hq ↦ ?_
    have e1 : s₁ q.1.2 = 1 := by
      simp only [s₁, hq]
      norm_num
    have e2 : s₂ q.1.2 = 0 := by
      simp only [s₂, hq]
      norm_num
    rw [e1, e2, h₀0 _ (hw1 _ q.2.1).2.2]
  · intro w hw t
    simp only [H]
    split_ifs
    · exact ⟨(hw1 w hw).2.1 _, hDB _ w hw.2⟩
    · exact ⟨(hO₀ _ (hw1 w hw).2.2 _).1, c.subset (hO₀ _ (hw1 w hw).2.2 _).2⟩
  · have e1 : s₁ 0 = 0 := by simp [s₁]
    have : H (w, 0) = D (s₁ 0, w) := ite_eq_left (by norm_num)
    rw [this, e1, hD0 w hw.2]
  · have e2 : s₂ 1 = 1 := by
      simp only [s₂, Icc.coe_one]
      norm_num
    have : H (w, 1) = h₀ (D (1, w), s₂ 1) := ite_eq_right (by norm_num)
    rw [this, e2]
    exact h₀1 _ (hw1 w hw).2.2
  · simp only [H]
    split_ifs
    · exact hDG g _ w hw.2
    · rw [hDG g _ w hw.2, h₀G g _ (hw1 w hw).2.2]

end Attachment

/-! ### Finite complexes -/

namespace RelGCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [IsTopologicalGroup G] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- A complex with finitely many cells is one of its skeleta. -/
theorem exists_skeletonLT_eq {C D : Set X} (K : RelGCWComplex G C D) [Finite K.Cells] :
    ∃ N, K.skeletonLT N = C := by
  obtain ⟨N, hN⟩ := (finite_range fun p : K.Cells ↦ p.dim).bddAbove
  refine ⟨N + 1, (K.skeletonLT_subset _).antisymm fun x hx ↦ ?_⟩
  rcases K.mem_iff.1 hx with h | ⟨n, j, hj⟩
  · exact K.base_subset_skeletonLT _ h
  · exact K.skeletonLT_mono (Nat.succ_le_succ (hN ⟨⟨n, j⟩, rfl⟩))
      (K.openCell_subset_skeletonLT n j hj)

/-- A `G`-complex with finitely many cells contracts locally to its orbits. -/
theorem isLocallyOrbitContractibleOn {C : Set X} (K : GCWComplex G C) [Finite K.Cells] :
    IsLocallyOrbitContractibleOn G C := by
  have h : ∀ n, IsLocallyOrbitContractibleOn G (K.skeletonLT n) := fun n ↦ by
    induction n with
    | zero =>
      rw [K.skeletonLT_zero]
      exact fun y hy ↦ hy.elim
    | succ n ih =>
      have : Finite (K.cells n).ι := Finite.of_injective
        (fun j ↦ (⟨n, j⟩ : K.Cells)) fun i j hij ↦ by
          simpa using hij
      exact ih.of_gCellAttachment (K.cells n) (K.isClosed_skeletonLT n)
        (K.isClosed_skeletonLT (n + 1))
  obtain ⟨N, hN⟩ := K.exists_skeletonLT_eq
  exact hN ▸ h N

variable [CompactSpace G]

omit [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G] in
/-- The sum of the characteristic maps of a complex. -/
private theorem surjective_cellQuotMap (K : GCWComplex G (univ : Set X)) : Function.Surjective
    fun p : Σ p : K.Cells, (G ⧸ K.isotropy p.1 p.2) × CubeDisk p.1 ↦
      (K.cells p.1.1).cellQuotMap p.1.2 p.2 := fun x ↦ by
  obtain ⟨n, j, hj⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left (notMem_empty _)
  exact ⟨⟨⟨n, j⟩, _⟩, (K.cells n).cellQuotMap_openCellCoord hj⟩

/-- **The topology of a finite `G`-complex.** For a compact Lie group `G`, a `G`-complex with
finitely many cells is a compact metrizable space of finite covering dimension with finitely many
orbit types. -/
theorem compactSpace_metrizableSpace_of_finite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) [Finite K.Cells] :
    CompactSpace X ∧ MetrizableSpace X ∧ (∃ d, HasCoveringDimLE X d) ∧
      (range (orbitTypeOf G : X → OrbitType G)).Finite := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have hT : T2Space X := by
    have : T2Space (univ : Set X) := K.t2Space
    exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space
  have hcont : Continuous fun p : Σ p : K.Cells, (G ⧸ K.isotropy p.1 p.2) × CubeDisk p.1 ↦
      (K.cells p.1.1).cellQuotMap p.1.2 p.2 :=
    continuous_sigma fun p ↦ (K.cells p.1).continuous_cellQuotMap p.2
  have hcomp : CompactSpace X := ⟨by
    rw [← (surjective_cellQuotMap K).range_eq]
    exact isCompact_range hcont⟩
  have : SecondCountableTopology X := by
    have : ∀ p : K.Cells, SecondCountableTopology (G ⧸ K.isotropy p.1 p.2) := fun p ↦
      QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
    have : Countable K.Cells := inferInstance
    exact secondCountableTopology_of_surjective hcont (surjective_cellQuotMap K)
  have hM : MetrizableSpace X := inferInstance
  refine ⟨hcomp, hM, ?_, ?_⟩
  · -- the parts `|x| ≤ 1 - 1/(k+1)` of the cells are closed of bounded dimension
    let F : K.Cells × ℕ → Set X := fun q ↦ {y | ∃ g : G, ∃ x : CubeDisk q.1.1,
      ‖(x : Fin q.1.1 → ℝ)‖ ≤ 1 - 1 / ((q.2 : ℝ) + 1) ∧ g • K.charMap q.1.1 q.1.2 x = y}
    have hlt : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) < 1 := fun k ↦ by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hF : ∀ q, IsClosed (F q) := fun q ↦ (K.cells q.1.1).isClosed_cellPart q.1.2 (hlt q.2)
    have hcov : ⋃ q, F q = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨n, j, g, z, hz, hzx⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left (notMem_empty _)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      exact mem_iUnion.2 ⟨⟨⟨n, j⟩, k⟩, g, z, by linarith, hzx⟩
    have hdim : ∀ p : K.Cells, ∃ d, ∀ k, HasCoveringDimLE (F (p, k)) d := by
      intro p
      have hcl : IsClosed (K.isotropy p.1 p.2 : Set G) := (K.cells p.1).isClosed_isotropy p.2
      have : T2Space (G ⧸ K.isotropy p.1 p.2) := inferInstance
      obtain ⟨m, -, e, -, -, -, he, -⟩ := (isGENR_of_isPretransitive (X := G ⧸ K.isotropy p.1 p.2)
        hG).resolve_left (not_isEmpty_iff.2 inferInstance)
      let E := EuclideanSpace ℝ (Fin m) × (Fin p.1 → ℝ)
      have hj : IsEmbedding (toEuclidean ∘ Prod.map e Subtype.val :
          (G ⧸ K.isotropy p.1 p.2) × CubeDisk p.1 → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
        (toEuclidean (E := E)).toHomeomorph.isEmbedding.comp (he.prodMap IsEmbedding.subtypeVal)
      refine ⟨Module.finrank ℝ E, fun k ↦ ?_⟩
      have hsub : F (p, k) ⊆ K.openCell p.1 p.2 := by
        rintro _ ⟨g, x, hx, rfl⟩
        exact ⟨g, x, hx.trans_lt (hlt k), rfl⟩
      have hc : Continuous fun y : F (p, k) ↦ (K.cells p.1).openCellCoord p.2 y :=
        ((K.cells p.1).continuousOn_openCellCoord (K.isClosed_skeletonLT p.1) p.2).comp_continuous
          continuous_subtype_val fun y ↦ hsub y.2
      have : CompactSpace (F (p, k)) := isCompact_iff_compactSpace.1 (hF (p, k)).isCompact
      have hce : IsClosedEmbedding fun y : F (p, k) ↦ (K.cells p.1).openCellCoord p.2 y :=
        hc.isClosedEmbedding fun y z hyz ↦ Subtype.ext (by
          rw [← (K.cells p.1).cellQuotMap_openCellCoord (hsub y.2),
            ← (K.cells p.1).cellQuotMap_openCellCoord (hsub z.2)]
          exact congrArg _ hyz)
      exact (hj.comp hce.isEmbedding).hasCoveringDimLE (hasCoveringDimLE_euclideanSpace _)
    choose d hd using hdim
    obtain ⟨N, hN⟩ := (finite_range d).bddAbove
    exact ⟨N, hasCoveringDimLE_of_countable_isClosed_cover hF hcov fun q ↦
      (hd q.1 q.2).mono (hN ⟨q.1, rfl⟩)⟩
  · refine (finite_range fun p : K.Cells ↦ p.type).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, j, hj⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left (notMem_empty _)
    exact ⟨⟨n, j⟩, Cells.type_eq_of_mem (p := ⟨n, j⟩) hj⟩

/-- **Finite `G`-complexes are `G`-ENRs** (T. tom Dieck, *Transformation Groups*, II (8.12),
p. 159), for a compact Lie group `G`. -/
theorem isGENR_of_finite (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) [Finite K.Cells] : IsGENR G X := by
  obtain ⟨_, _, ⟨d, hd⟩, hfin⟩ := K.compactSpace_metrizableSpace_of_finite hG
  have : SeparableSpace X := by
    let _ := metrizableSpaceMetric X
    infer_instance
  exact isGENR_of_isLocallyOrbitContractible hG hd hfin
    (isLocallyOrbitContractibleOn_univ_iff.1 K.isLocallyOrbitContractibleOn)

end RelGCWComplex

/-- **Finite `G`-complexes are `G`-ENRs** (T. tom Dieck, *Transformation Groups*, II (8.12),
p. 159), for a compact Lie group `G`. -/
theorem FiniteGComplex.isGENR {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (X : FiniteGComplex G) :
    IsGENR G X.space := by
  have := hG.isTopologicalGroup
  exact X.complex.isGENR_of_finite hG

end TopComb
