module

public import TopComb.GCW.OpenCell
public import TopComb.GCW.Topology
public import TauCeti.Topology.Homotopy.AvoidPoint
public import TauCeti.Analysis.Convex.RadialPush

/-!
# Compressing maps of disks into skeleta of fixed point sets

T. tom Dieck, *Transformation Groups*, II(2.4): for a relative `G`-complex `(Y, B)` and a closed
subgroup `H`, the pair `(Y^H, Y_n^H)` is `n`-connected
(`TopComb.RelGCWComplex.isNConnectedPair_fixedPoints`). The book derives this from the
Blakers–Massey excision theorem (2.3), applied to the pushouts of the cells of `Y^H`, which are
product cells `WH/L × Dᵏ` (II(1.14)). We compress maps directly, cell by cell, as in the proof of
cellular approximation for CW complexes:

* `TopComb.GCellAttachment.exists_homotopy_pushOff`: a map `f : D^q → B`, with `B` obtained from
  `A` by attaching cells `G/K_j × Dⁿ`, `q < n`, is homotopic in `B`, relative to the points not
  sent into the open cell `j`, to a map sending the points sent into the open cell `j` into `A`;
  the isotropy group of `f x` fixes the whole path of `x`. In the coordinates `G/K_j × int Dⁿ` of
  the open cell (`GCellAttachment.openCellCoord`), the `Dⁿ`-coordinate is first homotoped off a
  point `p` (`ContinuousMap.exists_homotopyRel_notMem_range`, by smooth approximation), keeping
  the `G/K_j`-coordinate, and then the cell is pushed radially away from `p` onto its boundary by
  a `G`-homotopy of `B` (`GCellAttachment.exists_cellDeform`).
* `TopComb.RelGCWComplex.exists_homotopy_skeletonLT`: doing this for the finitely many `n`-cells
  that the compact image meets compresses a map `D^q → X_n` into `X_{n-1}` for `q < n`.
* `TopComb.IsNConnectedPair`: a pair `(Y, B)` of subsets of a space is `n`-connected if every
  map `(Dᵠ, S^{q-1}) → (Y, B)`, `q ≤ n`, is homotopic relative to `S^{q-1}` through maps into
  `Y` to a map into `B`; this is the characterization of `n`-connected pairs on p. 104 of the
  book.

Since a `G`-homotopy preserves fixed points and the isotropy groups are kept, the compressions
stay in the fixed point set `Y^H` if they start there.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval Module

namespace TopComb

universe u v w

/-- The boundary sphere `S^{q-1}` of the cube `Dᵠ = [-1, 1]ᵠ`. -/
def CubeDisk.boundary (q : ℕ) : Set (CubeDisk q) := {x | ‖(x : Fin q → ℝ)‖ = 1}

/-- A pair `(Y, B)` of subsets of `X` is **`n`-connected** (tom Dieck, p. 104): for `q ≤ n`, every
map `f : (Dᵠ, S^{q-1}) → (Y, B)` is homotopic relative to `S^{q-1}`, through maps into `Y`, to a
map into `B`. -/
def IsNConnectedPair {X : Type*} [TopologicalSpace X] (Y B : Set X) (n : ℕ) : Prop :=
  ∀ q ≤ n, ∀ f : C(CubeDisk q, X), (∀ x, f x ∈ Y) → (∀ x ∈ CubeDisk.boundary q, f x ∈ B) →
    ∃ f' : C(CubeDisk q, X), ∃ F : f.Homotopy f', (∀ t x, F (t, x) ∈ Y) ∧
      (∀ t, ∀ x ∈ CubeDisk.boundary q, F (t, x) = f x) ∧ ∀ x, f' x ∈ B

/-- A pointwise property of the values of two homotopies holds for their concatenation. -/
theorem ContinuousMap.Homotopy.trans_mem {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f₀ f₁ f₂ : C(Z, W)} (F : f₀.Homotopy f₁) (F' : f₁.Homotopy f₂) {P : Z → W → Prop}
    (hF : ∀ t x, P x (F (t, x))) (hF' : ∀ t x, P x (F' (t, x))) (t : I) (x : Z) :
    P x (F.trans F' (t, x)) := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [hF _ x, hF' _ x]

namespace GCellAttachment

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

theorem exists_smul_charMap_openCellCoord {j : c.ι} {y : X} (hy : y ∈ c.openCell j) :
    ∃ g : G, g • c.charMap j (c.openCellCoord j y).2 = y := by
  have h := c.cellQuotMap_openCellCoord hy
  revert h
  obtain ⟨q, x⟩ := c.openCellCoord j y
  induction q using QuotientGroup.induction_on with
  | H g => exact fun h ↦ ⟨g, h⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- **Pushing a map off an open cell.** Let `B` be obtained from the closed set `A` by attaching
cells `G/K_j × Dⁿ` and `q < n`. A map `f : D^q → B` is homotopic in `B`, relative to the points
not sent into the open cell `j`, to a map sending the points sent into the open cell `j` into
`A`; an element of `G` fixing `f x` fixes every point of the path of `x`. -/
theorem exists_homotopy_pushOff (hA : IsClosed A) (j : c.ι) {q : ℕ} (hq : q < n)
    (f : C(CubeDisk q, X)) (hf : ∀ x, f x ∈ B) :
    ∃ f' : C(CubeDisk q, X), ∃ F : f.Homotopy f',
      (∀ t x, f x ∉ c.openCell j → F (t, x) = f x) ∧ (∀ t x, F (t, x) ∈ B) ∧
      (∀ x, f x ∈ c.openCell j → f' x ∈ A) ∧
      ∀ t x (g : G), g • f x = f x → g • F (t, x) = F (t, x) := by
  classical
  -- The parts `P r = {g • φ_j x | |x| ≤ r}` and `Q r = {g • φ_j x | |x| < r}` of the cell.
  let P : ℝ → Set X := fun r ↦
    {y | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ ≤ r ∧ g • c.charMap j x = y}
  let Q : ℝ → Set X := fun r ↦
    {y | ∃ g : G, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ < r ∧ g • c.charMap j x = y}
  have hP : IsClosed (P (3 / 4)) := c.isClosed_cellPart j (by norm_num)
  have hQ : IsClosed (B \ Q (1 / 2)) := c.isClosed_diff_cellBall hA j (by norm_num)
  have hPcell : P (3 / 4) ⊆ c.openCell j := by
    rintro _ ⟨g, x, hx, rfl⟩
    exact c.smul_charMap_mem_openCell j g (by linarith)
  have hQP : Q (1 / 2) ⊆ P (3 / 4) := by
    rintro _ ⟨g, x, hx, rfl⟩
    exact ⟨g, x, by linarith, rfl⟩
  have hcoordP : ∀ {y}, y ∈ P (3 / 4) → ‖((c.openCellCoord j y).2 : Fin n → ℝ)‖ ≤ 3 / 4 := by
    rintro _ ⟨g, x, hx, rfl⟩
    have hx1 : ‖(x : Fin n → ℝ)‖ < 1 := by linarith
    have : c.openCellCoord j (g • c.charMap j x) = ((g : G ⧸ c.isotropy j), x) :=
      c.openCellCoord_cellQuotMap (p := ((g : G ⧸ c.isotropy j), x)) hx1
    rw [this]
    exact hx
  have hcoordQ : ∀ {y}, y ∈ c.openCell j → y ∉ Q (1 / 2) →
      1 / 2 ≤ ‖((c.openCellCoord j y).2 : Fin n → ℝ)‖ := by
    intro y hy hyQ
    by_contra h
    obtain ⟨g, hg⟩ := c.exists_smul_charMap_openCellCoord hy
    exact hyQ ⟨g, _, not_le.1 h, hg⟩
  have hcoordcont : ContinuousOn (fun y ↦ c.openCellCoord j y) (c.openCell j) :=
    c.continuousOn_openCellCoord hA j
  -- The domain of the first homotopy: the points sent into `P (3/4)`.
  let Dom : Set (Fin q → ℝ) := {z | ∃ h : z ∈ closedBall (0 : Fin q → ℝ) 1, f ⟨z, h⟩ ∈ P (3 / 4)}
  have hDom : IsClosed Dom := by
    have : Dom = Subtype.val '' (f ⁻¹' P (3 / 4)) := by
      ext z
      exact ⟨fun ⟨h, hz⟩ ↦ ⟨⟨z, h⟩, hz, rfl⟩,
        fun ⟨w, hw, hwz⟩ ↦ ⟨hwz ▸ w.2, by subst hwz; exact hw⟩⟩
    rw [this]
    exact isClosed_closedBall.isClosedMap_subtype_val _ (hP.preimage f.continuous)
  let toDisk : Dom → CubeDisk q := fun z ↦ ⟨z.1, z.2.1⟩
  have htoDisk : Continuous toDisk := continuous_subtype_val.subtype_mk _
  have hDomP : ∀ z : Dom, f (toDisk z) ∈ P (3 / 4) := fun z ↦ z.2.2
  have : Nonempty (ball (0 : Fin n → ℝ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  -- The `Dⁿ`-coordinate on `Dom`, a map into the open unit ball.
  let d : C(Dom, ball (0 : Fin n → ℝ) 1) := ⟨fun z ↦ ⟨(c.openCellCoord j (f (toDisk z))).2,
      mem_ball_zero_iff.2 (c.openCellCoord_mem_interiorPart (hPcell (hDomP z)))⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.comp (continuous_snd.comp ?_)
    exact hcoordcont.comp_continuous (f.continuous.comp htoDisk) fun z ↦ hPcell (hDomP z)⟩
  let φ := (isOpen_ball (x := (0 : Fin n → ℝ)) (ε := 1)).isOpenEmbedding_subtypeVal
    |>.toOpenPartialHomeomorph Subtype.val
  have hφt : ball (0 : Fin n → ℝ) (1 / 2) ⊆ φ.target := by
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe]
    exact ball_subset_ball (by norm_num)
  have hEF : finrank ℝ (Fin q → ℝ) < finrank ℝ (Fin n → ℝ) := by simpa using hq
  obtain ⟨g₁, ⟨Hd⟩, -, p, hp, hpg⟩ :=
    d.exists_homotopyRel_notMem_range hDom hEF φ (by norm_num : (0 : ℝ) < 1 / 2) hφt
  have hφsymm : ∀ w : ball (0 : Fin n → ℝ) 1, φ.symm w.1 = w := fun w ↦
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  have hpg' : ∀ z, (g₁ z : Fin n → ℝ) ≠ p := by
    intro z hz
    refine hpg ⟨z, ?_⟩
    have := hφsymm (g₁ z)
    rw [hz] at this
    exact this.symm
  have hHdrel : ∀ t z, 1 / 2 ≤ ‖((d z : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ)‖ →
      Hd (t, z) = d z := by
    intro t z hz
    refine Hd.eq_fst t ?_
    rintro ⟨w, hw, hwz⟩
    have hw1 : w ∈ range (Subtype.val : ball (0 : Fin n → ℝ) 1 → Fin n → ℝ) := by
      rw [Subtype.range_coe]
      exact ball_subset_ball (by norm_num) hw
    have := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _
      (isOpen_ball (x := (0 : Fin n → ℝ)) (ε := 1)).isOpenEmbedding_subtypeVal hw1
    rw [← hwz] at hz
    change ‖((φ.symm w : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ)‖ ≥ 1 / 2 at hz
    rw [this, ← dist_zero_right] at hz
    exact absurd (mem_ball.1 hw) (not_lt.2 hz)
  -- The first homotopy: move the `Dⁿ`-coordinate along `Hd` on `Dom`, keep `f` elsewhere.
  let w : ∀ t (z : Dom), CubeDisk n := fun t z ↦
    ⟨(Hd (t, z) : Fin n → ℝ), ball_subset_closedBall (Hd (t, z)).2⟩
  have hw : ∀ t z, ‖((w t z : CubeDisk n) : Fin n → ℝ)‖ < 1 := fun t z ↦
    mem_ball_zero_iff.1 (Hd (t, z)).2
  let F1fun : I × CubeDisk q → X := fun r ↦
    if hx : (r.2 : Fin q → ℝ) ∈ Dom then c.cellMove j (f r.2) (w r.1 ⟨r.2, hx⟩) else f r.2
  have hmemDom : ∀ x : CubeDisk q, (x : Fin q → ℝ) ∈ Dom ↔ f x ∈ P (3 / 4) :=
    fun x ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
  have hF1in : ∀ (t : I) (x : CubeDisk q) (hx : (x : Fin q → ℝ) ∈ Dom),
      F1fun (t, x) = c.cellMove j (f x) (w t ⟨x, hx⟩) := fun t x hx ↦ dite_eq_left hx
  have hF1out : ∀ (t : I) (x : CubeDisk q), (x : Fin q → ℝ) ∉ Dom → F1fun (t, x) = f x :=
    fun t x hx ↦ dite_eq_right hx
  have hd : ∀ (x : CubeDisk q) (hx : (x : Fin q → ℝ) ∈ Dom),
      (⟨(d ⟨x, hx⟩ : Fin n → ℝ), ball_subset_closedBall (d ⟨x, hx⟩).2⟩ : CubeDisk n) =
        (c.openCellCoord j (f x)).2 := fun _ _ ↦ rfl
  have hF1rel : ∀ (t : I) (x : CubeDisk q), f x ∉ Q (1 / 2) → F1fun (t, x) = f x := by
    intro t x hxQ
    by_cases hx : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in t x hx]
      have hcell := hPcell ((hmemDom x).1 hx)
      have h1 := hHdrel t ⟨x, hx⟩ (hcoordQ hcell hxQ)
      have : w t ⟨x, hx⟩ = (c.openCellCoord j (f x)).2 := by
        rw [← hd x hx]
        exact Subtype.ext (congrArg (fun z : ball (0 : Fin n → ℝ) 1 ↦ (z : Fin n → ℝ)) h1)
      rw [this, c.cellMove_self hcell]
    · exact hF1out t x hx
  have hF1cont : Continuous F1fun := by
    have hcov : (univ : Set I) ×ˢ (f ⁻¹' P (3 / 4)) ∪ (univ : Set I) ×ˢ (f ⁻¹' (B \ Q (1 / 2))) =
        univ := by
      refine eq_univ_of_forall fun r ↦ ?_
      by_cases h : f r.2 ∈ Q (1 / 2)
      · exact .inl ⟨mem_univ _, hQP h⟩
      · exact .inr ⟨mem_univ _, hf r.2, h⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod (hP.preimage f.continuous))
      (isClosed_univ.prod (hQ.preimage f.continuous))
    · rw [continuousOn_iff_continuous_domRestrict]
      let ι : ((univ : Set I) ×ˢ (f ⁻¹' P (3 / 4)) : Set _) → I × Dom := fun r ↦
        (r.1.1, ⟨r.1.2, (hmemDom r.1.2).2 r.2.2⟩)
      have hι : Continuous ι := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have hG : Continuous fun r : I × Dom ↦ c.cellMove j (f (toDisk r.2)) (w r.1 r.2) := by
        refine (c.continuous_cellQuotMap j).comp ((continuous_fst.comp ?_).prodMk ?_)
        · exact hcoordcont.comp_continuous (f.continuous.comp (htoDisk.comp continuous_snd))
            fun r ↦ hPcell (hDomP r.2)
        · exact (continuous_subtype_val.comp Hd.continuous).subtype_mk _
      refine (hG.comp hι).congr fun r ↦ ?_
      exact (hF1in r.1.1 r.1.2 ((hmemDom r.1.2).2 r.2.2)).symm
    · refine (f.continuous.comp continuous_snd).continuousOn.congr fun r hr ↦ ?_
      exact hF1rel r.1 r.2 hr.2.2
  have hF10 : ∀ x, F1fun (0, x) = f x := by
    intro x
    by_cases hx : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in 0 x hx]
      have hcell := hPcell ((hmemDom x).1 hx)
      have : w 0 ⟨x, hx⟩ = (c.openCellCoord j (f x)).2 := by
        rw [← hd x hx]
        exact Subtype.ext (congrArg (fun z : ball (0 : Fin n → ℝ) 1 ↦ (z : Fin n → ℝ))
          (Hd.apply_zero _))
      rw [this, c.cellMove_self hcell]
    · exact hF1out 0 x hx
  let f1 : C(CubeDisk q, X) := ⟨fun x ↦ F1fun (1, x), hF1cont.comp (by fun_prop)⟩
  let F1 : f.Homotopy f1 :=
    { toFun := F1fun
      continuous_toFun := hF1cont
      map_zero_left := hF10
      map_one_left := fun _ ↦ rfl }
  have hF1B : ∀ t x, F1 (t, x) ∈ B := by
    intro t x
    change F1fun (t, x) ∈ B
    by_cases hx : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in t x hx]
      exact c.cellMove_mem j _ _
    · rw [hF1out t x hx]
      exact hf x
  have hF1outcell : ∀ t x, f x ∉ c.openCell j → F1 (t, x) = f x := by
    intro t x hx
    exact hF1out t x fun h ↦ hx (hPcell ((hmemDom x).1 h))
  have hF1stab : ∀ t x (g : G), g • f x = f x → g • F1 (t, x) = F1 (t, x) := by
    intro t x g hg
    change g • F1fun (t, x) = F1fun (t, x)
    by_cases hx : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in t x hx]
      exact c.smul_cellMove_eq (hPcell ((hmemDom x).1 hx)) hg _
    · rw [hF1out t x hx]
      exact hg
  have hf1cell : ∀ x, f x ∈ c.openCell j → f1 x ∈ c.openCell j := by
    intro x hx
    change F1fun (1, x) ∈ c.openCell j
    by_cases hx' : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in 1 x hx']
      exact c.cellMove_mem_openCell j _ (hw 1 _)
    · rwa [hF1out 1 x hx']
  have hf1p : ∀ x, f1 x ∈ P (3 / 4) → ((c.openCellCoord j (f1 x)).2 : Fin n → ℝ) ≠ p := by
    intro x hx
    change F1fun (1, x) ∈ P (3 / 4) at hx
    change ((c.openCellCoord j (F1fun (1, x))).2 : Fin n → ℝ) ≠ p
    by_cases hx' : (x : Fin q → ℝ) ∈ Dom
    · rw [hF1in 1 x hx', c.openCellCoord_cellMove j _ (hw 1 _)]
      change ((Hd (1, ⟨x, hx'⟩) : ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) ≠ p
      rw [Hd.apply_one]
      exact hpg' _
    · rw [hF1out 1 x hx'] at hx
      exact absurd ((hmemDom x).2 hx) hx'
  -- The second homotopy: push the cell `j` radially away from a neighbourhood of `p`.
  set K' : Set (Fin n → ℝ) :=
    (fun y ↦ ((c.openCellCoord j y).2 : Fin n → ℝ)) '' (range f1 ∩ P (3 / 4))
  have hK' : IsCompact K' := ((isCompact_range f1.continuous).inter_right hP).image_of_continuousOn
    ((continuous_subtype_val.comp continuous_snd).comp_continuousOn
      (hcoordcont.mono fun y hy ↦ hPcell hy.2))
  have hpK' : p ∉ K' := by
    rintro ⟨_, ⟨⟨x, rfl⟩, hx⟩, hxp⟩
    exact hf1p x hx hxp
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK'.isClosed.isOpen_compl p hpK'
  have hp1 : p ∈ ball (0 : Fin n → ℝ) 1 := ball_subset_ball (by norm_num) hp
  have hUp : ball p ε ∩ ball (0 : Fin n → ℝ) (3 / 4) ∈ 𝓝 p :=
    Filter.inter_mem (ball_mem_nhds p hε)
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hp))
  obtain ⟨gr, Ψ, hΨs, hΨU⟩ := (convex_closedBall (0 : Fin n → ℝ) 1).exists_homotopyRel_frontier
    isClosed_closedBall (NormedSpace.isVonNBounded_closedBall ℝ _ 1)
    (by rwa [interior_closedBall _ one_ne_zero]) hUp
  rw [frontier_closedBall _ one_ne_zero] at hΨU
  obtain ⟨D, hDc, hDG, -, hD0, hDout, hDcell, hDB⟩ := c.exists_cellDeform hA j
    Ψ.toContinuousMap (fun t x hx ↦ mem_closedBall_zero_iff.1
      (hΨs t x (mem_closedBall_zero_iff.2 hx)))
    (fun x ↦ Ψ.apply_zero x)
    (fun t x hx ↦ by
      have := Ψ.eq_fst t (x := x) (by
        rw [frontier_closedBall _ one_ne_zero]
        exact mem_sphere_zero_iff_norm.2 hx)
      exact this)
  have hf1B : ∀ x, f1 x ∈ B := fun x ↦ hF1B 1 x
  let f' : C(CubeDisk q, X) := ⟨fun x ↦ D (1, f1 x), hDc.comp_continuous
    (continuous_const.prodMk f1.continuous) fun x ↦ ⟨mem_univ _, hf1B x⟩⟩
  let F2 : f1.Homotopy f' :=
    { toFun := fun r ↦ D (r.1, f1 r.2)
      continuous_toFun := hDc.comp_continuous (continuous_fst.prodMk
        (f1.continuous.comp continuous_snd)) fun r ↦ ⟨mem_univ _, hf1B r.2⟩
      map_zero_left := fun x ↦ hD0 _ (hf1B x)
      map_one_left := fun _ ↦ rfl }
  refine ⟨f', F1.trans F2, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    refine ContinuousMap.Homotopy.trans_mem F1 F2 (P := fun x y ↦ f x ∉ c.openCell j → y = f x)
      (fun t x hx ↦ hF1outcell t x hx) (fun t x hx ↦ ?_) t x hx
    change D (t, f1 x) = f x
    rw [show f1 x = f x from hF1outcell 1 x hx]
    exact hDout t _ (hf x) hx
  · exact ContinuousMap.Homotopy.trans_mem F1 F2 (P := fun _ y ↦ y ∈ B) hF1B
      fun t x ↦ hDB t _ (hf1B x)
  · intro x hx
    have hcell := hf1cell x hx
    set y := (c.openCellCoord j (f1 x)).2
    obtain ⟨g, hg⟩ := c.exists_smul_charMap_openCellCoord hcell
    change D (1, f1 x) ∈ A
    rw [← hg, hDcell]
    refine c.smul_mem_base g _ (c.charMap_mem_base j _ ?_)
    have hyU : (y : Fin n → ℝ) ∉ ball p ε ∩ ball 0 (3 / 4) := by
      rintro ⟨hy1, hy2⟩
      refine hεK hy1 ⟨f1 x, ⟨⟨x, rfl⟩, ⟨g, y, ?_, hg⟩⟩, rfl⟩
      exact (mem_ball_zero_iff.1 hy2).le
    have := hΨU _ hyU
    have h1 : Ψ.toContinuousMap (1, (y : Fin n → ℝ)) = gr y := Ψ.apply_one _
    change ‖Ψ.toContinuousMap (1, (y : Fin n → ℝ))‖ = 1
    rw [h1]
    exact mem_sphere_zero_iff_norm.1 this
  · intro t x g hg
    refine ContinuousMap.Homotopy.trans_mem F1 F2
      (P := fun x y ↦ g • f x = f x → g • y = y) (fun t x hx ↦ hF1stab t x g hx)
      (fun t x hx ↦ ?_) t x hg
    change g • D (t, f1 x) = D (t, f1 x)
    rw [← hDG g t _ (hf1B x)]
    exact congrArg (fun z ↦ D (t, z)) (hF1stab 1 x g hx)

end GCellAttachment

namespace RelGCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [IsTopologicalGroup G] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex G C D)

/-- **Compressing a map of a disk one skeleton down.** For `q < m`, a map `f : D^q → X_m` is
homotopic in `X_m`, relative to the points sent into `X_{m-1}`, to a map into `X_{m-1}`; an
element of `G` fixing `f x` fixes the whole path of `x`. -/
theorem exists_homotopy_skeletonLT {q m : ℕ} (hq : q < m) (f : C(CubeDisk q, X))
    (hf : ∀ x, f x ∈ K.skeletonLT (m + 1)) :
    ∃ f' : C(CubeDisk q, X), ∃ F : f.Homotopy f',
      (∀ t x, f x ∈ K.skeletonLT m → F (t, x) = f x) ∧
      (∀ t x, F (t, x) ∈ K.skeletonLT (m + 1)) ∧ (∀ x, f' x ∈ K.skeletonLT m) ∧
      ∀ t x (g : G), g • f x = f x → g • F (t, x) = F (t, x) := by
  classical
  set c := K.cells m
  have hA : IsClosed (K.skeletonLT m) := K.isClosed_skeletonLT m
  obtain ⟨J, hJ⟩ := K.exists_finset_of_isCompact (isCompact_range f.continuous)
    (range_subset_iff.2 fun x ↦ K.skeletonLT_subset _ (hf x))
  let s : Finset (K.cell m) := J.preimage (Sigma.mk m) (Set.injOn_of_injective sigma_mk_injective)
  have hs : ∀ x, f x ∈ K.skeletonLT m ∨ ∃ j ∈ s, f x ∈ c.openCell j := by
    intro x
    rcases hJ ⟨x, rfl⟩ with h | h
    · exact .inl (K.base_subset_skeletonLT m h)
    · obtain ⟨⟨k, j⟩, hi, hj⟩ := mem_iUnion₂.1 h
      have hk : k < m + 1 := (K.mem_skeletonLT_of_mem_openCell hj).1 (hf x)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact .inl ((K.mem_skeletonLT_of_mem_openCell hj).2 hk)
      · exact .inr ⟨j, Finset.mem_preimage.2 hi, hj⟩
  clear_value s
  clear hJ
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f, ContinuousMap.Homotopy.refl f, fun _ _ _ ↦ rfl, fun _ x ↦ hf x,
      fun x ↦ ?_, fun _ _ _ h ↦ h⟩
    rcases hs x with h | ⟨j, hj, -⟩
    · exact h
    · exact absurd hj (Finset.notMem_empty j)
  | insert j s hjs ih =>
    obtain ⟨f₁, F₁, hrel₁, hB₁, hA₁, hstab₁⟩ :=
      c.exists_homotopy_pushOff hA j hq f hf
    have hf₁ : ∀ x, f₁ x ∈ K.skeletonLT (m + 1) := fun x ↦ by
      simpa using hB₁ 1 x
    have hs₁ : ∀ x, f₁ x ∈ K.skeletonLT m ∨ ∃ j' ∈ s, f₁ x ∈ c.openCell j' := by
      intro x
      by_cases hxj : f x ∈ c.openCell j
      · exact .inl (hA₁ x hxj)
      · have hx₁ : f₁ x = f x := by simpa using hrel₁ 1 x hxj
        rw [hx₁]
        rcases hs x with h | ⟨j', hj', hx⟩
        · exact .inl h
        · rcases Finset.mem_insert.1 hj' with rfl | hj'
          · exact absurd hx hxj
          · exact .inr ⟨j', hj', hx⟩
    obtain ⟨f', F₂, hrel₂, hB₂, hA₂, hstab₂⟩ := ih f₁ hf₁ hs₁
    have hrel₁' : ∀ t x, f x ∈ K.skeletonLT m → F₁ (t, x) = f x := fun t x hx ↦
      hrel₁ t x fun h ↦ disjoint_left.1 (c.openCell_disjoint_base j) h hx
    refine ⟨f', F₁.trans F₂, fun t x hx ↦ ?_, ContinuousMap.Homotopy.trans_mem F₁ F₂
      (P := fun _ y ↦ y ∈ K.skeletonLT (m + 1)) hB₁ hB₂, hA₂, fun t x g hg ↦ ?_⟩
    · refine ContinuousMap.Homotopy.trans_mem F₁ F₂
        (P := fun x y ↦ f x ∈ K.skeletonLT m → y = f x) (fun t x hx ↦ hrel₁' t x hx)
        (fun t x hx ↦ ?_) t x hx
      have hx₁ : f₁ x = f x := by simpa using hrel₁' 1 x hx
      rw [hrel₂ t x (hx₁ ▸ hx), hx₁]
    · refine ContinuousMap.Homotopy.trans_mem F₁ F₂
        (P := fun x y ↦ g • f x = f x → g • y = y) (fun t x hx ↦ hstab₁ t x g hx)
        (fun t x hx ↦ hstab₂ t x g ?_) t x hg
      simpa using hstab₁ 1 x g hx

/-- A compact subset of `C` lies in some skeleton. -/
theorem exists_subset_skeletonLT_of_isCompact {S : Set X} (hS : IsCompact S) (hSC : S ⊆ C) :
    ∃ M, S ⊆ K.skeletonLT M := by
  classical
  obtain ⟨J, hJ⟩ := K.exists_finset_of_isCompact hS hSC
  refine ⟨J.sup fun i ↦ i.1 + 1, fun x hx ↦ ?_⟩
  rcases hJ hx with h | h
  · exact K.base_subset_skeletonLT _ h
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 h
    exact K.skeletonLT_mono (Finset.le_sup (f := fun i : Σ n, K.cell n ↦ i.1 + 1) hi)
      (K.openCell_subset_skeletonLT i.1 i.2 hx)

/-- **tom Dieck II(2.4).** For a relative `G`-complex `(C, D)` and a subgroup `H`, the pair
`(C^H, X_n^H)` is `n`-connected. -/
theorem isNConnectedPair_fixedPoints (H : Subgroup G) (n : ℕ) :
    IsNConnectedPair (C ∩ MulAction.fixedPoints H X)
      (K.skeletonLT (n + 1) ∩ MulAction.fixedPoints H X) n := by
  intro q hq f hfY hfB
  -- Compress, one skeleton at a time, from `X_{n+k}` to `X_n`.
  have key : ∀ k (f : C(CubeDisk q, X)), (∀ x, f x ∈ K.skeletonLT (n + 1 + k)) →
      (∀ x ∈ CubeDisk.boundary q, f x ∈ K.skeletonLT (n + 1)) →
      (∀ x, f x ∈ MulAction.fixedPoints H X) →
      ∃ f' : C(CubeDisk q, X), ∃ F : f.Homotopy f',
        (∀ t x, F (t, x) ∈ C ∩ MulAction.fixedPoints H X) ∧
        (∀ t, ∀ x ∈ CubeDisk.boundary q, F (t, x) = f x) ∧
        ∀ x, f' x ∈ K.skeletonLT (n + 1) ∩ MulAction.fixedPoints H X := by
    intro k
    induction k with
    | zero =>
      intro f hf hfb hfix
      exact ⟨f, ContinuousMap.Homotopy.refl f, fun _ x ↦ ⟨K.skeletonLT_subset _ (hf x), hfix x⟩,
        fun _ _ _ ↦ rfl, fun x ↦ ⟨hf x, hfix x⟩⟩
    | succ k ih =>
      intro f hf hfb hfix
      obtain ⟨f₁, F₁, hrel₁, hB₁, hA₁, hstab₁⟩ :=
        K.exists_homotopy_skeletonLT (m := n + 1 + k) (by omega) f hf
      have hfix₁ : ∀ t x, F₁ (t, x) ∈ MulAction.fixedPoints H X := fun t x h ↦
        hstab₁ t x h (hfix x h)
      have hb₁ : ∀ x ∈ CubeDisk.boundary q, F₁ (1, x) = f x := fun x hx ↦
        hrel₁ 1 x (K.skeletonLT_mono (by omega) (hfb x hx))
      obtain ⟨f', F₂, hY₂, hrel₂, hB₂⟩ := ih f₁ hA₁
        (fun x hx ↦ by rw [← F₁.apply_one x, hb₁ x hx]; exact hfb x hx)
        (fun x ↦ by simpa using hfix₁ 1 x)
      refine ⟨f', F₁.trans F₂, ContinuousMap.Homotopy.trans_mem F₁ F₂
        (P := fun _ y ↦ y ∈ C ∩ MulAction.fixedPoints H X)
        (fun t x ↦ ⟨K.skeletonLT_subset _ (hB₁ t x), hfix₁ t x⟩) hY₂, fun t x hx ↦ ?_, hB₂⟩
      refine ContinuousMap.Homotopy.trans_mem F₁ F₂
        (P := fun x y ↦ x ∈ CubeDisk.boundary q → y = f x)
        (fun t x hx ↦ hrel₁ t x (K.skeletonLT_mono (by omega) (hfb x hx)))
        (fun t x hx ↦ ?_) t x hx
      rw [hrel₂ t x hx, ← F₁.apply_one x]
      exact hb₁ x hx
  obtain ⟨M, hM⟩ := K.exists_subset_skeletonLT_of_isCompact (isCompact_range f.continuous)
    (range_subset_iff.2 fun x ↦ (hfY x).1)
  exact key M f (fun x ↦ K.skeletonLT_mono (by omega) (hM ⟨x, rfl⟩)) (fun x hx ↦ (hfB x hx).1)
    fun x ↦ (hfY x).2

end RelGCWComplex

end TopComb
