module

public import TopComb.Hocolim.Projection
public import TopComb.Homotopy.CofibrationGluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Induction
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# The projection lemma for coverings of CW complexes by subcomplexes

Let `A` be a covering of a CW complex `X` by subcomplexes. The covering may be infinite, and it need
not be locally finite. Then the projection of the homotopy colimit of the nerve diagram of `A` to
`X` is a homotopy equivalence (`TopComb.exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex`).

There is no section of the projection in general. Instead there are a map `r : X → X`, a homotopy
from the identity to `r` that preserves every subcomplex `A i`, and a map `b : X → |K|` such that `r
x` lies in `A i` for all vertices `i` of the carrier of `b x`
(`TopComb.exists_homotopy_forall_mem_subcomplex`). They are constructed over the skeleta. On a cell
that lies in `A i`, the map `r` expands the ball of radius `1 / 2` to the cell, and `b` is the
vertex `i` on this ball; on the collar `r` is constant on the rays, and `b` is given by straight
lines to the vertex `i` (`TopComb.exists_extension_ball_of_carrier`). The map `x ↦ (b x, r x)` is a
homotopy inverse of the projection.

## Main statements

* `TopComb.continuous_nerveHocolim_of_isClosed`: continuity of maps into the homotopy colimit of the
  nerve diagram of a family of closed sets;
* `TopComb.exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex`: the projection lemma.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Remark 15.20.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Topology Filter TauCeti TauCeti.SetLike Set unitInterval Metric
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopComb.Simplicial TopComb.Nerve
open Topology.RelCWComplex

open scoped ContinuousMap

namespace TopComb

open GluingData ArrowPicture TrispDiagram

/-! ### Closed coverings -/

section Closed

variable {ι X : Type u} [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {U : ι → Set X}

/-- **Continuity into the homotopy colimit of the nerve diagram of a family of closed sets.** A map
`F` into the homotopy colimit is continuous if its projection to `X` and the barycentric coordinates
of its projection to `|K|` are continuous, and if every point has a neighbourhood on which the
projections to `|K|` are supported on a finite set of indices. -/
theorem continuous_nerveHocolim_of_isClosed (hU : ∀ i, IsClosed (U i)) {Z : Type*}
    [TopologicalSpace Z] {F : Z → hocolim (nerveDiagram K U)}
    (hp : Continuous fun z => nerveProj K U (F z))
    (hb : ∀ i, Continuous fun z => (nerveBase K U (F z)).1 i)
    (hloc : ∀ z, ∃ T : Finset ι, ∀ᶠ y in 𝓝 z, (nerveBase K U (F y)).1.support ⊆ T) :
    Continuous F := by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨T, hT⟩ := hloc z
  let C : T.powerset → Set Z := fun S =>
    {y | (nerveBase K U (F y)).1.support ⊆ S.1 ∧ ∀ i ∈ S.1, nerveProj K U (F y) ∈ U i}
  have hC : ∀ S, IsClosed (C S) := fun S => by
    have : C S = (⋂ i ∈ (S.1 : Set ι)ᶜ, {y | (nerveBase K U (F y)).1 i = 0}) ∩
        ⋂ i ∈ S.1, (fun y => nerveProj K U (F y)) ⁻¹' U i := by
      ext y
      simp only [C, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
      refine and_congr_left fun _ => ⟨fun h i hi => by_contra fun h0 =>
        hi (h (Finsupp.mem_support_iff.mpr h0)), fun h i hi => by_contra fun h0 =>
          Finsupp.mem_support_iff.mp hi (h i h0)⟩
    rw [this]
    exact (isClosed_biInter fun i _ => isClosed_eq (hb i) continuous_const).inter
      (isClosed_biInter fun i _ => (hU i).preimage hp)
  have hF : ContinuousOn F (⋃ S, C S) := by
    refine (locallyFinite_of_finite C).continuousOn_iUnion hC fun S => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_nerveHocolim (hp.comp continuous_subtype_val)
      (fun i => (hb i).comp continuous_subtype_val) fun y => ⟨S.1, .of_forall fun y => y.2⟩
  refine hF.continuousAt (mem_of_superset hT fun y hy => mem_iUnion.mpr
    ⟨⟨_, Finset.mem_powerset.mpr hy⟩, subset_rfl, fun i hi => nerveProj_mem _ hi⟩)

end Closed

/-! ### Extension over a cell -/

section Ball

variable {ι : Type*} {X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex ι}
  {A : ι → Set X} {n : ℕ}

/-- The radial map of the unit ball that expands the ball of radius `1 / 2` to the unit ball and is
constant on the rays outside of it. -/
def ballExpansion (y : closedBall (0 : Fin n → ℝ) 1) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨(max ‖y.1‖ (1 / 2))⁻¹ • y.1, by
    have h : 0 < max ‖y.1‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
    exact le_max_left _ _⟩

theorem ballExpansion_val (y : closedBall (0 : Fin n → ℝ) 1) :
    (ballExpansion y).1 = (max ‖y.1‖ (1 / 2))⁻¹ • y.1 := rfl

theorem continuous_ballExpansion : Continuous (ballExpansion (n := n)) := by
  have h : Continuous fun y : closedBall (0 : Fin n → ℝ) 1 => max ‖y.1‖ (1 / 2) :=
    continuous_subtype_val.norm.max continuous_const
  exact ((h.inv₀ fun y => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul
    continuous_subtype_val).subtype_mk _

theorem norm_ballExpansion {y : closedBall (0 : Fin n → ℝ) 1} (h : 1 / 2 ≤ ‖y.1‖) :
    ‖(ballExpansion y).1‖ = 1 := by
  have h₀ : 0 < ‖y.1‖ := by linarith
  rw [ballExpansion_val, max_eq_left h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h₀.ne']

theorem ballExpansion_of_norm_eq_one {y : closedBall (0 : Fin n → ℝ) 1} (h : ‖y.1‖ = 1) :
    ballExpansion y = y := by
  refine Subtype.ext ?_
  rw [ballExpansion_val, h, max_eq_left (by norm_num), inv_one, one_smul]

/-- **Extension over a cell.** Let `Φ` be a map of the ball to `X`, and let `i₀` be an index with
`Φ(D) ⊆ A i₀`. Let a homotopy of `X`-valued maps on the boundary sphere be given that begins with
`Φ` and stays in every `A i` that contains `Φ(D)`, together with a map `b` of the sphere to `|K|`
such that the end of the homotopy at `y` lies in `A i` for all vertices `i` of the carrier of `b y`.
Then these data extend to the ball. The homotopy and the map to `|K|` are written as one map to
`X × |K|`, whose second component does not depend on the time. -/
theorem exists_extension_ball_of_carrier
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, A i).Nonempty → S ∈ K)
    (Φ : C(closedBall (0 : Fin n → ℝ) 1, X)) {i₀ : ι} (hi₀ : ∀ y, Φ y ∈ A i₀)
    (f : C(I × (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1)),
      X × K.Realization))
    (hf₀ : ∀ y, (f (0, y)).1 = Φ y) (hfA : ∀ i, (∀ y, Φ y ∈ A i) → ∀ q, (f q).1 ∈ A i)
    (hf₁ : ∀ t y, (f (t, y)).2 = (f (1, y)).2)
    (hf : ∀ y, ∀ i ∈ (f (1, y)).2.1.support, (f (1, y)).1 ∈ A i) :
    ∃ F : C(I × closedBall (0 : Fin n → ℝ) 1, X × K.Realization),
      (∀ t (y : (Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1 : Set (closedBall (0 : Fin n → ℝ) 1))),
        F (t, y) = f (t, y)) ∧ (∀ y, (F (0, y)).1 = Φ y) ∧
      (∀ i, (∀ y, Φ y ∈ A i) → ∀ q, (F q).1 ∈ A i) ∧ (∀ t y, (F (t, y)).2 = (F (1, y)).2) ∧
      ∀ y, ∀ i ∈ (F (1, y)).2.1.support, (F (1, y)).1 ∈ A i := by
  classical
  let D := closedBall (0 : Fin n → ℝ) 1
  let E : Set D := Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1
  -- the extension of the homotopy
  let B : Set X := ⋂ i ∈ {i | ∀ y, Φ y ∈ A i}, A i
  obtain ⟨H, hH₀, hH⟩ :=
    (hasHomotopyExtensionProperty_sphere_closedBall (E := Fin n → ℝ)).exists_extension_of_isClosed
      (isClosed_sphere.preimage continuous_subtype_val)
      (⟨fun y => ⟨Φ y, mem_iInter₂.mpr fun i hi => hi y⟩, Φ.continuous.subtype_mk _⟩ : C(D, B))
      ⟨fun q => ⟨(f q).1, mem_iInter₂.mpr fun i hi => hfA i hi q⟩,
        (continuous_fst.comp f.continuous).subtype_mk _⟩ fun y => Subtype.ext (hf₀ y)
  have hHA : ∀ i, (∀ y, Φ y ∈ A i) → ∀ q, (H q).1 ∈ A i := fun i hi q =>
    mem_iInter₂.mp (H q).2 i hi
  -- the straight line from the identity to the radial expansion
  let l : I × D → D := fun q => ⟨(1 - q.1.1) • q.2.1 + q.1.1 • (ballExpansion q.2).1,
    (convex_closedBall (0 : Fin n → ℝ) 1) q.2.2 (ballExpansion q.2).2 (sub_nonneg.mpr q.1.2.2)
      q.1.2.1 (by ring)⟩
  have hl : Continuous l := by
    have h1 : Continuous fun q : I × D => q.1.1 := by fun_prop
    have h2 : Continuous fun q : I × D => q.2.1 := by fun_prop
    exact (((continuous_const.sub h1).smul h2).add (h1.smul (continuous_subtype_val.comp
      (continuous_ballExpansion.comp continuous_snd)))).subtype_mk _
  -- the map to the complex
  let e : ∀ y : D, 1 / 2 ≤ ‖y.1‖ → E := fun y hy =>
    ⟨ballExpansion y, mem_sphere_zero_iff_norm.mpr (norm_ballExpansion hy)⟩
  let v : K.Realization := vertex K i₀
  have hv : v.1.support ⊆ {i₀} := by
    rw [vertex_val]
    exact Finsupp.support_single_subset
  have hseg : ∀ y : E, ∃ S ∈ K, v.1.support ⊆ S ∧ (f (1, y)).2.1.support ⊆ S := fun y => by
    refine ⟨{i₀} ∪ (f (1, y)).2.1.support, hK _ ⟨i₀, by simp⟩ ⟨(f (1, y)).1,
      mem_iInter₂.mpr fun i hi => ?_⟩, hv.trans Finset.subset_union_left, Finset.subset_union_right⟩
    exact (Finset.mem_union.mp hi).elim (fun hi => Finset.mem_singleton.mp hi ▸ hfA i₀ hi₀ _)
      (hf y i)
  let s : D → I := fun y => projIcc 0 1 zero_le_one (2 * ‖y.1‖ - 1)
  let b : D → K.Realization := fun y =>
    if hy : 1 / 2 ≤ ‖y.1‖ then realizationSegment (s y) v (f (1, e y hy)).2 (hseg _) else v
  have hb₁ : ∀ y (hy : 1 / 2 ≤ ‖y.1‖),
      b y = realizationSegment (s y) v (f (1, e y hy)).2 (hseg _) := fun y hy => dite_eq_left hy
  have hb₀ : ∀ y, ‖y.1‖ ≤ 1 / 2 → b y = v := fun y hy => by
    by_cases h : 1 / 2 ≤ ‖y.1‖
    · have h0 : s y = 0 := by
        change projIcc 0 1 zero_le_one (2 * ‖y.1‖ - 1) = 0
        rw [le_antisymm hy h]
        exact projIcc_of_le_left _ (by norm_num)
      rw [hb₁ y h, h0, realizationSegment_zero]
    · exact dite_eq_right h
  have hEc : CompactSpace E := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage continuous_subtype_val).isCompact
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range (f := fun y : E => (f (1, y)).2) (by fun_prop))
  have hsc : Continuous s := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const)
  have hbc : Continuous b := by
    have h₀ : IsClosed {y : D | ‖y.1‖ ≤ 1 / 2} :=
      isClosed_le continuous_subtype_val.norm continuous_const
    have h₁ : IsClosed {y : D | 1 / 2 ≤ ‖y.1‖} :=
      isClosed_le continuous_const continuous_subtype_val.norm
    have h : ContinuousOn b ({y : D | ‖y.1‖ ≤ 1 / 2} ∪ {y : D | 1 / 2 ≤ ‖y.1‖}) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ h₀ h₁
      · exact continuousOn_const.congr fun y hy => hb₀ y hy
      · rw [continuousOn_iff_continuous_domRestrict]
        have he : Continuous fun y : {y : D | 1 / 2 ≤ ‖y.1‖} => (f (1, e y.1 y.2)).2 :=
          (continuous_snd.comp f.continuous).comp (continuous_const.prodMk
            ((continuous_ballExpansion.comp continuous_subtype_val).subtype_mk _))
        have hr : domRestrict {y : D | 1 / 2 ≤ ‖y.1‖} b = fun y =>
            realizationSegment (s y.1) v (f (1, e y.1 y.2)).2 (hseg _) :=
          funext fun y => hb₁ y.1 y.2
        rw [hr]
        refine continuous_realization_of_support_subset ({i₀} ∪ V) (fun y =>
          support_realizationSegment_subset _ _ _ (hseg _) (hv.trans Finset.subset_union_left)
            ((hV _ ⟨_, rfl⟩).trans Finset.subset_union_right)) fun i => ?_
        simp only [realizationSegment_apply]
        have h3 : Continuous fun y : {y : D | 1 / 2 ≤ ‖y.1‖} => (s y.1).1 :=
          continuous_subtype_val.comp (hsc.comp continuous_subtype_val)
        exact ((continuous_const.sub h3).mul continuous_const).add
          (h3.mul ((continuous_apply i).comp ((continuous_realization_coe K).comp he)))
    rwa [show {y : D | ‖y.1‖ ≤ 1 / 2} ∪ {y : D | 1 / 2 ≤ ‖y.1‖} = univ from
      eq_univ_of_forall fun y => le_total ‖y.1‖ (1 / 2), continuousOn_univ] at h
  have hl₀ : ∀ y, l (0, y) = y := fun y => Subtype.ext (by simp [l])
  have hl₁ : ∀ y, l (1, y) = ballExpansion y := fun y => Subtype.ext (by simp [l])
  have hE : ∀ y : E, ‖y.1.1‖ = 1 := fun y => mem_sphere_zero_iff_norm.mp y.2
  have hlE : ∀ t (y : E), l (t, y) = y := fun t y => Subtype.ext (by
    change (1 - t.1) • y.1.1 + t.1 • (ballExpansion y.1).1 = y.1.1
    rw [ballExpansion_of_norm_eq_one (hE y), ← add_smul, sub_add_cancel, one_smul])
  refine ⟨⟨fun q => ((H (q.1, l q)).1, b q.2), ?_⟩, fun t y => ?_, fun y => ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk hl))).prodMk
      (hbc.comp continuous_snd)
  · refine Prod.ext ?_ ?_
    · change (H (t, l (t, y.1))).1 = _
      rw [hlE]
      exact congrArg Subtype.val (hH t y)
    · have h : 1 / 2 ≤ ‖y.1.1‖ := by
        rw [hE]
        norm_num
      have hs : s y.1 = 1 := by
        change projIcc 0 1 zero_le_one (2 * ‖y.1.1‖ - 1) = 1
        rw [hE]
        exact projIcc_of_right_le _ (by norm_num)
      have he : e y.1 h = y := Subtype.ext (ballExpansion_of_norm_eq_one (hE y))
      change b y.1 = _
      rw [hb₁ _ h, hs, realizationSegment_one, he, hf₁ t]
  · change (H (0, l (0, y))).1 = _
    rw [hl₀, hH₀]
    rfl
  · exact fun i hi q => hHA i hi _
  · exact fun t y => rfl
  · intro y i hi
    change i ∈ (b y).1.support at hi
    change (H (1, l (1, y))).1 ∈ A i
    rw [hl₁]
    by_cases hy : 1 / 2 ≤ ‖y.1‖
    · rw [hb₁ y hy] at hi
      have hi := support_realizationSegment_subset _ _ _ (hseg _)
        (hv.trans Finset.subset_union_left) Finset.subset_union_right hi
      obtain hi | hi := Finset.mem_union.mp hi
      · exact Finset.mem_singleton.mp hi ▸ hHA i₀ hi₀ _
      · have : (H (1, ballExpansion y)).1 = (f (1, e y hy)).1 :=
          congrArg Subtype.val (hH 1 (e y hy))
        rw [this]
        exact hf _ i hi
    · rw [hb₀ y (not_le.mp hy).le] at hi
      exact Finset.mem_singleton.mp (hv hi) ▸ hHA i₀ hi₀ _

end Ball

/-! ### Construction over the skeleta -/

section Skeleta

variable {ι : Type*} {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {K : AbstractSimplicialComplex ι} (A : ι → Subcomplex (univ : Set X))

/-- The conditions for the construction on a subset `Y` of `X`: a homotopy of maps `Y → X` that
begins with the inclusion and preserves every `A i`, together with a map `b : Y → |K|` such that the
end of the homotopy at `x` lies in `A i` for all vertices `i` of the carrier of `b x`. -/
structure IsCarrierHomotopy {Y : Set X} (f : C(I × Y, X × K.Realization)) : Prop where
  zero : ∀ x, (f (0, x)).1 = x
  mem : ∀ t x i, x.1 ∈ A i → (f (t, x)).1 ∈ A i
  snd : ∀ t x, (f (t, x)).2 = (f (1, x)).2
  carrier : ∀ x, ∀ i ∈ (f (1, x)).2.1.support, (f (1, x)).1 ∈ A i

variable {A}

theorem IsCarrierHomotopy.exists_succ
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, (A i : Set X)).Nonempty → S ∈ K)
    (hc : ⋃ i, (A i : Set X) = univ) {n : ℕ}
    {f : C(I × (skeletonLT (univ : Set X) n : Set X), X × K.Realization)}
    (hf : IsCarrierHomotopy A f) :
    ∃ F : C(I × (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X), X × K.Realization),
      IsCarrierHomotopy A F ∧ ∀ z (x : X) (hx : x ∈ (skeletonLT (univ : Set X) n : Set X)),
        F (z, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) = f (z, ⟨x, hx⟩) := by
  let E : Set (closedBall (0 : Fin n → ℝ) 1) := Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1
  let Φ : ∀ j : cell (univ : Set X) n, C(closedBall (0 : Fin n → ℝ) 1, X) := fun j =>
    ⟨fun y => map n j y, continuous_map_closedBall j⟩
  let a : ∀ (j : cell (univ : Set X) n) (y : E), (skeletonLT (univ : Set X) n : Set X) :=
    fun j y => ⟨map n j y.1, cellFrontier_subset_skeletonLT n j ⟨y.1, y.2, rfl⟩⟩
  have ha : ∀ j, Continuous (a j) := fun j =>
    ((Φ j).continuous.comp continuous_subtype_val).subtype_mk _
  -- the sets that contain an interior point of a cell contain the closed cell
  have hcell : ∀ (j : cell (univ : Set X) n) (y : closedBall (0 : Fin n → ℝ) 1) i, ‖y.1‖ < 1 →
      map n j y ∈ A i → ∀ y', Φ j y' ∈ A i := fun j y i hy hi y' => by
    have h : j ∈ (A i).I n := ((A i).mem_I_iff_of_mem_openCell
      ⟨y.1, mem_ball_zero_iff.mpr hy, rfl⟩).mpr hi
    exact (A i).closedCell_subset_of_mem h ⟨y'.1, y'.2, rfl⟩
  have hex : ∀ j : cell (univ : Set X) n,
      ∃ F : C(I × closedBall (0 : Fin n → ℝ) 1, X × K.Realization),
        (∀ t (y : E), F (t, y) = f (t, a j y)) ∧ (∀ y, (F (0, y)).1 = Φ j y) ∧
        (∀ i, (∀ y, Φ j y ∈ (A i : Set X)) → ∀ q, (F q).1 ∈ (A i : Set X)) ∧
        (∀ t y, (F (t, y)).2 = (F (1, y)).2) ∧
        ∀ y, ∀ i ∈ (F (1, y)).2.1.support, (F (1, y)).1 ∈ (A i : Set X) := fun j => by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hc.symm.subset (mem_univ (map n j 0)))
    exact exists_extension_ball_of_carrier hK (Φ j) (i₀ := i₀)
      (hcell j ⟨0, by simp⟩ i₀ (by simp) hi₀)
      (f.comp ⟨fun q => (q.1, a j q.2), continuous_fst.prodMk ((ha j).comp continuous_snd)⟩)
      (fun y => hf.zero (a j y)) (fun i hi q => hf.mem q.1 (a j q.2) i (hi _))
      (fun t y => hf.snd t (a j y)) fun y => hf.carrier (a j y)
  choose G hG hG₀ hGA hG₁ hGc using hex
  obtain ⟨F, hF, hFG⟩ := exists_continuousMap_prod_skeletonLT_succ f G
    fun j t y hy => hG j t ⟨y, hy⟩
  refine ⟨F, ?_, hF⟩
  -- a point of the skeleton lies in the previous skeleton or in the interior of an `n`-cell
  have hpt : ∀ x : (skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X),
      (∃ y : (skeletonLT (univ : Set X) n : Set X), x.1 = y.1 ∧ ∀ t, F (t, x) = f (t, y)) ∨
        ∃ j, ∃ y : closedBall (0 : Fin n → ℝ) 1, ‖y.1‖ < 1 ∧ x.1 = map n j y ∧
          ∀ t, F (t, x) = G j (t, y) := fun x => by
    obtain hx | ⟨j, y, hy, hx⟩ := mem_skeletonLT_or_exists_map x.2
    · exact .inl ⟨⟨x.1, hx⟩, rfl, fun t => hF t x.1 hx⟩
    · refine .inr ⟨j, ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩, hy, hx.symm, fun t => ?_⟩
      refine Eq.trans ?_ (hFG j t ⟨y, mem_closedBall_zero_iff.mpr hy.le⟩)
      exact congrArg (fun z => F (t, z)) (Subtype.ext hx.symm)
  constructor
  · intro x
    obtain ⟨y, hy, h⟩ | ⟨j, y, -, hx, h⟩ := hpt x
    · rw [h, hf.zero, hy]
    · rw [h, hG₀, hx]
      rfl
  · intro t x i hi
    obtain ⟨y, hy, h⟩ | ⟨j, y, hy, hx, h⟩ := hpt x
    · rw [h]
      exact hf.mem t y i (by rwa [← hy])
    · rw [h]
      exact hGA j i (hcell j y i hy (by rwa [← hx])) _
  · intro t x
    obtain ⟨y, hy, h⟩ | ⟨j, y, hy, hx, h⟩ := hpt x
    · rw [h, h, hf.snd]
    · rw [h, h, hG₁]
  · intro x
    obtain ⟨y, hy, h⟩ | ⟨j, y, hy, hx, h⟩ := hpt x
    · rw [h]
      exact hf.carrier y
    · rw [h]
      exact hGc j y

/-- The extensions over the successive skeleta. -/
private def carrierSeq
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, (A i : Set X)).Nonempty → S ∈ K)
    (hc : ⋃ i, (A i : Set X) = univ)
    (f : {f : C(I × (skeletonLT (univ : Set X) (0 : ℕ) : Set X), X × K.Realization) //
      IsCarrierHomotopy A f}) :
    (j : ℕ) → {f : C(I × (skeletonLT (univ : Set X) ((0 + j : ℕ) : ℕ∞) : Set X),
      X × K.Realization) // IsCarrierHomotopy A f}
  | 0 => f
  | j + 1 => ⟨((carrierSeq hK hc f j).2.exists_succ hK hc).choose,
      ((carrierSeq hK hc f j).2.exists_succ hK hc).choose_spec.1⟩

/-- **Moving the points of a CW complex into the members of a covering.** Let `A` be a covering of
the CW complex `X` by subcomplexes, and let `K` contain the nerve of `A`. Then there are a homotopy
from the identity of `X` to a map `r` that preserves every `A i`, and a map `b : X → |K|`, such that
`r x` lies in `A i` for all vertices `i` of the carrier of `b x`. -/
theorem exists_homotopy_forall_mem_subcomplex
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, (A i : Set X)).Nonempty → S ∈ K)
    (hc : ⋃ i, (A i : Set X) = univ) :
    ∃ (r : C(X, X)) (h : (ContinuousMap.id X).Homotopy r) (b : C(X, K.Realization)),
      (∀ t i, ∀ x ∈ (A i : Set X), h (t, x) ∈ (A i : Set X)) ∧
        ∀ x, ∀ i ∈ (b x).1.support, r x ∈ (A i : Set X) := by
  have he : IsEmpty (skeletonLT (univ : Set X) (0 : ℕ) : Set X) :=
    isEmpty_coe_sort.mpr (skeletonLT_zero_eq_base (C := (univ : Set X)))
  let f₀ : C(I × (skeletonLT (univ : Set X) (0 : ℕ) : Set X), X × K.Realization) :=
    ⟨fun p => he.elim p.2, continuous_of_const fun p => he.elim p.2⟩
  have hf₀ : IsCarrierHomotopy A f₀ :=
    ⟨fun x => he.elim x, fun _ x => he.elim x, fun _ x => he.elim x, fun x => he.elim x⟩
  let F := carrierSeq hK hc ⟨f₀, hf₀⟩
  obtain ⟨G, hG⟩ := exists_continuousMap_prod_complex_of_skeletonLT (k := 0)
    (F := fun j => (F j).1)
    fun j => ((F j).2.exists_succ hK hc).choose_spec.2
  -- every point lies in a skeleton
  have hpt : ∀ x : X, ∃ j, ∃ y : (skeletonLT (univ : Set X) ((0 + j : ℕ) : ℕ∞) : Set X),
      x = y.1 ∧ ∀ t, G (t, ⟨x, mem_univ x⟩) = (F j).1 (t, y) := fun x => by
    obtain ⟨j, hj⟩ := exists_mem_skeletonLT_add (C := (univ : Set X)) 0 (mem_univ x)
    exact ⟨j, ⟨x, hj⟩, rfl, fun t => hG j t x hj⟩
  have hu : Continuous fun x : X => (⟨x, mem_univ x⟩ : (univ : Set X)) := by fun_prop
  refine ⟨⟨fun x => (G (1, ⟨x, mem_univ x⟩)).1, by fun_prop⟩, {
    toFun := fun p => (G (p.1, ⟨p.2, mem_univ p.2⟩)).1
    continuous_toFun := by fun_prop
    map_zero_left := fun x => ?_
    map_one_left := fun x => rfl }, ⟨fun x => (G (1, ⟨x, mem_univ x⟩)).2, by fun_prop⟩,
    fun t i x hi => ?_, fun x => ?_⟩
  · obtain ⟨j, y, rfl, h⟩ := hpt x
    rw [h, (F j).2.zero]
    rfl
  · obtain ⟨j, y, rfl, h⟩ := hpt x
    change (G (t, _)).1 ∈ _
    rw [h]
    exact (F j).2.mem t y i hi
  · obtain ⟨j, y, rfl, h⟩ := hpt x
    change ∀ i ∈ (G (1, _)).2.1.support, (G (1, _)).1 ∈ _
    rw [h]
    exact (F j).2.carrier y

end Skeleta

/-! ### The projection lemma -/

section Main

variable {ι X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {K : AbstractSimplicialComplex ι} {A : ι → Subcomplex (univ : Set X)}

/-- A map on the product of a locally compact space with a space of the nerve diagram of a family of
subcomplexes is continuous if its compositions with maps of balls are continuous. -/
theorem continuous_prod_nerveDiagram_obj {Z W : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace W] {v : (ofPoset (Face K)).nerve.Simplex 0}
    {g : Z × (nerveDiagram K fun i => (A i : Set X)).obj v → W}
    (h : ∀ (n : ℕ) (φ : C(closedBall (0 : Fin n → ℝ) 1,
      (nerveDiagram K fun i => (A i : Set X)).obj v)),
        Continuous fun p : Z × closedBall (0 : Fin n → ℝ) 1 => g (p.1, φ p.2)) :
    Continuous g := by
  let S : Face K := Chain.obj v 0
  obtain ⟨E, hE⟩ := exists_subcomplex_eq_biInter A (K.isRelLowerSet_faces S.2).1
  let e : (E : Set X) ≃ₜ (nerveDiagram K fun i => (A i : Set X)).obj v :=
    Homeomorph.setCongr hE
  have hg : Continuous fun p : Z × (E : Set X) => g (p.1, e p.2) := by
    rw [continuous_prod_complex_iff]
    refine ⟨fun n j => h n ⟨fun y => e ⟨map n j y, closedCell_subset_complex n j ⟨y, y.2, rfl⟩⟩,
      e.continuous.comp ((continuous_map_closedBall j).subtype_mk _)⟩, ?_⟩
    exact continuous_of_const fun p => p.2.2.elim
  exact (hg.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))).congr
    fun p => congrArg (fun x => g (p.1, x)) (e.apply_symm_apply p.2)

/-- A map on the product of the unit interval with the homotopy colimit of the nerve diagram of a
family of subcomplexes is continuous if its compositions with maps of the compact spaces
`([0, 1] × σ) × D`, for a simplex `σ` and a ball `D`, are continuous. -/
theorem continuous_prod_hocolim_of_comp {W : Type*} [TopologicalSpace W]
    {G : I × hocolim (nerveDiagram K fun i => (A i : Set X)) → W}
    (h : ∀ (n m : ℕ) (φ : C((I × StdSimplex ℝ (Fin (n + 1))) × closedBall (0 : Fin m → ℝ) 1,
      I × hocolim (nerveDiagram K fun i => (A i : Set X)))), Continuous fun q => G (φ q)) :
    Continuous G := by
  refine continuous_prod_hocolim fun n a => ?_
  let g : (I × StdSimplex ℝ (Fin (n + 1))) ×
      (nerveDiagram K fun i => (A i : Set X)).obj (vertex a 0) → W := fun q =>
    G (q.1.1, hocolimPoint _ a q.1.2 q.2)
  have hg : Continuous g := continuous_prod_nerveDiagram_obj fun m φ =>
    h n m ⟨fun q => (q.1.1, hocolimPoint _ a q.1.2 (φ q.2)),
      (continuous_fst.comp continuous_fst).prodMk ((continuous_hocolimPoint _ a).comp
        ((continuous_snd.comp continuous_fst).prodMk (φ.continuous.comp continuous_snd)))⟩
  exact hg.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

end Main

section Section

variable {ι X : Type u} [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {U : ι → Set X}
  {r : C(X, X)} {b : C(X, K.Realization)}

/-- The map `x ↦ (b x, r x)` to the homotopy colimit of the nerve diagram, where `r x` lies in `U i`
for all vertices `i` of the carrier of `b x`. -/
def carrierSection (hb : ∀ x, ∀ i ∈ (b x).1.support, r x ∈ U i) (x : X) :
    hocolim (nerveDiagram K U) := nerveMk (b x) (r x) (hb x)

theorem nerveBase_carrierSection (hb : ∀ x, ∀ i ∈ (b x).1.support, r x ∈ U i) (x : X) :
    nerveBase K U (carrierSection hb x) = b x := nerveBase_nerveMk _ _ _

theorem nerveProj_carrierSection (hb : ∀ x, ∀ i ∈ (b x).1.support, r x ∈ U i) (x : X) :
    nerveProj K U (carrierSection hb x) = r x := nerveProj_nerveMk _ _ _

theorem exists_mem_support_subset_carrier (hrU : ∀ i, ∀ x ∈ U i, r x ∈ U i)
    (hb : ∀ x, ∀ i ∈ (b x).1.support, r x ∈ U i)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K)
    (z : hocolim (nerveDiagram K U)) : ∃ S ∈ K, (nerveBase K U z).1.support ⊆ S ∧
      (b (nerveProj K U z)).1.support ⊆ S := by
  classical
  have hm : ∀ i ∈ (nerveBase K U z).1.support ∪ (b (nerveProj K U z)).1.support,
      r (nerveProj K U z) ∈ U i := fun i hi => (Finset.mem_union.mp hi).elim
    (fun hi => hrU i _ (nerveProj_mem z hi)) (hb _ i)
  exact ⟨_, hK _ ((K.isRelLowerSet_faces (K.support_mem _)).1.mono Finset.subset_union_left)
    ⟨_, mem_iInter₂.mpr hm⟩, Finset.subset_union_left, Finset.subset_union_right⟩

variable (hrU : ∀ i, ∀ x ∈ U i, r x ∈ U i) (hb : ∀ x, ∀ i ∈ (b x).1.support, r x ∈ U i)
  (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K)

/-- The straight line from the first coordinate of a point `(c, x)` of the homotopy colimit to
`b x`. -/
def carrierSegment (q : I × hocolim (nerveDiagram K U)) : K.Realization :=
  realizationSegment q.1 (nerveBase K U q.2) (b (nerveProj K U q.2))
    (exists_mem_support_subset_carrier hrU hb hK q.2)

theorem mem_of_mem_support_carrierSegment (q : I × hocolim (nerveDiagram K U)) :
    ∀ i ∈ (carrierSegment hrU hb hK q).1.support, r (nerveProj K U q.2) ∈ U i := fun i hi => by
  classical
  exact (Finset.mem_union.mp (support_realizationSegment_subset q.1 _ _
    (exists_mem_support_subset_carrier hrU hb hK q.2) Finset.subset_union_left
      Finset.subset_union_right hi)).elim (fun hi => hrU i _ (nerveProj_mem q.2 hi)) (hb _ i)

/-- The homotopy `(t, (c, x)) ↦ ((1 - t) c + t b x, r x)` of maps of the homotopy colimit. -/
def carrierLine (q : I × hocolim (nerveDiagram K U)) : hocolim (nerveDiagram K U) :=
  nerveMk (carrierSegment hrU hb hK q) (r (nerveProj K U q.2))
    (mem_of_mem_support_carrierSegment hrU hb hK q)

theorem nerveBase_carrierLine (q : I × hocolim (nerveDiagram K U)) :
    nerveBase K U (carrierLine hrU hb hK q) = carrierSegment hrU hb hK q := nerveBase_nerveMk _ _ _

theorem nerveProj_carrierLine (q : I × hocolim (nerveDiagram K U)) :
    nerveProj K U (carrierLine hrU hb hK q) = r (nerveProj K U q.2) := nerveProj_nerveMk _ _ _

/-- If the maps `x ↦ (b x, r x)` and `carrierLine` are continuous, and `r` is the end of a homotopy
that begins with the identity and preserves the sets `U i`, then the projection of the homotopy
colimit to `X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_nerveProj_of_carrier (h : (ContinuousMap.id X).Homotopy r)
    (hU : ∀ t i, ∀ x ∈ U i, h (t, x) ∈ U i) (hs : Continuous (carrierSection hb))
    (hl : Continuous (carrierLine hrU hb hK)) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U := by
  obtain ⟨m, hm₁, hm₂, hm⟩ := exists_homotopic_nerveShift (K := K) h hU
  have h₂ : m.Homotopic ((⟨carrierSection hb, hs⟩ : C(X, _)).comp (nerveProj K U)) := ⟨{
    toContinuousMap := ⟨carrierLine hrU hb hK, hl⟩
    map_zero_left := fun z => nerveHocolim_ext ((nerveBase_carrierLine hrU hb hK (0, z)).trans
      ((realizationSegment_zero _ _ _).trans (hm₁ z).symm))
      ((nerveProj_carrierLine hrU hb hK (0, z)).trans (hm₂ z).symm)
    map_one_left := fun z => nerveHocolim_ext ((nerveBase_carrierLine hrU hb hK (1, z)).trans
      ((realizationSegment_one _ _ _).trans (nerveBase_carrierSection hb _).symm))
      ((nerveProj_carrierLine hrU hb hK (1, z)).trans (nerveProj_carrierSection hb _).symm) }⟩
  have h₃ : (nerveProj K U).comp ⟨carrierSection hb, hs⟩ = r :=
    ContinuousMap.ext (nerveProj_carrierSection hb)
  exact ⟨⟨nerveProj K U, ⟨carrierSection hb, hs⟩, (hm.trans h₂).symm, by
    rw [h₃]
    exact ⟨h.symm⟩⟩, rfl⟩

/-- Continuity of `x ↦ (b x, r x)` along maps of compact spaces, for closed sets `U i`. -/
theorem continuous_carrierSection_comp (hUc : ∀ i, IsClosed (U i)) {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] (φ : C(Z, X)) : Continuous fun z => carrierSection hb (φ z) := by
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range (b.comp φ).continuous)
  refine continuous_nerveHocolim_of_isClosed hUc ?_ (fun i => ?_)
    fun y => ⟨V, .of_forall fun y => ?_⟩
  · simp only [nerveProj_carrierSection]
    exact r.continuous.comp φ.continuous
  · simp only [nerveBase_carrierSection]
    exact (continuous_apply i).comp ((continuous_realization_coe K).comp (b.comp φ).continuous)
  · rw [nerveBase_carrierSection]
    exact hV _ ⟨y, rfl⟩

/-- Continuity of `carrierLine` along maps of compact spaces, for closed sets `U i`. -/
theorem continuous_carrierLine_comp (hUc : ∀ i, IsClosed (U i)) {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] (φ : C(Z, I × hocolim (nerveDiagram K U))) :
    Continuous fun z => carrierLine hrU hb hK (φ z) := by
  classical
  have hp := (nerveProj K U).continuous.comp (continuous_snd.comp φ.continuous)
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range (b.continuous.comp hp))
  obtain ⟨W, hW⟩ := exists_finset_support_subset_of_isCompact
    (isCompact_range ((nerveBase K U).continuous.comp (continuous_snd.comp φ.continuous)))
  refine continuous_nerveHocolim_of_isClosed hUc ?_ (fun i => ?_)
    fun q => ⟨W ∪ V, .of_forall fun q => ?_⟩
  · simp only [nerveProj_carrierLine]
    exact r.continuous.comp hp
  · simp only [nerveBase_carrierLine, carrierSegment, realizationSegment_apply]
    have h1 : Continuous fun z => (φ z).1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp φ.continuous)
    have h2 := (continuous_nerveBase_apply (K := K) (U := U) i).comp
      (continuous_snd.comp φ.continuous)
    exact ((continuous_const.sub h1).mul h2).add (h1.mul ((continuous_apply i).comp
      ((continuous_realization_coe K).comp (b.continuous.comp hp))))
  · simp only [nerveBase_carrierLine, carrierSegment]
    exact support_realizationSegment_subset _ _ _
      (exists_mem_support_subset_carrier hrU hb hK _) ((hW _ ⟨q, rfl⟩).trans
        Finset.subset_union_left) ((hV _ ⟨q, rfl⟩).trans Finset.subset_union_right)

end Section

section Main

variable {ι X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {K : AbstractSimplicialComplex ι} {A : ι → Subcomplex (univ : Set X)}

/-- **The projection lemma for coverings of CW complexes by subcomplexes.** Let `A` be a covering of
the CW complex `X` by subcomplexes; it may be infinite and need not be locally finite. Let `K` be
the nerve of `A` or a larger complex. Then the projection of the homotopy colimit of the nerve
diagram to `X` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_nerveProj_of_iUnion_subcomplex (hc : ⋃ i, (A i : Set X) = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, (A i : Set X)).Nonempty → S ∈ K) :
    ∃ e : hocolim (nerveDiagram K fun i => (A i : Set X)) ≃ₕ X,
      e.toFun = nerveProj K fun i => (A i : Set X) := by
  have hUc : ∀ i, IsClosed (A i : Set X) := fun i => (A i).closed
  obtain ⟨r, h, b, hU, hb⟩ := exists_homotopy_forall_mem_subcomplex hK hc
  have hrU : ∀ i, ∀ x ∈ (A i : Set X), r x ∈ (A i : Set X) := fun i x hx => by
    have := hU 1 i x hx
    rwa [h.apply_one] at this
  refine exists_homotopyEquiv_nerveProj_of_carrier (U := fun i => (A i : Set X)) hrU hb hK h hU
    ?_ ?_
  · suffices Continuous fun x : (univ : Set X) =>
        carrierSection (U := fun i => (A i : Set X)) hb x from
      this.comp (continuous_id.subtype_mk mem_univ)
    rw [continuous_complex_iff]
    exact ⟨fun n j => continuous_carrierSection_comp (U := fun i => (A i : Set X)) hb hUc
      ⟨fun y : closedBall (0 : Fin n → ℝ) 1 => map n j y, continuous_map_closedBall j⟩,
        continuous_of_const fun x => x.2.elim⟩
  · exact continuous_prod_hocolim_of_comp fun n m φ =>
      continuous_carrierLine_comp (U := fun i => (A i : Set X)) hrU hb hK hUc φ

end Main

end TopComb
