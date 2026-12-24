module

public import TopComb.Cech.Finitistic
public import TopComb.Cech.TorusDimensionConnected
public import TopComb.Dimension.OrbitSpace
public import TopComb.EquivariantHomotopy.TorusRep.Polydisc
public import TopComb.GCW.OpenCell
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.LashofComplex
public import TopComb.TransformationGroups.OneTypeExtension

/-!
# Orbit spaces of finite-dimensional complexes over a torus

Let `T` be a torus and `X` a `T`-complex of bounded dimension, with an arbitrary number of cells.
For a closed subgroup `S` of `T` the orbit space `X/S` is a paracompact Hausdorff space of finite
covering dimension (`hasCoveringDimLE_orbitQuotient`); hence it is finitistic
(`finitistic_orbitQuotient`).

A cell `T/H × Dⁿ` of `X` contributes to `X/S` the open set `T/HS × int Dⁿ`. Its parts
`T/HS × {|z| ≤ r}`, `r < 1`, are closed in `X/S`, and they are orbit spaces of free actions of `HS`
on subspaces of a Euclidean space. The skeleta are treated by induction, with Dowker's theorem on
closed subsets of a complement.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise

namespace TopComb.TorusRep

universe u

section Pieces

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

omit [IsTopologicalGroup T] in
/-- The product of a torus of rank `k` and an `n`-ball has dimension at most `2k + n`. -/
theorem hasCoveringDimLE_torus_ball {k : ℕ} (e : T ≃ₜ* (Fin k → Circle)) (n : ℕ) (r : ℝ) :
    HasCoveringDimLE (T × Triv (Metric.closedBall (0 : Fin n → ℝ) r)) (2 * k + n) := by
  let E := (Fin k → ℂ) × (Fin n → ℝ)
  have hE : Module.finrank ℝ E = 2 * k + n := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    simp [mul_comm]
  let φ : E ≃L[ℝ] (Fin (2 * k + n) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin])
  have h1 : HasCoveringDimLE E (2 * k + n) :=
    (φ.toHomeomorph.hasCoveringDimLE _).mpr (hasCoveringDimLE_pi_real _)
  have : CompactSpace (Metric.closedBall (0 : Fin n → ℝ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : T × Triv (Metric.closedBall (0 : Fin n → ℝ) r) → E :=
    fun p => (fun i => (e p.1 i : ℂ), (p.2 : Metric.closedBall (0 : Fin n → ℝ) r).1)
  have hf : Continuous f :=
    (continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp (e.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd)
  have hi : Function.Injective f := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    have h2 : e t = e t' := funext fun i => Circle.ext (congrFun (congrArg Prod.fst h) i)
    exact Prod.ext (e.injective h2) (Subtype.ext (congrArg Prod.snd h))
  exact (hf.isClosedEmbedding hi).hasCoveringDimLE h1

variable {X : Type u} [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X]

/-- The part of the orbit space `X/S` given by the points `[t φ_j(z)]`, `|z| ≤ r`, of the cell
`j`. -/
def orbitCellPart {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} T A B n) (S : Subgroup T)
    (j : c.ι) (r : ℝ) : Set (orbitRel.Quotient S X) :=
  Quotient.mk (orbitRel S X) '' {y | ∃ g : T, ∃ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ ≤ r ∧
    g • c.charMap j x = y}

/-- The closed parts of the cells in the orbit space `X/S` have dimension at most `2k + n`. -/
theorem hasCoveringDimLE_orbitCellPart {k : ℕ} (e : T ≃ₜ* (Fin k → Circle)) [T2Space X]
    {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} T A B n) {S : Subgroup T}
    (hS : IsClosed (S : Set T)) (j : c.ι) {r : ℝ} (hr : r < 1) :
    HasCoveringDimLE (orbitCellPart c S j r) (2 * k + n) := by
  have hT2 : T2Space T := e.symm.toHomeomorph.t2Space
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have : T2Space (orbitRel.Quotient S X) := t2Space_orbitRel_quotient
  let H := c.isotropy j
  let N : Subgroup T := H ⊔ S
  have hN : IsClosed (N : Set T) := by
    rw [show (N : Set T) = (H : Set T) * (S : Set T) from Subgroup.mul_normal H S]
    exact ((c.isClosed_isotropy j).isCompact.mul hS.isCompact).isClosed
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hTL : TopologicalGroup.IsFiniteDimRealLieGroup T :=
    .of_continuousMulEquiv (Cech.TorusDimension.torus_lie k) e
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hTL N hN
  let B' := Metric.closedBall (0 : Fin n → ℝ) r
  have : CompactSpace B' := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P := T × Triv B'
  have : TopologicalSpace.MetrizableSpace T := e.toHomeomorph.isEmbedding.metrizableSpace
  have : TopologicalSpace.MetrizableSpace (Triv B') :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace B')
  have hfree (x : P) : orbitTypeOf N x = OrbitType.mk ⊥ := by
    refine congrArg OrbitType.mk ?_
    rw [eq_bot_iff]
    intro g hg
    have h1 : (g : T) * x.1 = x.1 := congrArg Prod.fst (mem_stabilizer_iff.mp hg)
    exact Subgroup.mem_bot.mpr (Subtype.ext (mul_eq_right.mp h1))
  have hQ : HasCoveringDimLE (orbitRel.Quotient N P) (2 * k + n) :=
    hasCoveringDimLE_orbitRel_quotient_of_forall_orbitTypeOf_eq hNL hfree
      (hasCoveringDimLE_torus_ball e n r)
  let z (b : Triv B') : CubeDisk n := ⟨(b : B').1, Metric.closedBall_subset_closedBall hr.le b.2⟩
  have hz : Continuous z := (continuous_subtype_val (p := (· ∈ B'))).subtype_mk _
  have hzn (b : Triv B') : ‖(z b : Fin n → ℝ)‖ ≤ r := mem_closedBall_zero_iff.mp b.2
  let f₀ : P → orbitRel.Quotient S X := fun p => Quotient.mk _ (p.1 • c.charMap j (z p.2))
  have hf₀ : Continuous f₀ := continuous_quotient_mk'.comp
    (continuous_fst.smul ((c.charMap j).continuous.comp (hz.comp continuous_snd)))
  have hrel (p q : P) : f₀ p = f₀ q ↔ orbitRel N P p q := by
    constructor
    · intro h
      obtain ⟨s, hs⟩ := Quotient.exact h
      have hs' : ((s : T) * q.1) • c.charMap j (z q.2) = p.1 • c.charMap j (z p.2) := by
        rw [mul_smul]; exact hs
      obtain ⟨-, h2, h3⟩ := c.injective ((hzn _).trans_lt hr) ((hzn _).trans_lt hr) hs'
      refine ⟨⟨p.1 * q.1⁻¹, ?_⟩, Prod.ext (inv_mul_cancel_right _ _) ?_⟩
      · have h4 : p.1 * q.1⁻¹ = (((s : T) * q.1)⁻¹ * p.1) * s := by
          rw [mul_inv, mul_right_comm, mul_right_comm (s : T)⁻¹, inv_mul_cancel, one_mul, mul_comm]
        rw [h4]
        exact N.mul_mem (Subgroup.mem_sup_left h3) (Subgroup.mem_sup_right s.2)
      · exact (Subtype.ext (congrArg (fun w : CubeDisk n => (w : Fin n → ℝ)) h2) : (q.2 : B') = p.2)
    · rintro ⟨⟨a, ha⟩, h⟩
      obtain ⟨b, hb, s, hs, rfl⟩ := Subgroup.mem_sup.mp ha
      have h1 : b * s * q.1 = p.1 := (Prod.ext_iff.mp h).1
      have h2 : q.2 = p.2 := (Prod.ext_iff.mp h).2
      refine Quotient.sound ⟨⟨s, hs⟩, ?_⟩
      change s • q.1 • c.charMap j (z q.2) = p.1 • c.charMap j (z p.2)
      rw [← h1, ← h2, smul_smul, mul_assoc, mul_comm b, mul_smul (s * q.1), c.smul_charMap j b hb]
  let f : orbitRel.Quotient N P → orbitCellPart c S j r :=
    Quotient.lift (fun p => ⟨f₀ p, _, ⟨p.1, z p.2, hzn _, rfl⟩, rfl⟩)
      fun p q h => Subtype.ext ((hrel p q).mpr h)
  have hf : Continuous f := (hf₀.subtype_mk _).quotient_lift _
  have hfi : Function.Injective f := fun a b h => by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    exact Quotient.sound ((hrel p q).mp (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨_, _, ⟨g, x, hx, rfl⟩, rfl⟩
    exact ⟨Quotient.mk _ (g, ⟨x.1, mem_closedBall_zero_iff.mpr hx⟩), rfl⟩
  have : CompactSpace P := inferInstance
  have hh := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  exact (hh.hasCoveringDimLE _).mp hQ

end Pieces

section Complexes

/-- The dimension of a closed subset of a closed subspace is computed in the ambient space. -/
theorem hasCoveringDimLE_of_image {Z : Type*} [TopologicalSpace Z] {E : Set Z} {Λ : Set E} {n : ℕ}
    (h : HasCoveringDimLE (Subtype.val '' Λ : Set Z) n) : HasCoveringDimLE Λ n :=
  ((IsEmbedding.subtypeVal.homeomorphImage Λ).hasCoveringDimLE n).mpr h

variable {T X : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] {k : ℕ}

/-- The covering dimension of closed subsets of the orbit spaces of the skeleta. -/
theorem hasCoveringDimLE_of_subset_skeleton (e : T ≃ₜ* (Fin k → Circle))
    (K : GCWComplex T (univ : Set X)) {S : Subgroup T} (hS : IsClosed (S : Set T)) {n : ℕ} :
    ∀ m ≤ n + 1, ∀ E : Set (orbitRel.Quotient S X), IsClosed E →
      E ⊆ Quotient.mk (orbitRel S X) '' K.skeletonLT m → HasCoveringDimLE E (2 * k + n) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have : T2Space T := e.symm.toHomeomorph.t2Space
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  have : T2Space (orbitRel.Quotient S X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient S X) := paracompactSpace_orbitRel_quotient
  let q : X → orbitRel.Quotient S X := Quotient.mk (orbitRel S X)
  have hq : IsClosedMap q := isClosedMap_orbitRel_mk
  -- the images of sets invariant under `T`
  have hinv {A : Set X} (hA : ∀ (g : T), ∀ x ∈ A, g • x ∈ A) (x : X) (h : q x ∈ q '' A) :
      x ∈ A := by
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨s, hs⟩ := Quotient.exact h
    have h1 : (s : T) • x = a := hs
    have h2 := hA (s : T)⁻¹ a ha
    rwa [← h1, inv_smul_smul] at h2
  intro m
  induction m with
  | zero =>
    intro _ E _ hE
    have : IsEmpty E := ⟨fun x => by
      obtain ⟨y, hy, -⟩ := hE x.2
      rw [K.skeletonLT_zero] at hy
      exact hy⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  | succ m ih =>
    intro hm E hE hEm
    have hYm : IsClosed (q '' K.skeletonLT m) := hq _ (K.isClosed_skeletonLT m)
    have : NormalSpace E := hE.isClosedEmbedding_subtypeVal.normalSpace
    refine hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl
      (A := (Subtype.val ⁻¹' (q '' K.skeletonLT m) : Set E))
      (hYm.preimage continuous_subtype_val) ?_ fun Λ hΛ hΛm => ?_
    · refine hasCoveringDimLE_of_image (ih (Nat.le_of_succ_le hm) _ ?_ ?_)
      · rw [Subtype.image_preimage_coe]
        exact hE.inter hYm
      · rw [Subtype.image_preimage_coe]
        exact inter_subset_right
    refine hasCoveringDimLE_of_image ?_
    have hF : IsClosed (Subtype.val '' Λ : Set (orbitRel.Quotient S X)) :=
      hE.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ
    have hFm : (Subtype.val '' Λ : Set (orbitRel.Quotient S X)) ⊆
        q '' K.skeletonLT (m + 1) \ q '' K.skeletonLT m := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hEm x.2, hΛm hx⟩
    generalize (Subtype.val '' Λ : Set (orbitRel.Quotient S X)) = F at hF hFm
    have : NormalSpace F := hF.isClosedEmbedding_subtypeVal.normalSpace
    let c := K.cells m
    let O (j : c.ι) : Set F := Subtype.val ⁻¹' (q '' c.openCell j)
    have hOinv (j : c.ι) (g : T) (x : X) (hx : x ∈ c.openCell j) : g • x ∈ c.openCell j := by
      obtain ⟨g', y, hy, rfl⟩ := hx
      exact ⟨g * g', y, hy, mul_smul _ _ _⟩
    have hOcov : ⋃ j, O j = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨⟨y, hy, hyx⟩, hx⟩ := hFm x.2
      obtain ⟨j, g, z, hz, hgz⟩ := c.exists_eq y hy fun h => hx ⟨y, h, hyx⟩
      exact mem_iUnion.mpr ⟨j, y, ⟨g, z, hz, hgz⟩, hyx⟩
    have hOpen (j : c.ι) : IsOpen (O j) := by
      have h1 : O j = (Subtype.val ⁻¹' (q '' (K.skeletonLT (m + 1) \ c.openCell j)) : Set F)ᶜ := by
        ext x
        obtain ⟨⟨y, hy, hyx⟩, -⟩ := hFm x.2
        simp only [O, mem_preimage, mem_compl_iff, ← hyx]
        constructor
        · intro h h'
          have h2 := hinv (hOinv j) y h
          have h3 := hinv (A := K.skeletonLT (m + 1) \ c.openCell j) (fun g x hx =>
            ⟨K.smul_mem_skeletonLT g hx.1, fun h => hx.2 (by
              have := hOinv j g⁻¹ _ h
              rwa [inv_smul_smul] at this)⟩) y h'
          exact h3.2 h2
        · intro h
          by_contra h'
          exact h ⟨y, ⟨hy, fun hyj => h' ⟨y, hyj, rfl⟩⟩, rfl⟩
      rw [h1]
      exact ((hq _ (c.isClosed_diff_openCell (K.isClosed_skeletonLT m) j)).preimage
        continuous_subtype_val).isOpen_compl
    have hdisj (x : F) (i j : c.ι) (hi : x ∈ O i) (hj : x ∈ O j) : i = j := by
      obtain ⟨y, hy, hyx⟩ := hi
      have h1 : y ∈ c.openCell j := hinv (hOinv j) y (by rw [hyx]; exact hj)
      obtain ⟨g, z, hz, h2⟩ := hy
      obtain ⟨g', z', hz', h3⟩ := h1
      exact (c.injective hz hz' (h2.trans h3.symm)).1
    refine PointFinite.hasCoveringDimLT_of_isOpen_cover (O := O)
      (fun x => (show {i | x ∈ O i}.Subsingleton from fun i hi j hj => hdisj x i j hi hj).finite)
      hOpen hOcov fun j Λ' hΛ' hΛj => ?_
    refine hasCoveringDimLE_of_image ?_
    have hF' : IsClosed (Subtype.val '' Λ' : Set (orbitRel.Quotient S X)) :=
      hF.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ'
    have hFj : (Subtype.val '' Λ' : Set (orbitRel.Quotient S X)) ⊆ q '' c.openCell j := by
      rintro _ ⟨x, hx, rfl⟩
      exact hΛj hx
    generalize (Subtype.val '' Λ' : Set (orbitRel.Quotient S X)) = F' at hF' hFj
    have : NormalSpace F' := hF'.isClosedEmbedding_subtypeVal.normalSpace
    have hr (l : ℕ) : 1 - 1 / ((l : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
    have hpart (l : ℕ) : IsClosed (orbitCellPart c S j (1 - 1 / ((l : ℝ) + 1))) :=
      hq _ (c.isClosed_cellPart j (hr l))
    refine hasCoveringDimLE_of_countable_isClosed_cover
      (F := fun l : ℕ => (Subtype.val ⁻¹' orbitCellPart c S j (1 - 1 / ((l : ℝ) + 1)) : Set F'))
      (fun l => (hpart l).preimage continuous_subtype_val) (eq_univ_of_forall fun x => ?_)
      fun l => ?_
    · obtain ⟨y, ⟨g, z, hz, hy⟩, hyx⟩ := hFj x.2
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact mem_iUnion.mpr ⟨l, y, ⟨g, z, by linarith, hy⟩, hyx⟩
    · have h1 : HasCoveringDimLE (orbitCellPart c S j (1 - 1 / ((l : ℝ) + 1))) (2 * k + n) :=
        (hasCoveringDimLE_orbitCellPart e c hS j (hr l)).mono (by omega)
      refine hasCoveringDimLE_of_image ?_
      rw [Subtype.image_preimage_coe]
      exact (hF'.inter (hpart l)).hasCoveringDimLE_of_subset inter_subset_right h1

/-- **The dimension of orbit spaces of complexes over a torus.** If the `T`-complex `X` has cells
of dimension at most `n` only, and `T` has rank `k`, then `X/S` has covering dimension at most
`2k + n` for each closed subgroup `S` of `T`. -/
theorem hasCoveringDimLE_orbitQuotient (e : T ≃ₜ* (Fin k → Circle))
    (K : GCWComplex T (univ : Set X)) {n : ℕ} (hn : K.skeleton n = univ) {S : Subgroup T}
    (hS : IsClosed (S : Set T)) : HasCoveringDimLE (orbitRel.Quotient S X) (2 * k + n) := by
  refine ((Homeomorph.Set.univ _).hasCoveringDimLE _).mp
    (hasCoveringDimLE_of_subset_skeleton e K hS (n + 1) le_rfl univ isClosed_univ fun x _ => ?_)
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
  exact ⟨y, by rw [show K.skeletonLT (n + 1) = univ from hn]; trivial, rfl⟩

/-- The orbit spaces `X/S` of a `T`-complex `X` of bounded dimension are finitistic, for the closed
subgroups `S` of the torus `T`. -/
theorem finitistic_orbitQuotient (e : T ≃ₜ* (Fin k → Circle))
    (K : GCWComplex T (univ : Set X)) {n : ℕ} (hn : K.skeleton n = univ) {S : Subgroup T}
    (hS : IsClosed (S : Set T)) : Cech.Finitistic (orbitRel.Quotient S X) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have : T2Space T := e.symm.toHomeomorph.t2Space
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  have : T2Space (orbitRel.Quotient S X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient S X) := paracompactSpace_orbitRel_quotient
  exact Cech.finitistic_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.mpr (hasCoveringDimLE_orbitQuotient e K hn hS))

end Complexes

end TopComb.TorusRep
