module

public import TopComb.TransformationGroups.PlumbingTree.Manifold
public import TopComb.TransformationGroups.PlumbingTree.TreeInduction
public import TopComb.TransformationGroups.PlumbingOneTangent
public import TopComb.TransformationGroups.SigmaHomology.Homology
public import TopComb.TransformationGroups.SemifreeDisks.VanKampenRemoval
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-!
# The boundary of a plumbing along a tree is simply connected

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 269–272: for a tree `T` and `n ≥ 3` the boundary `∂P^{2n}(T)` is simply connected.

The boundary is covered by the open sets `S_v`, the unit vectors of the copy `v` outside the
plumbing disks, and `N_e`, a neighbourhood `S^{n-1} × S^{n-1} × (-1, 1)` of the corner of an edge
`e`. The set `S_v` is simply connected, because it arises from the simply connected manifold
`V_{n+1,2}` by removing disjoint copies of `Dⁿ × S^{n-1}`. If `v` is adjacent to exactly one vertex
`p` of a set `W` of vertices, then `N_{pv}` meets the part of `W` in `S_p ∩ N_{pv}`, and `S_v` meets
the union of these sets in `S_v ∩ N_{pv}`; both are connected, so van Kampen's theorem applies.

* `TopComb.TangentDisk.simplyConnectedSpace_freeUnit`: `S_v` is simply connected.
* `TopComb.GraphPlumbingBoundary.simplyConnectedSpace`: the theorem.
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopComb.SemifreeDisks

namespace TopComb

open TangentDisk (nodeChart)

variable {m k : ℕ} {T : SimpleGraph (Fin k)}

/-! ### Spherical shells -/

/-- **A spherical shell** `{a < |x| < b}` is `S^{n-1} × (a, b)`. -/
def shellHomeomorph (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    {x : EuclideanSpace ℝ (Fin (m + 1)) | a < ‖x‖ ∧ ‖x‖ < b} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ioo a b where
  toFun x := (⟨‖x.1‖⁻¹ • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ha.trans_lt x.2.1).ne']⟩, ⟨‖x.1‖, x.2⟩)
  invFun p := ⟨p.2.1 • p.1.1, by
    have h : ‖p.2.1 • p.1.1‖ = p.2.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
        Real.norm_of_nonneg (ha.trans p.2.2.1.le)]
    rw [mem_ofPred_eq, h]
    exact p.2.2⟩
  left_inv x := Subtype.ext (by
    change ‖x.1‖ • ‖x.1‖⁻¹ • x.1 = x.1
    rw [smul_smul, mul_inv_cancel₀ (ha.trans_lt x.2.1).ne', one_smul])
  right_inv p := by
    have h₀ := ha.trans_lt p.2.2.1
    have h : ‖p.2.1 • p.1.1‖ = p.2.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_of_nonneg h₀.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
    change ‖p.2.1 • p.1.1‖⁻¹ • p.2.1 • p.1.1 = p.1.1
    rw [h, smul_smul, inv_mul_cancel₀ h₀.ne', one_smul]
  continuous_toFun := by
    have h : Continuous fun x : {x : EuclideanSpace ℝ (Fin (m + 1)) | a < ‖x‖ ∧ ‖x‖ < b} => ‖x.1‖ :=
      continuous_subtype_val.norm
    exact (((h.inv₀ fun x => (ha.trans_lt x.2.1).ne').smul continuous_subtype_val).subtype_mk
      _).prodMk (h.subtype_mk _)
  continuous_invFun := ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem simplyConnectedSpace_Ioo {a b : ℝ} (h : a < b) : SimplyConnectedSpace (Ioo a b) :=
  have := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 h)
  inferInstance

theorem simplyConnectedSpace_shell (hm : 2 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    SimplyConnectedSpace {x : EuclideanSpace ℝ (Fin (m + 1)) | a < ‖x‖ ∧ ‖x‖ < b} :=
  have := TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have := simplyConnectedSpace_Ioo h
  (shellHomeomorph m ha).toHomotopyEquiv.simplyConnectedSpace

/-! ### The unit vectors outside the plumbing disks -/

namespace TangentDisk

/-- The bundle of the unit vectors. -/
abbrev UnitVectors (n : ℕ) : Type := {p : TangentDisk n // p.IsUnit}

/-- The bundle of the unit vectors of `E(τ_n)` is `V_{n+1,2}`. -/
def unitVectorsHomeomorph (n : ℕ) : UnitVectors n ≃ₜ UnitTangentSphere n where
  toFun p := ⟨p.1.val, p.1.val_mem.1, p.2, p.1.val_mem.2.2⟩
  invFun q := ⟨mk q.1 ⟨q.2.1, q.2.2.1.le, q.2.2.2⟩, q.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_mk continuous_subtype_val _).subtype_mk _

/-- **`V_{n+1,2}` is simply connected** for `n ≥ 3`. -/
theorem simplyConnectedSpace_unitVectors {n : ℕ} (hn : 3 ≤ n) :
    SimplyConnectedSpace (UnitVectors n) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace (n := n) (by omega)
  have := SigmaSpace.simplyConnectedSpace hn (2 : ℕ)
  exact ((unitVectorsHomeomorph n).trans e.toHomeomorph).toHomotopyEquiv.simplyConnectedSpace

/-- The unit vectors over the disk of radius `2` around the centres adjacent to `v`. -/
def nodeUnit (T : SimpleGraph (Fin k)) (v : Fin k)
    (t : ({w // T.Adj v w} × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ×
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2) : UnitVectors (m + 1) :=
  ⟨nodeChart k t.1.1.1 (t.2.1, ⟨t.1.2.1, sphere_subset_closedBall t.1.2.2⟩),
    (isUnit_nodeChart_iff _ _).2 (mem_sphere_zero_iff_norm.1 t.1.2.2)⟩

theorem mem_range_nodeUnit_iff {v : Fin k} {p : UnitVectors (m + 1)} : p ∈ range (nodeUnit T v) ↔
    ∃ w, T.Adj v w ∧ p.1 ∈ nodeChart k w '' {q | ‖q.1‖ < 2} := by
  constructor
  · rintro ⟨⟨⟨w, y⟩, x⟩, rfl⟩
    exact ⟨w.1, w.2, (x.1, ⟨y.1, sphere_subset_closedBall y.2⟩), mem_ball_zero_iff.1 x.2, rfl⟩
  · rintro ⟨w, hw, ⟨x, y⟩, hx, h⟩
    have hy : ‖y.1‖ = 1 := (isUnit_nodeChart_iff w (x, y)).1 (h ▸ p.2)
    exact ⟨((⟨w, hw⟩, ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩), ⟨x, mem_ball_zero_iff.2 hx⟩),
      Subtype.ext h⟩



theorem isOpenEmbedding_nodeUnit (v : Fin k) : IsOpenEmbedding (nodeUnit (m := m) T v) := by
  let g : ({w // T.Adj v w} × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ×
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 2 → TangentDisk (m + 1) :=
    fun t => nodeChart k t.1.1.1 (t.2.1, ⟨t.1.2.1, sphere_subset_closedBall t.1.2.2⟩)
  have hg : Continuous g := by
    have h : Continuous (g ∘ (Homeomorph.prodAssoc _ _ _).symm) := by
      refine continuous_prod_of_discrete_left.2 fun w => ?_
      exact (continuous_nodeChart w.1).comp ((continuous_subtype_val.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
    exact ((Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff').1 h
  have hg' : Function.Injective g := by
    rintro ⟨⟨⟨w, hw⟩, y⟩, x⟩ ⟨⟨⟨w', hw'⟩, y'⟩, x'⟩ h
    change nodeChart k w (x.1, _) = nodeChart k w' (x'.1, _) at h
    obtain rfl := nodeChart_disjoint (mem_closedBall_zero_iff.1 x.2)
      (mem_closedBall_zero_iff.1 x'.2) h
    obtain ⟨h₂, h₃⟩ := Prod.mk.inj (nodeChart_injective w h)
    have h₄ := congrArg Subtype.val h₃
    obtain rfl : y = y' := Subtype.ext h₄
    obtain rfl : x = x' := Subtype.ext h₂
    rfl
  have h₁ : IsEmbedding (Subtype.val ∘ nodeUnit (m := m) T v) := by
    have h := (hg.isClosedEmbedding hg').isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion ball_subset_closedBall))
    exact h
  have h₂ : range (nodeUnit (m := m) T v) = ⋃ w ∈ {w | T.Adj v w},
      Subtype.val ⁻¹' (nodeChart k w '' {q | ‖q.1‖ < 2}) := by
    ext p
    simp only [mem_range_nodeUnit_iff, mem_iUnion, mem_ofPred_eq, mem_preimage, exists_prop]
  refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val h₁, ?_⟩
  · refine (h₁.continuous).subtype_mk _
  · rw [h₂]
    exact isOpen_biUnion fun w _ => ((isOpenEmbedding_nodeChart w).isOpenMap _
      (isOpen_lt continuous_fst.norm continuous_const)).preimage continuous_subtype_val

/-- **The unit vectors outside the plumbing disks** of the copy `v`. -/
def freeUnit (T : SimpleGraph (Fin k)) (v : Fin k) : Set (UnitVectors (m + 1)) :=
  {p | p.1 ∈ GraphPlumbing.freePart T v}

theorem isOpen_freeUnit (v : Fin k) : IsOpen (freeUnit (m := m) T v) :=
  (GraphPlumbing.isOpen_freePart v).preimage continuous_subtype_val

theorem nodeUnit_mem_freeUnit_iff {v : Fin k}
    (t : ({w // T.Adj v w} × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ×
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2) :
    nodeUnit T v t ∈ freeUnit T v ↔ 1 < ‖t.2.1‖ := by
  obtain ⟨⟨⟨w, hw⟩, y⟩, x⟩ := t
  constructor
  · intro h
    by_contra! h'
    exact h w hw ⟨(⟨x.1, mem_closedBall_zero_iff.2 h'⟩, _), rfl⟩
  · rintro h w' hw' ⟨⟨x', y'⟩, h'⟩
    change nodeChart k w' (x'.1, y') = nodeChart k w (x.1, _) at h'
    have h₀ := PlumbingDisk.norm_le x'
    obtain rfl := nodeChart_disjoint (h₀.trans one_le_two) (mem_ball_zero_iff.1 x.2).le h'
    have h₁ : x'.1 = x.1 := congrArg Prod.fst (nodeChart_injective w' h')
    exact absurd h (not_lt.2 (h₁ ▸ h₀))

/-- **The unit vectors outside the plumbing disks form a simply connected set**, `n ≥ 3`. -/
theorem simplyConnectedSpace_freeUnit (hm : 2 ≤ m) (v : Fin k) :
    SimplyConnectedSpace (freeUnit (m := m) T v) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := {w // T.Adj v w} × sphere (0 : E) 1
  let Q := ball (0 : E) 2
  let P := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}
  let B : Set (UnitVectors (m + 1)) := range (nodeUnit T v)
  have hE := isOpenEmbedding_nodeUnit (m := m) (T := T) v
  have hB : IsOpen B := hE.isOpen_range
  let e : B ≃ₜ S × Q := hE.isEmbedding.toHomeomorph.symm
  let f : S × P → S × Q := fun t => (t.1, ⟨t.2.1, mem_ball_zero_iff.2 t.2.2.2⟩)
  have hf : IsEmbedding f :=
    IsEmbedding.id.prodMap (IsEmbedding.inclusion fun x (hx : x ∈ P) => mem_ball_zero_iff.2 hx.2)
  have hr : range (nodeUnit T v ∘ f) = freeUnit T v ∩ B := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(nodeUnit_mem_freeUnit_iff _).2 t.2.2.1, mem_range_self _⟩
    · rintro ⟨hp, t, rfl⟩
      exact ⟨(t.1, ⟨t.2.1, (nodeUnit_mem_freeUnit_iff t).1 hp, mem_ball_zero_iff.1 t.2.2⟩), rfl⟩
  let e' : ↥(freeUnit T v ∩ B) ≃ₜ S × P :=
    ((hE.isEmbedding.comp hf).toHomeomorph.trans (Homeomorph.setCongr hr)).symm
  have : SimplyConnectedSpace P := simplyConnectedSpace_shell hm zero_le_one one_lt_two
  have : SimplyConnectedSpace Q :=
    have := (convex_ball (0 : E) 2).contractibleSpace ⟨0, mem_ball_self two_pos⟩
    inferInstance
  have he (t : S × P) : nodeUnit T v (f t) = (e'.symm t).1 := rfl
  obtain ⟨h₁, h₂⟩ := fullyFaithful_of_fst (A := freeUnit T v) (B := B) e e' (fun x => by
    obtain ⟨t, rfl⟩ := e'.symm.surjective x
    have h : (⟨(e'.symm t).1, (e'.symm t).2.2⟩ : B) = e.symm (f t) := Subtype.ext rfl
    rw [h, e.apply_symm_apply, e'.apply_symm_apply])
  have := simplyConnectedSpace_unitVectors (n := m + 1) (by omega)
  have hcov (p : UnitVectors (m + 1)) (hp : p ∉ freeUnit T v) : p ∈ B := by
    change ¬ ∀ w, T.Adj v w → p.1 ∉ _ at hp
    push Not at hp
    obtain ⟨w, hw, ⟨x, y⟩, h⟩ := hp
    exact mem_range_nodeUnit_iff.2
      ⟨w, hw, (x.1, y), (PlumbingDisk.norm_le x).trans_lt one_lt_two, h⟩
  obtain ⟨p₀⟩ : Nonempty P := inferInstance
  refine simplyConnectedSpace_of_interior_cover (B := B) ?_ ?_ fun x => ?_
  · rw [(isOpen_freeUnit v).interior_eq, hB.interior_eq]
    exact eq_univ_of_forall fun p => or_iff_not_imp_left.2 (hcov p)
  · obtain ⟨p⟩ : Nonempty (UnitVectors (m + 1)) := inferInstance
    by_cases hp : p ∈ freeUnit T v
    · exact ⟨p, hp⟩
    · obtain ⟨t, -⟩ := hcov p hp
      exact ⟨_, (e'.symm (t.1, p₀)).2.1⟩
  · obtain ⟨t, rfl⟩ := e.symm.surjective x
    refine ⟨e'.symm (t.1, p₀), ?_⟩
    have h : (⟨(e'.symm (t.1, p₀)).1, (e'.symm (t.1, p₀)).2.2⟩ : B) = e.symm (f (t.1, p₀)) :=
      Subtype.ext rfl
    rw [h]
    exact ((Joined.refl _).prod (PathConnectedSpace.joined _ _)).map e.symm.continuous

end TangentDisk

/-! ### The parts of the boundary -/

/-- **Van Kampen's theorem for the trace of open sets** on a subset `B`. -/
theorem simplyConnectedSpace_inter_union {Z : Type*} [TopologicalSpace Z] {B O₁ O₂ : Set Z}
    (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (s₁ : SimplyConnectedSpace ↥(B ∩ O₁))
    (s₂ : SimplyConnectedSpace ↥(B ∩ O₂)) (h : IsPathConnected (B ∩ (O₁ ∩ O₂))) :
    SimplyConnectedSpace ↥(B ∩ (O₁ ∪ O₂)) := by
  let X := ↥(B ∩ (O₁ ∪ O₂))
  have hO {O : Set Z} (hO : O ⊆ O₁ ∪ O₂) :
      Nonempty (↥(Subtype.val ⁻¹' O : Set X) ≃ₜ ↥(B ∩ O)) :=
    ⟨{ toFun := fun x => ⟨x.1.1, x.1.2.1, x.2⟩
       invFun := fun x => ⟨(⟨x.1, x.2.1, hO x.2.2⟩ : X), x.2.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
       continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }⟩
  obtain ⟨e₁⟩ := hO (subset_union_left (s := O₁) (t := O₂))
  obtain ⟨e₂⟩ := hO (subset_union_right (s := O₁) (t := O₂))
  have : SimplyConnectedSpace ↥(Subtype.val ⁻¹' O₁ : Set X) :=
    e₁.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace ↥(Subtype.val ⁻¹' O₂ : Set X) :=
    e₂.toHomotopyEquiv.simplyConnectedSpace
  refine TauCeti.simplyConnectedSpace_of_interior_union
    (A := (Subtype.val ⁻¹' O₁ : Set X)) (B := Subtype.val ⁻¹' O₂) ?_ ?_
  · rw [(h₁.preimage continuous_subtype_val).interior_eq,
      (h₂.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun x => x.2.2
  · obtain ⟨e⟩ := hO (inter_subset_left.trans subset_union_left : O₁ ∩ O₂ ⊆ O₁ ∪ O₂)
    have := isPathConnected_iff_pathConnectedSpace.1 h
    exact isPathConnected_iff_pathConnectedSpace.2
      (e.symm.surjective.pathConnectedSpace e.symm.continuous)

namespace GraphPlumbing

variable {v w u : Fin k}

variable (m T) in
/-- The points of the copy `v` outside the plumbing disks. -/
def freeRegion (v : Fin k) : Set (GraphPlumbing m T) := piece v '' freePart T v

variable (m T) in
/-- The neighbourhood of the corner of an edge `(v, w)`. -/
def edgeRegion (v w : Fin k) : Set (GraphPlumbing m T) := edgeMap T v w '' cornerBall m

theorem isOpen_freeRegion (v : Fin k) : IsOpen (freeRegion m T v) := by
  rw [freeRegion, image_eq_range]
  exact (isOpenEmbedding_freePart v).isOpen_range

theorem piece_mem_freeRegion_iff {a : TangentDisk (m + 1)} :
    piece u a ∈ freeRegion m T v ↔ u = v ∧ a ∈ freePart T v := by
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hu : u = v
    · subst hu
      exact ⟨rfl, piece_injective u h ▸ hp⟩
    · obtain ⟨ha, x, y, rfl, -⟩ := (piece_eq_piece_iff (Ne.symm hu)).1 h
      exact absurd ⟨(x, y), rfl⟩ (hp u ha)
  · rintro ⟨rfl, ha⟩
    exact ⟨a, ha, rfl⟩

/-- **The unit vectors outside the plumbing disks in the boundary.** -/
theorem simplyConnectedSpace_freeRegion (hm : 2 ≤ m) (v : Fin k) :
    SimplyConnectedSpace ↥(graphPlumbingBoundary m T ∩ freeRegion m T v) := by
  have h := TangentDisk.simplyConnectedSpace_freeUnit (T := T) hm v
  let g : TangentDisk.freeUnit (m := m) T v → GraphPlumbing m T := fun p => piece v p.1.1
  have hg : IsEmbedding g :=
    (isClosedEmbedding_piece v).isEmbedding.comp (IsEmbedding.subtypeVal.comp .subtypeVal)
  have hr : range g = graphPlumbingBoundary m T ∩ freeRegion m T v := by
    have key {p : TangentDisk (m + 1)} (hp : p ∈ freePart T v) :
        piece v p ∈ graphPlumbingBoundary m T ↔ p.IsUnit := by
      rw [piece_mem_boundary_iff]
      refine and_iff_left fun w hw => ?_
      rintro ⟨⟨x, y⟩, hx : ‖x‖ < 1, rfl⟩
      exact hp w hw ⟨(⟨x, mem_closedBall_zero_iff.2 hx.le⟩, y), rfl⟩
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(key p.2).2 p.1.2, _, p.2, rfl⟩
    · rintro ⟨hz, p, hp, rfl⟩
      exact ⟨⟨⟨p, (key hp).1 hz⟩, hp⟩, rfl⟩
  exact ((Homeomorph.setCongr hr).symm.trans
    hg.toHomeomorph.symm).toHomotopyEquiv.simplyConnectedSpace

/-- The part `min(|x|, |y|) = 1`, `|x|, |y| < 2`, of the corner. -/
def cornerCollar (m : ℕ) : Set (cornerSet m) := {p | p ∈ cornerBall m ∧ 1 ≤ ‖p.1.1‖ ∧ 1 ≤ ‖p.1.2‖}

/-- **The neighbourhood of the corner in the boundary** is `S^{n-1} × S^{n-1} × (-1, 1)`. -/
def collarHomeomorph (m : ℕ) : cornerCollar m ≃ₜ
    (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × Ioo (-1 : ℝ) 1 where
  toFun p := ((⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (one_pos.trans_le p.2.2.1).ne']⟩, ⟨‖p.1.1.2‖⁻¹ • p.1.1.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (one_pos.trans_le p.2.2.2).ne']⟩),
    ⟨‖p.1.1.1‖ - ‖p.1.1.2‖, by
      have h₁ : ‖p.1.1.1‖ < 2 := p.2.1.1
      have h₂ : ‖p.1.1.2‖ < 2 := p.2.1.2
      have h₃ := p.2.2
      constructor <;> linarith⟩)
  invFun q := ⟨⟨((1 + max q.2.1 0) • q.1.1.1, (1 + max (-q.2.1) 0) • q.1.2.1), by
      change ‖_‖ ≤ 1 ∨ ‖_‖ ≤ 1
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 q.1.1.2,
        mem_sphere_zero_iff_norm.1 q.1.2.2, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), mul_one, mul_one]
      rcases le_total q.2.1 0 with h | h
      · exact .inl (by rw [max_eq_right h, add_zero])
      · exact .inr (by rw [max_eq_right (neg_nonpos.2 h), add_zero])⟩, by
      change (‖_‖ < 2 ∧ ‖_‖ < 2) ∧ 1 ≤ ‖_‖ ∧ 1 ≤ ‖_‖
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 q.1.1.2,
        mem_sphere_zero_iff_norm.1 q.1.2.2, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), mul_one, mul_one]
      have h₁ : max q.2.1 0 < 1 := max_lt q.2.2.2 one_pos
      have h₂ : max (-q.2.1) 0 < 1 := max_lt (by linarith [q.2.2.1]) one_pos
      have h₃ := le_max_right q.2.1 0
      have h₄ := le_max_right (-q.2.1) 0
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith⟩
  left_inv p := by
    obtain ⟨⟨⟨x, y⟩, hp⟩, ⟨-, -⟩, hx, hy⟩ := p
    change 1 ≤ ‖x‖ at hx
    change 1 ≤ ‖y‖ at hy
    have hx₀ := (one_pos.trans_le hx).ne'
    have hy₀ := (one_pos.trans_le hy).ne'
    have hs : ‖x‖ = 1 ∨ ‖y‖ = 1 := hp.imp (fun h => le_antisymm h hx) fun h => le_antisymm h hy
    have h₁ : 1 + max (‖x‖ - ‖y‖) 0 = ‖x‖ := by
      rcases hs with h | h
      · rw [h, max_eq_right (by linarith), add_zero]
      · rw [h, max_eq_left (by linarith), add_sub_cancel]
    have h₂ : 1 + max (-(‖x‖ - ‖y‖)) 0 = ‖y‖ := by
      rcases hs with h | h
      · rw [h, max_eq_left (by linarith)]; ring
      · rw [h, max_eq_right (by linarith), add_zero]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (1 + max (‖x‖ - ‖y‖) 0) • ‖x‖⁻¹ • x = x
      rw [h₁, smul_smul, mul_inv_cancel₀ hx₀, one_smul]
    · change (1 + max (-(‖x‖ - ‖y‖)) 0) • ‖y‖⁻¹ • y = y
      rw [h₂, smul_smul, mul_inv_cancel₀ hy₀, one_smul]
  right_inv q := by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨t, ht⟩⟩ := q
    rw [mem_sphere_zero_iff_norm] at ha hb
    have h₁ : 0 < 1 + max t 0 := by positivity
    have h₂ : 0 < 1 + max (-t) 0 := by positivity
    have h₃ : ‖(1 + max t 0) • a‖ = 1 + max t 0 := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg h₁.le]
    have h₄ : ‖(1 + max (-t) 0) • b‖ = 1 + max (-t) 0 := by
      rw [norm_smul, hb, mul_one, Real.norm_of_nonneg h₂.le]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
    · change ‖(1 + max t 0) • a‖⁻¹ • (1 + max t 0) • a = a
      rw [h₃, smul_smul, inv_mul_cancel₀ h₁.ne', one_smul]
    · change ‖(1 + max (-t) 0) • b‖⁻¹ • (1 + max (-t) 0) • b = b
      rw [h₄, smul_smul, inv_mul_cancel₀ h₂.ne', one_smul]
    · change ‖(1 + max t 0) • a‖ - ‖(1 + max (-t) 0) • b‖ = t
      rw [h₃, h₄]
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  continuous_toFun := by
    have h₀ : Continuous fun p : cornerCollar m => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((h₀.fst.norm.inv₀ fun p => (one_pos.trans_le p.2.2.1).ne').smul h₀.fst).subtype_mk
      _).prodMk (((h₀.snd.norm.inv₀ fun p => (one_pos.trans_le p.2.2.2).ne').smul
        h₀.snd).subtype_mk _)).prodMk ((h₀.fst.norm.sub h₀.snd.norm).subtype_mk _)
  continuous_invFun := by
    have h₀ : Continuous fun q : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) × Ioo (-1 : ℝ) 1 => q.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((((continuous_const.add (h₀.max continuous_const)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_const.add (h₀.neg.max continuous_const)).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).subtype_mk
            _).subtype_mk _

/-- **The neighbourhood of a corner in the boundary is simply connected**, `n ≥ 3`. -/
theorem simplyConnectedSpace_edgeRegion (hm : 2 ≤ m) (ha : T.Adj v w) :
    SimplyConnectedSpace ↥(graphPlumbingBoundary m T ∩ edgeRegion m T v w) := by
  have := TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have := simplyConnectedSpace_Ioo (a := -1) (b := 1) (by norm_num)
  have : SimplyConnectedSpace (cornerCollar m) :=
    (collarHomeomorph m).toHomotopyEquiv.simplyConnectedSpace
  let g : cornerCollar m → GraphPlumbing m T := fun p => edgeMap T v w p.1
  have hg : IsEmbedding g := by
    have h := (isEmbedding_edgeMap_cornerBall (m := m) ha).comp
      (IsEmbedding.inclusion fun p (hp : p ∈ cornerCollar m) => hp.1)
    exact h
  have hr : range g = graphPlumbingBoundary m T ∩ edgeRegion m T v w := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(edgeMap_mem_boundary_iff ha p.2.1).2 p.2.2, _, p.2.1, rfl⟩
    · rintro ⟨hz, p, hp, rfl⟩
      exact ⟨⟨p, hp, (edgeMap_mem_boundary_iff ha hp).1 hz⟩, rfl⟩
  exact ((Homeomorph.setCongr hr).symm.trans
    hg.toHomeomorph.symm).toHomotopyEquiv.simplyConnectedSpace

/-- **The two parts meet in a connected set**, `S^{n-1} × (1, 2) × S^{n-1}`. -/
theorem isPathConnected_edgeRegion_inter (hm : 2 ≤ m) (ha : T.Adj v w) : IsPathConnected
    (graphPlumbingBoundary m T ∩ (edgeRegion m T v w ∩ freeRegion m T v)) := by
  have := TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have := simplyConnectedSpace_shell hm zero_le_one one_lt_two
  let g : {x : EuclideanSpace ℝ (Fin (m + 1)) | 1 < ‖x‖ ∧ ‖x‖ < 2} ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → GraphPlumbing m T :=
    fun t => piece v (nodeChart k w (t.1.1, ⟨t.2.1, sphere_subset_closedBall t.2.2⟩))
  have hg : Continuous g := (continuous_piece v).comp ((TangentDisk.continuous_nodeChart w).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have hfree {x : EuclideanSpace ℝ (Fin (m + 1))} {y : PlumbingDisk m} (hx : ‖x‖ < 2)
      (h : 1 < ‖x‖) : nodeChart k w (x, y) ∈ freePart T v := by
    rintro w' - ⟨⟨x', y'⟩, h'⟩
    change nodeChart k w' (x'.1, y') = _ at h'
    obtain rfl := TangentDisk.nodeChart_disjoint (PlumbingDisk.norm_le_two x') hx.le h'
    have h₁ : x'.1 = x := congrArg Prod.fst (TangentDisk.nodeChart_injective w' h')
    exact absurd h (not_lt.2 (h₁ ▸ PlumbingDisk.norm_le x'))
  have hr : range g = graphPlumbingBoundary m T ∩ (edgeRegion m T v w ∩ freeRegion m T v) := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      have h₁ : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      have h₂ := hfree (y := ⟨y.1, sphere_subset_closedBall y.2⟩) x.2.2 x.2.1
      refine ⟨piece_mem_boundary_iff.2 ⟨(TangentDisk.isUnit_nodeChart_iff _ _).2 h₁, ?_⟩,
        (piece_mem_image_edgeMap_iff ha).2
          (.inl ⟨rfl, (x.1, ⟨y.1, sphere_subset_closedBall y.2⟩), x.2.2, rfl⟩), _, h₂, rfl⟩
      rintro w' hw' ⟨⟨x', y'⟩, hx', h'⟩
      exact h₂ w' hw' ⟨(⟨x', mem_closedBall_zero_iff.2 (le_of_lt hx')⟩, y'), h'⟩
    · rintro ⟨hz, hz', a, hfa, rfl⟩
      obtain ⟨-, ⟨x, y⟩, hx, rfl⟩ | ⟨h, -⟩ := (piece_mem_image_edgeMap_iff ha).1 hz'
      · have h₁ : ‖y.1‖ = 1 :=
          (TangentDisk.isUnit_nodeChart_iff w (x, y)).1 (piece_mem_boundary_iff.1 hz).1
        have h₂ : 1 < ‖x‖ := by
          by_contra! h
          exact hfa w ha ⟨(⟨x, mem_closedBall_zero_iff.2 h⟩, y), rfl⟩
        exact ⟨(⟨x, h₂, hx⟩, ⟨y.1, mem_sphere_zero_iff_norm.2 h₁⟩), rfl⟩
      · exact absurd h ha.ne
  rw [← hr]
  exact isPathConnected_range hg

theorem edgeRegion_comm (ha : T.Adj v w) : edgeRegion m T v w = edgeRegion m T w v := by
  ext z
  obtain ⟨u, a, rfl⟩ := exists_piece z
  exact (piece_mem_image_edgeMap_iff ha).trans
    (or_comm.trans (piece_mem_image_edgeMap_iff ha.symm).symm)

/-! ### Van Kampen's theorem along the tree -/

variable (m T) in
/-- The part of the plumbing over a set `W` of vertices: the free parts of the copies and the
neighbourhoods of the corners of the edges in `W`. -/
def treeRegion (W : Set (Fin k)) : Set (GraphPlumbing m T) :=
  {z | (∃ v ∈ W, z ∈ freeRegion m T v) ∨
    ∃ v ∈ W, ∃ w ∈ W, T.Adj v w ∧ z ∈ edgeRegion m T v w}

theorem isOpen_treeRegion (W : Set (Fin k)) : IsOpen (treeRegion m T W) := by
  have h : treeRegion m T W = (⋃ v ∈ W, freeRegion m T v) ∪
      ⋃ v ∈ W, ⋃ w ∈ W, ⋃ _ : T.Adj v w, edgeRegion m T v w := by
    ext z
    simp only [treeRegion, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  rw [h]
  exact (isOpen_biUnion fun v _ => isOpen_freeRegion v).union (isOpen_biUnion fun v _ =>
    isOpen_biUnion fun w _ => isOpen_iUnion fun ha => isOpen_image_edgeMap ha)

theorem treeRegion_univ : treeRegion m T univ = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨v, p, rfl⟩ := exists_piece z
  by_cases hp : p ∈ freePart T v
  · exact .inl ⟨v, mem_univ _, p, hp, rfl⟩
  · simp only [freePart, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨w, ha, ⟨x, y⟩, rfl⟩ := hp
    exact .inr ⟨v, mem_univ _, w, mem_univ _, ha, (piece_mem_image_edgeMap_iff ha).2
      (.inl ⟨rfl, (x.1, y), (PlumbingDisk.norm_le x).trans_lt one_lt_two, rfl⟩)⟩

theorem treeRegion_singleton (v : Fin k) : treeRegion m T {v} = freeRegion m T v := by
  ext z
  constructor
  · rintro (⟨w, rfl, h⟩ | ⟨w, rfl, w', rfl, ha, -⟩)
    · exact h
    · exact absurd rfl ha.ne
  · exact fun h => .inl ⟨v, rfl, h⟩

variable {W : Set (Fin k)} {p : Fin k}

theorem treeRegion_insert (hv : v ∉ W) (hp : p ∈ W) (ha : T.Adj p v)
    (h : ∀ w ∈ W, T.Adj w v → w = p) :
    treeRegion m T (insert v W) = (treeRegion m T W ∪ edgeRegion m T p v) ∪ freeRegion m T v := by
  ext z
  constructor
  · rintro (⟨w, rfl | hw, hz⟩ | ⟨w, rfl | hw, w', rfl | hw', hww, hz⟩)
    · exact .inr hz
    · exact .inl (.inl (.inl ⟨w, hw, hz⟩))
    · exact absurd rfl hww.ne
    · obtain rfl := h w' hw' hww.symm
      exact .inl (.inr (edgeRegion_comm ha ▸ hz))
    · obtain rfl := h w hw hww
      exact .inl (.inr hz)
    · exact .inl (.inl (.inr ⟨w, hw, w', hw', hww, hz⟩))
  · rintro (((⟨w, hw, hz⟩ | ⟨w, hw, w', hw', hww, hz⟩) | hz) | hz)
    · exact .inl ⟨w, .inr hw, hz⟩
    · exact .inr ⟨w, .inr hw, w', .inr hw', hww, hz⟩
    · exact .inr ⟨p, .inr hp, v, .inl rfl, ha, hz⟩
    · exact .inl ⟨v, .inl rfl, hz⟩

/-- The neighbourhood of the corner at the additional edge meets the earlier part in the free part
of the copy `p`. -/
theorem treeRegion_inter_edgeRegion (hv : v ∉ W) (hp : p ∈ W) (ha : T.Adj p v) :
    treeRegion m T W ∩ edgeRegion m T p v = edgeRegion m T p v ∩ freeRegion m T p := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, a, hfa, rfl⟩ | ⟨w, hw, w', hw', hww, hz⟩, hz'⟩
    · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (piece_mem_image_edgeMap_iff ha).1 hz'
      · exact ⟨hz', a, hfa, rfl⟩
      · exact absurd hw hv
    · exfalso
      have key {u u' : Fin k} {a : TangentDisk (m + 1)} (hu : u ∈ W) (hu' : u' ∈ W)
          (h₁ : a ∈ nodeChart k u' '' {q | ‖q.1‖ < 2})
          (h₂ : piece u a ∈ edgeRegion m T p v) : False := by
        obtain ⟨⟨x, y⟩, hx, rfl⟩ := h₁
        obtain ⟨rfl, ⟨x', y'⟩, hx', h'⟩ | ⟨rfl, -⟩ := (piece_mem_image_edgeMap_iff ha).1 h₂
        · obtain rfl := TangentDisk.nodeChart_disjoint (le_of_lt hx') (le_of_lt hx) h'
          exact hv hu'
        · exact hv hu
      obtain ⟨u, a, rfl⟩ := exists_piece z
      obtain ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ := (piece_mem_image_edgeMap_iff hww).1 hz
      · exact key hw hw' h₁ hz'
      · exact key hw' hw h₁ hz'
  · exact fun h => ⟨.inl ⟨p, hp, h.2⟩, h.1⟩

/-- The free part of the additional copy meets the earlier part in the neighbourhood of the corner
at the additional edge. -/
theorem treeRegion_union_inter_freeRegion (hv : v ∉ W) (ha : T.Adj p v) :
    (treeRegion m T W ∪ edgeRegion m T p v) ∩ freeRegion m T v =
      edgeRegion m T v p ∩ freeRegion m T v := by
  rw [← edgeRegion_comm ha]
  ext z
  constructor
  · rintro ⟨(⟨w, hw, hz⟩ | ⟨w, hw, w', hw', hww, hz⟩) | hz, hz'⟩
    · obtain ⟨a, hfa, rfl⟩ := hz'
      obtain ⟨rfl, -⟩ := piece_mem_freeRegion_iff.1 hz
      exact absurd hw hv
    · obtain ⟨a, hfa, rfl⟩ := hz'
      obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (piece_mem_image_edgeMap_iff hww).1 hz
      · exact absurd hw hv
      · exact absurd hw' hv
    · exact ⟨hz, hz'⟩
  · exact fun h => ⟨.inr h.1, h.2⟩

end GraphPlumbing

open GraphPlumbing in
/-- **The boundary of a plumbing along a tree is simply connected** for `n = m + 1 ≥ 3` (Bredon,
*Introduction to Compact Transformation Groups*, p. 272, on `P^{4m}(E₈)`). -/
theorem GraphPlumbingBoundary.simplyConnectedSpace (hm : 2 ≤ m) (hT : T.IsTree) :
    SimplyConnectedSpace (GraphPlumbingBoundary m T) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have key := isTree_induction hT r
    (P := fun W => SimplyConnectedSpace ↥(graphPlumbingBoundary m T ∩ treeRegion m T W))
    (by rw [treeRegion_singleton]; exact simplyConnectedSpace_freeRegion hm r)
    fun W v p hv hp ha h hW => by
      rw [treeRegion_insert hv hp ha h]
      refine simplyConnectedSpace_inter_union
        ((isOpen_treeRegion W).union (isOpen_image_edgeMap ha)) (isOpen_freeRegion v)
        (simplyConnectedSpace_inter_union (isOpen_treeRegion W) (isOpen_image_edgeMap ha) hW
          (simplyConnectedSpace_edgeRegion hm ha) ?_) (simplyConnectedSpace_freeRegion hm v) ?_
      · rw [treeRegion_inter_edgeRegion hv hp ha]
        exact isPathConnected_edgeRegion_inter hm ha
      · rw [treeRegion_union_inter_freeRegion hv ha]
        exact isPathConnected_edgeRegion_inter hm ha.symm
  rw [treeRegion_univ, inter_univ] at key
  exact key

end TopComb
