module

public import TopComb.EquivariantDiagonal.ManifoldDiagonal
public import TopComb.Manifold.WithBoundary

/-!
# An open collar on a manifold with boundary, and the class of the diagonal

Let `M` be a topological manifold with boundary of dimension `k + 1`. Gluing `∂M × [0, 1)` to `M`
along `∂M` gives a space `M⁺`, here the subspace
`TopComb.EquivariantDiagonal.WithCollar M k` of `M × ℝ` of the pairs `(x, t)` with `0 ≤ t < 1` such
that `t = 0` or `x ∈ ∂M`.

* `TopComb.EquivariantDiagonal.nonempty_chartedSpace_withCollar`: `M⁺` is a manifold of dimension
  `k + 1` without boundary.
* `TopComb.EquivariantDiagonal.isClosedEmbedding_collarIncl` and
  `TopComb.EquivariantDiagonal.collarEquiv`: the inclusion of `M` into `M⁺` is a closed embedding
  and a homotopy equivalence. The isomorphism of homology groups modulo two is
  `TopComb.EquivariantDiagonal.collarHomology`.
* `TopComb.EquivariantDiagonal.exists_isEquivCocycle_of_boundary`: for a Hausdorff manifold `M` with
  boundary, there is an equivariant cocycle `f₀, …, f_{k+1}` modulo two of the pair
  `(M × M, (M × M) ∖ Δ)` for the exchange of the factors, with `f₀ (x, x) = 1` for all points `x` of
  `M`, such that the restriction of `f_{k+1}` to `(M, M ∖ x)` has a nonzero class for every
  point `x` that is not in the boundary.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree Module Topology TopologicalSpace

namespace TopComb.EquivariantDiagonal

variable {M : Type} [TopologicalSpace M] {k : ℕ}

section HalfSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin (k + 1))
local notation "ℍ" => EuclideanHalfSpace (k + 1)

/-- The point with first coordinate `v₀ + s` and the other coordinates of `v`. -/
def shift (v : 𝔼) (s : ℝ) : 𝔼 := v + s • EuclideanSpace.single 0 1

theorem shift_apply_zero (v : 𝔼) (s : ℝ) : shift v s 0 = v 0 + s := by
  simp [shift]

theorem shift_shift (v : 𝔼) (s t : ℝ) : shift (shift v s) t = shift v (s + t) := by
  rw [shift, shift, shift, add_smul, add_assoc]

theorem shift_zero (v : 𝔼) : shift v 0 = v := by
  rw [shift, zero_smul, add_zero]

theorem continuous_shift : Continuous fun p : 𝔼 × ℝ => shift p.1 p.2 := by
  unfold shift
  fun_prop

/-- The distance of a point from the half-space. -/
def height (v : 𝔼) : ℝ := max (-v 0) 0

theorem continuous_height : Continuous (height (k := k)) := by
  unfold height
  fun_prop

/-- The nearest point of the half-space. -/
def fold (v : 𝔼) : ℍ := ⟨shift v (height v), by
  rw [shift_apply_zero]
  have h : -v 0 ≤ height v := le_max_left _ _
  exact neg_le_iff_add_nonneg'.1 h⟩

theorem continuous_fold : Continuous (fold (k := k)) :=
  (continuous_shift.comp (continuous_id.prodMk continuous_height)).subtype_mk _

theorem height_shift {w : 𝔼} (hw : 0 ≤ w 0) {t : ℝ} (ht : 0 ≤ t) (h : t = 0 ∨ w 0 = 0) :
    height (shift w (-t)) = t := by
  rw [height, shift_apply_zero]
  rcases h with rfl | h
  · exact max_eq_right (by linarith)
  · rw [h, zero_add, neg_neg, max_eq_left ht]

theorem fold_shift {w : ℍ} {t : ℝ} (ht : 0 ≤ t) (h : t = 0 ∨ w.1 0 = 0) :
    fold (shift w.1 (-t)) = w := by
  refine Subtype.ext ?_
  change shift (shift w.1 (-t)) (height (shift w.1 (-t))) = w.1
  rw [height_shift w.2 ht h, shift_shift, neg_add_cancel, shift_zero]

theorem shift_fold (v : 𝔼) : shift (fold v).1 (-height v) = v := by
  change shift (shift v (height v)) (-height v) = v
  rw [shift_shift, add_neg_cancel, shift_zero]

theorem height_eq_zero_or (v : 𝔼) : height v = 0 ∨ (fold v).1 0 = 0 := by
  change _ ∨ shift v (height v) 0 = 0
  rw [shift_apply_zero, height]
  rcases le_total (-v 0) 0 with h | h
  · exact Or.inl (max_eq_right h)
  · rw [max_eq_left h, add_neg_cancel]
    exact Or.inr rfl

end HalfSpace

variable (M k) in
/-- The union of `M` and `∂M × [0, 1)`, where the points `x` and `(x, 0)` of `∂M` agree. -/
def WithCollar : Set (M × ℝ) :=
  {p | (0 ≤ p.2 ∧ p.2 < 1) ∧ (p.2 = 0 ∨ p.1 ∈ manifoldBoundary M k)}

/-- The chart of `M⁺` that extends a chart of `M`. -/
def collarChart (h : IsManifoldWithBoundaryOfDim M k)
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))) (x₀ : M) :
    OpenPartialHomeomorph (WithCollar M k) (EuclideanSpace ℝ (Fin (k + 1))) := by
  classical
  let back (v : EuclideanSpace ℝ (Fin (k + 1))) : M × ℝ := (c.symm (fold v), height v)
  have hback : ∀ v, -1 < v 0 → fold v ∈ c.target → back v ∈ WithCollar M k := fun v h1 h2 =>
    ⟨⟨le_max_right _ _, max_lt (by linarith) one_pos⟩, (height_eq_zero_or v).imp_right fun h3 =>
      (mem_manifoldBoundary_iff_of_chart h c (c.map_target h2)).2 (by rwa [c.right_inv h2])⟩
  have hor : ∀ p : WithCollar M k, p.1.1 ∈ c.source → p.1.2 = 0 ∨ (c p.1.1).1 0 = 0 :=
    fun p hp => p.2.2.imp_right (mem_manifoldBoundary_iff_of_chart h c hp).1
  let p₀ : WithCollar M k := ⟨(x₀, 0), ⟨le_rfl, one_pos⟩, Or.inl rfl⟩
  exact
  { toFun := fun p => shift (c p.1.1).1 (-p.1.2)
    invFun := fun v => if hv : back v ∈ WithCollar M k then ⟨back v, hv⟩ else p₀
    source := {p | p.1.1 ∈ c.source}
    target := {v | -1 < v 0 ∧ fold v ∈ c.target}
    map_source' := fun p hp => by
      refine ⟨?_, ?_⟩
      · rw [shift_apply_zero]
        have h1 : 0 ≤ (c p.1.1).1 0 := (c p.1.1).2
        linarith [p.2.1.2]
      · rw [fold_shift p.2.1.1 (hor p hp)]
        exact c.map_source hp
    map_target' := fun v hv => by
      rw [dite_eq_left (hback v hv.1 hv.2)]
      exact c.map_target hv.2
    left_inv' := fun p hp => by
      have h1 : back (shift (c p.1.1).1 (-p.1.2)) = p.1 := by
        refine Prod.ext ?_ (height_shift (c p.1.1).2 p.2.1.1 (hor p hp))
        change c.symm (fold _) = _
        rw [fold_shift p.2.1.1 (hor p hp), c.left_inv hp]
      have h2 : back (shift (c p.1.1).1 (-p.1.2)) ∈ WithCollar M k := h1.symm ▸ p.2
      rw [dite_eq_left h2]
      exact Subtype.ext h1
    right_inv' := fun v hv => by
      rw [dite_eq_left (hback v hv.1 hv.2)]
      change shift (c (c.symm (fold v))).1 (-height v) = v
      rw [c.right_inv hv.2, shift_fold]
    open_source := c.open_source.preimage (continuous_fst.comp continuous_subtype_val)
    open_target := by
      have h1 : IsOpen {v : EuclideanSpace ℝ (Fin (k + 1)) | -1 < v 0} :=
        isOpen_lt continuous_const (by fun_prop)
      exact h1.inter (c.open_target.preimage continuous_fold)
    continuousOn_toFun := by
      refine continuous_shift.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
      exact continuous_subtype_val.comp_continuousOn (c.continuousOn.comp (by fun_prop)
        fun p hp => hp)
    continuousOn_invFun := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      have h1 : MapsTo fold {v : EuclideanSpace ℝ (Fin (k + 1)) | -1 < v 0 ∧ fold v ∈ c.target}
        c.target := fun v hv => hv.2
      refine ((c.continuousOn_symm.comp continuous_fold.continuousOn h1).prodMk
        continuous_height.continuousOn).congr fun v (hv : -1 < v 0 ∧ fold v ∈ c.target) => ?_
      change ((if hv : back v ∈ WithCollar M k then ⟨back v, hv⟩ else p₀ : WithCollar M k) :
        M × ℝ) = back v
      rw [dite_eq_left (hback v hv.1 hv.2)] }

/-- **The union of a manifold and an open collar is a manifold without boundary** of the same
dimension. -/
theorem nonempty_chartedSpace_withCollar (h : IsManifoldWithBoundaryOfDim M k) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (WithCollar M k)) := by
  choose c hc using isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h
  exact ⟨{
    atlas := range fun x => collarChart h (c x) x
    chartAt := fun p => collarChart h (c p.1.1) p.1.1
    mem_chart_source := fun p => hc p.1.1
    chart_mem_atlas := fun p => ⟨p.1.1, rfl⟩ }⟩

variable (M k) in
/-- The inclusion of `M` into the union with an open collar. -/
def collarIncl : C(M, WithCollar M k) :=
  ⟨fun x => ⟨(x, 0), ⟨le_rfl, one_pos⟩, Or.inl rfl⟩, by fun_prop⟩

variable (M k) in
/-- The retraction of the union with an open collar to `M`. -/
def collarRetr : C(WithCollar M k, M) := ⟨fun p => p.1.1, by fun_prop⟩

/-- The inclusion of `M` is a closed embedding. -/
theorem isClosedEmbedding_collarIncl : IsClosedEmbedding (collarIncl M k) := by
  refine ⟨.of_comp (collarIncl M k).continuous (collarRetr M k).continuous .id, ?_⟩
  have h1 : range (collarIncl M k) = {p | p.1.2 = 0} := by
    ext p
    exact ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun hp => ⟨p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩⟩
  rw [h1]
  exact isClosed_eq (by fun_prop) continuous_const

variable (M k) in
/-- **The inclusion of `M` into the union with an open collar is a homotopy equivalence.** -/
def collarEquiv : ContinuousMap.HomotopyEquiv M (WithCollar M k) where
  toFun := collarIncl M k
  invFun := collarRetr M k
  left_inv := .refl _
  right_inv := ⟨{
    toFun := fun p => ⟨(p.2.1.1, (p.1 : ℝ) * p.2.1.2),
      ⟨mul_nonneg p.1.2.1 p.2.2.1.1, (mul_le_of_le_one_left p.2.2.1.1 p.1.2.2).trans_lt
        p.2.2.1.2⟩, p.2.2.2.imp_left fun h => by rw [h, mul_zero]⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul _))
    map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul _)) }⟩

/-- The inclusion of `M` into the union with an open collar induces isomorphisms of homology groups
modulo two. -/
def collarHomology (n : ℕ) : H M n ≃ₗ[ZMod 2] H (WithCollar M k) n :=
  LinearEquiv.ofLinearMap (hmap (collarIncl M k) n) (hmap (collarRetr M k) n)
    (LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, hmap_hmap]
      exact (LinearMap.congr_fun (hmap_congr (collarEquiv M k).right_inv) a).trans (hmap_id a))
    (LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, hmap_hmap]
      exact hmap_id a)

/-- **The equivariant class of the diagonal of a manifold with boundary.** There is an equivariant
cocycle `f₀, …, f_{k+1}` modulo two of the pair `(M × M, (M × M) ∖ Δ)` for the exchange of the
factors, such that `f₀` is one at all points `(x, x)`, and the restrictions of `f_{k+1}` to the
pairs `(M, M ∖ x)` have nonzero classes for all points `x` that are not in the boundary. It is the
restriction of an equivariant cocycle on the union of `M` with an open collar. -/
theorem exists_isEquivCocycle_of_boundary [T2Space M] (h : IsManifoldWithBoundaryOfDim M k) :
    ∃ f : ∀ q, Cochain (M × M) q, IsEquivCocycle (swapMap M) (offDiag M) (k + 1) f ∧
      (∀ x : M, f 0 (pt (x, x)) = 1) ∧
      ∀ x : M, x ∉ manifoldBoundary M k → ¬ Cob {x}ᶜ (pull (slice x) (f (k + 1))) := by
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar h
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  obtain ⟨φ, hφ⟩ := exists_isDiagonalCocycle (M := WithCollar M k) hE k.succ_pos
  obtain ⟨g, hg, rfl, hg0⟩ := hφ.exists_isEquivCocycle hE k.succ_pos
  let i : C(M × M, WithCollar M k × WithCollar M k) := (collarIncl M k).prodMap (collarIncl M k)
  have hi : MapsTo i (offDiag M) (offDiag (WithCollar M k)) := fun z hz h1 =>
    hz (isClosedEmbedding_collarIncl.injective h1)
  refine ⟨fun q => pull i (g q), hg.pull hi fun _ => rfl, fun x => ?_, fun x hx h1 => ?_⟩
  · change g 0 (Simp.push i (pt (x, x))) = 1
    rw [push_pt]
    exact hg0 (collarIncl M k x)
  · let U : Opens (WithCollar M k) := ⟨{p | p.1.1 ∉ manifoldBoundary M k},
      (isClosed_manifoldBoundary h).isOpen_compl.preimage
        (continuous_fst.comp continuous_subtype_val)⟩
    let x' : U := ⟨collarIncl M k x, hx⟩
    have hU : ∀ p : U, collarIncl M k p.1.1.1 = p.1 := fun p =>
      Subtype.ext (Prod.ext rfl (p.1.2.2.resolve_right p.2).symm)
    refine not_cob_restrict hE U x' (pull_cocycle (mapsTo_slice _) ⟨hφ.van, hφ.cobd_eq⟩)
      (hφ.slice (collarIncl M k x)) ?_
    let r : C(U, M) := (collarRetr M k).comp (openIncl U)
    have h2 := Cob.pull (f := r) (A := {x'}ᶜ) (B := {x}ᶜ) (fun p hp h3 => hp (Subtype.ext
      ((hU p).symm.trans (congrArg (collarIncl M k) h3)))) h1
    rw [pull_pull, pull_pull] at h2
    rw [pull_pull]
    refine (congrArg (fun a => Cob _ (EquivariantDiagonal.pull a (g (k + 1)))) ?_).mp h2
    exact ContinuousMap.ext fun p => Prod.ext rfl (hU p)

end TopComb.EquivariantDiagonal
