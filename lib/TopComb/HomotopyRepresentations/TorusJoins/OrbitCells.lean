module

public import TopComb.GCW.CellAttachment
public import TopComb.LieGroups.Finiteness.QuotientLieGroup
public import TopComb.TransformationGroups.PathLifting
public import TopComb.TransformationGroups.StrataHomogeneous
public import TopComb.TransformationGroups.ToralFixedSets

/-!
# Cells of the homogeneous spaces of a torus

For a closed subgroup `N` of a torus `T` the quotient `T/N` is a torus. It has a finite cell
structure with the cells of a product of circles, and the characteristic maps `Dⁿ → T/N` lift to
maps `Dⁿ → T`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

/-- A finite system of cells of the coset space `T/N` with characteristic maps lifted to `T`. The
points `t` and `t'` of `T` represent the same point of `T/N` if `t⁻¹ t' ∈ N`. -/
structure LiftedOrbitCells {T : Type u} [Group T] [TopologicalSpace T] (N : Subgroup T) where
  /-- The cells. -/
  Cell : Type
  finite : Finite Cell
  /-- The dimension of a cell. -/
  dim : Cell → ℕ
  /-- The lifted characteristic map. -/
  chr (c : Cell) : C(CubeDisk (dim c), T)
  eq_of_mem {c d : Cell} {x : CubeDisk (dim c)} {y : CubeDisk (dim d)} :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → (chr c x)⁻¹ * chr d y ∈ N → c = d
  injective {c : Cell} {x y : CubeDisk (dim c)} :
    ‖x.1‖ < 1 → ‖y.1‖ < 1 → (chr c x)⁻¹ * chr c y ∈ N → x = y
  boundary (c : Cell) (x : CubeDisk (dim c)) : ‖x.1‖ = 1 →
    ∃ d y, dim d < dim c ∧ (chr d y)⁻¹ * chr c x ∈ N
  cover (t : T) : ∃ c x, (chr c x)⁻¹ * t ∈ N
  /-- The dimension of the orbit. -/
  rank : ℕ
  dim_le (c : Cell) : dim c ≤ rank
  /-- A cell of maximal dimension. -/
  top : Cell
  dim_top : dim top = rank

namespace TorusCells

variable {r : ℕ}

/-- The vector of the coordinates in a face of the cube, with the value `-1` outside. -/
def extend (s : Finset (Fin r)) (x : CubeDisk s.card) (i : Fin r) : ℝ :=
  if h : i ∈ s then x.1 (s.equivFin ⟨i, h⟩) else -1

theorem abs_extend_le (s : Finset (Fin r)) (x : CubeDisk s.card) (i : Fin r) :
    |extend s x i| ≤ 1 := by
  rw [extend]
  split_ifs with h
  · exact (norm_le_pi_norm x.1 _).trans x.norm_le_one
  · simp

theorem abs_extend_lt_iff {s : Finset (Fin r)} {x : CubeDisk s.card} (hx : ‖x.1‖ < 1)
    (i : Fin r) : |extend s x i| < 1 ↔ i ∈ s := by
  rw [extend]
  split_ifs with h
  · exact iff_of_true ((norm_le_pi_norm x.1 _).trans_lt hx) h
  · simp [h]

theorem extend_injective (s : Finset (Fin r)) {x y : CubeDisk s.card}
    (h : extend s x = extend s y) : x = y := by
  refine Subtype.ext (funext fun k => ?_)
  have h' := congrFun h (s.equivFin.symm k)
  simpa [extend] using h'

/-- The vector in the open face of its interior coordinates. -/
theorem exists_face (z : Fin r → ℝ) :
    ∃ x : CubeDisk (Finset.univ.filter fun i => |z i| < 1).card, ‖x.1‖ < 1 ∧
      ∀ i, |z i| < 1 → extend _ x i = z i := by
  let s := Finset.univ.filter fun i => |z i| < 1
  have hs (k : Fin s.card) : |z (s.equivFin.symm k)| < 1 :=
    (Finset.mem_filter.mp (s.equivFin.symm k).2).2
  have hx : ‖fun k => z (s.equivFin.symm k)‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hs
  refine ⟨⟨fun k => z (s.equivFin.symm k), mem_closedBall_zero_iff.mpr hx.le⟩, hx, fun i hi => ?_⟩
  have h : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  change extend s _ i = z i
  simp [extend, h]

/-- The parametrization of the circle by `[-1, 1]`. -/
def turn (t : ℝ) : Circle := Circle.exp (Real.pi * (t + 1))

theorem turn_of_abs_eq {t : ℝ} (h : |t| = 1) : turn t = 1 := by
  rcases (abs_eq zero_le_one).mp h with rfl | rfl
  · rw [turn, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
  · rw [turn, neg_add_cancel, mul_zero, Circle.exp_zero]

theorem turn_injOn {s t : ℝ} (hs : |s| < 1) (ht : |t| ≤ 1) (h : turn s = turn t) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have h1 : s = t + 2 * m := by
    have := Real.pi_pos
    have h2 : Real.pi * (s - t - 2 * m) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  obtain ⟨h2, h3⟩ := abs_lt.mp hs
  obtain ⟨h4, h5⟩ := abs_le.mp ht
  have h6 : (m : ℝ) < 1 := by linarith
  have h7 : (-1 : ℝ) < m := by linarith
  have h8 : m < 1 := by exact_mod_cast h6
  have h9 : -1 < m := by exact_mod_cast h7
  obtain rfl : m = 0 := by omega
  simpa using h1

theorem exists_turn (c : Circle) : ∃ t : ℝ, |t| ≤ 1 ∧ turn t = c := by
  refine ⟨Complex.arg (-c : ℂ) / Real.pi, ?_, ?_⟩
  · rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    exact Complex.abs_arg_le_pi _
  · refine Circle.ext ?_
    rw [turn, mul_add, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have h := Complex.norm_mul_exp_arg_mul_I (-c : ℂ)
    rw [norm_neg, Circle.norm_coe] at h
    simp only [Complex.ofReal_one, one_mul] at h
    rw [h]
    ring

/-- A coordinate of the cube, moved to the unit interval. -/
def half {n : ℕ} (k : Fin n) : C(CubeDisk n, unitInterval) where
  toFun x := ⟨(x.1 k + 1) / 2, by
    have h := abs_le.mp ((norm_le_pi_norm x.1 k).trans x.norm_le_one)
    constructor <;> linarith [h.1, h.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_apply k).comp continuous_subtype_val).add continuous_const).div_const 2

end TorusCells

open TorusCells

section Torus

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {N : Subgroup T}

/-- Paths in `T/N` lift to `T`. -/
theorem exists_lift_quotient_path [CompactSpace T]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    (hN : IsClosed (N : Set T)) (f : C(unitInterval, T ⧸ N)) :
    ∃ f' : C(unitInterval, T), ∀ t, (f' t : T ⧸ N) = f t := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hT N hN
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have : IsClosed (N : Set T) := hN
  let φ : orbitRel.Quotient N T → T ⧸ N := Quotient.lift (fun t => (t : T ⧸ N)) (by
    rintro a b ⟨g, rfl⟩
    refine (QuotientGroup.eq.mpr ?_)
    change ((g : T) * b)⁻¹ * b ∈ N
    rw [mul_inv_rev, mul_comm b⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    exact N.inv_mem g.2)
  have hφ : Continuous φ := QuotientGroup.continuous_mk.quotient_lift _
  have hb : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun q => ?_⟩
    · induction a using Quotient.inductionOn with | h a => ?_
      induction b using Quotient.inductionOn with | h b => ?_
      have h' := QuotientGroup.eq.mp (show (a : T ⧸ N) = b from h)
      refine Quotient.sound ⟨⟨a⁻¹ * b, h'⟩⁻¹, ?_⟩
      change (a⁻¹ * b)⁻¹ * b = a
      rw [mul_inv_rev, inv_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨Quotient.mk _ t, rfl⟩
  let e : orbitRel.Quotient N T ≃ₜ T ⧸ N :=
    (Equiv.ofBijective φ hb).toHomeomorphOfIsInducing
      (hφ.isClosedEmbedding hb.1).isInducing
  obtain ⟨f', hf'⟩ := exists_lift_path hNL (⟨e.symm ∘ f, e.symm.continuous.comp f.continuous⟩ :
    C(unitInterval, orbitRel.Quotient N T))
  refine ⟨f', fun t => ?_⟩
  have h := congrArg e (hf' t)
  exact h.trans (e.apply_symm_apply _)

theorem isLocallyEuclideanAt_circle_pi :
    ∀ (r : ℕ) (z : Fin r → Circle), IsLocallyEuclideanAt z r
  | 0, z => by
    let f : EuclideanSpace ℝ (Fin 0) → Fin 0 → Circle := fun _ => z
    have hf : f = Homeomorph.homeomorphOfUnique (EuclideanSpace ℝ (Fin 0)) (Fin 0 → Circle) :=
      funext fun _ => Subsingleton.elim _ _
    exact ⟨f, hf ▸ Homeomorph.isOpenEmbedding _, 0, rfl⟩
  | r + 1, z => by
    have h : IsLocallyEuclideanAt (z 0) 1 := by
      have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 1)) (z 0)
      rwa [finrank_euclideanSpace_fin] at h
    have h' := h.prod (isLocallyEuclideanAt_circle_pi r fun i => z i.succ)
    rw [add_comm 1 r] at h'
    let e : Circle × (Fin r → Circle) ≃ₜ (Fin (r + 1) → Circle) :=
      { toEquiv := Fin.consEquiv fun _ => Circle
        continuous_toFun := continuous_pi (Fin.cases continuous_fst fun i =>
          (continuous_apply i).comp continuous_snd)
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun i => continuous_apply i.succ) }
    have h₁ := h'.map e.isOpenEmbedding
    rw [show e (z 0, fun i => z i.succ) = z from Fin.cons_self_tail z] at h₁
    exact h₁

/-- The cells of `T/N ≅ (S¹)ʳ` are the faces of a cube with opposite sides identified. -/
theorem exists_liftedOrbitCells [CompactSpace T] [ConnectedSpace T]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) (hN : IsClosed (N : Set T)) :
    ∃ O : LiftedOrbitCells N, ∀ q : T ⧸ N, IsLocallyEuclideanAt q O.rank := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have : IsClosed (N : Set T) := hN
  have : ConnectedSpace (T ⧸ N) := QuotientGroup.mk_surjective.connectedSpace
    QuotientGroup.continuous_mk
  obtain ⟨r, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle (K := T ⧸ N)
    (isFiniteDimRealLieGroup_quotient hT hN)
  have hγ (i : Fin r) : ∃ f : C(unitInterval, T), ∀ t,
      e (f t : T ⧸ N) = Pi.mulSingle i (turn (2 * t - 1)) := by
    obtain ⟨f, hf⟩ := exists_lift_quotient_path hT hN
      (⟨fun t => e.symm (Pi.mulSingle i (turn (2 * t - 1))), e.symm.continuous.comp
        ((continuous_mulSingle i).comp (by unfold turn; fun_prop))⟩ : C(unitInterval, T ⧸ N))
    exact ⟨f, fun t => by rw [hf]; exact e.apply_symm_apply _⟩
  choose γ hγ using hγ
  let σ (s : Finset (Fin r)) : C(CubeDisk s.card, T) :=
    ⟨fun x => ∏ i : s, γ i.1 (half (s.equivFin i) x), by fun_prop⟩
  have hσ (s : Finset (Fin r)) (x : CubeDisk s.card) (j : Fin r) :
      e (σ s x : T ⧸ N) j = turn (extend s x j) := by
    have h1 : e (σ s x : T ⧸ N) =
        ∏ i : s, (Pi.mulSingle i.1 (turn (x.1 (s.equivFin i))) : Fin r → Circle) := by
      change (e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' N)) (∏ i : s, _) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => (hγ i.1 _).trans ?_
      refine congrArg (Pi.mulSingle (M := fun _ => Circle) i.1) (congrArg turn ?_)
      change 2 * ((x.1 (s.equivFin i) + 1) / 2) - 1 = _
      ring
    rw [h1, Finset.prod_apply, extend]
    split_ifs with hj
    · rw [Finset.prod_eq_single ⟨j, hj⟩ (fun i _ hi => Pi.mulSingle_eq_of_ne
        (fun h => hi (Subtype.ext h.symm)) _) (fun h => (h (Finset.mem_univ _)).elim)]
      exact Pi.mulSingle_eq_same _ _
    · rw [turn_of_abs_eq (by simp)]
      exact Finset.prod_eq_one fun i _ => Pi.mulSingle_eq_of_ne
        (fun h : j = i.1 => hj (h ▸ i.2)) _
  have hmem {s s' : Finset (Fin r)} {x : CubeDisk s.card} {y : CubeDisk s'.card} :
      (σ s x)⁻¹ * σ s' y ∈ N ↔ ∀ j, turn (extend s x j) = turn (extend s' y j) := by
    rw [← QuotientGroup.eq, ← e.injective.eq_iff, funext_iff]
    simp only [hσ]
  have hint {s s' : Finset (Fin r)} {x : CubeDisk s.card} {y : CubeDisk s'.card} (hx : ‖x.1‖ < 1)
      (hy : ‖y.1‖ < 1) (h : (σ s x)⁻¹ * σ s' y ∈ N) (j : Fin r) (hj : j ∈ s ∨ j ∈ s') :
      extend s x j = extend s' y j := by
    have h' := hmem.mp h j
    rcases hj with hj | hj
    · exact turn_injOn ((abs_extend_lt_iff hx j).mpr hj) (abs_extend_le _ _ _) h'
    · exact (turn_injOn ((abs_extend_lt_iff hy j).mpr hj) (abs_extend_le _ _ _) h'.symm).symm
  have hface (z : Fin r → ℝ) (hz : ∀ i, |z i| ≤ 1) :
      ∃ x, ∀ j, turn (extend (Finset.univ.filter fun i => |z i| < 1) x j) = turn (z j) := by
    obtain ⟨x, hx, hxz⟩ := exists_face z
    refine ⟨x, fun j => ?_⟩
    by_cases hj : |z j| < 1
    · rw [hxz j hj]
    · rw [turn_of_abs_eq ((hz j).antisymm (not_lt.mp hj)), turn_of_abs_eq]
      refine (abs_extend_le _ _ _).antisymm (not_lt.mp fun h => hj ?_)
      exact (Finset.mem_filter.mp ((abs_extend_lt_iff hx j).mp h)).2
  refine ⟨{
    Cell := Finset (Fin r)
    finite := inferInstance
    dim := Finset.card
    chr := σ
    eq_of_mem := by
      intro s s' x y hx hy h
      ext j
      rw [← abs_extend_lt_iff hx, ← abs_extend_lt_iff hy]
      refine ⟨fun hj => ?_, fun hj => ?_⟩
      · rwa [← hint hx hy h j (.inl ((abs_extend_lt_iff hx j).mp hj))]
      · rwa [hint hx hy h j (.inr ((abs_extend_lt_iff hy j).mp hj))]
    injective := by
      intro s x y hx hy h
      refine extend_injective s (funext fun j => ?_)
      by_cases hj : j ∈ s
      · exact hint hx hy h j (.inl hj)
      · simp [extend, hj]
    boundary := by
      intro s x hx
      obtain ⟨y, hy⟩ := hface (extend s x) (abs_extend_le s x)
      refine ⟨_, y, Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ?_),
        hmem.mpr hy⟩
      · by_contra hjs
        have := (Finset.mem_filter.mp hj).2
        rw [extend, dite_eq_right hjs] at this
        simp at this
      · by_contra! hc
        refine hx.not_lt ((pi_norm_lt_iff zero_lt_one).mpr fun k => ?_)
        have := (Finset.mem_filter.mp (hc _ (s.equivFin.symm k).2)).2
        simpa [extend] using this
    cover := by
      intro t
      choose z hz hzt using fun j => exists_turn (e (t : T ⧸ N) j)
      obtain ⟨y, hy⟩ := hface z hz
      refine ⟨_, y, QuotientGroup.eq.mp (e.injective (funext fun j => ?_))⟩
      rw [hσ, hy, hzt]
    rank := r
    dim_le := fun s => (Finset.card_le_univ s).trans_eq (Fintype.card_fin r)
    top := Finset.univ
    dim_top := (Finset.card_univ).trans (Fintype.card_fin r) }, fun q =>
      .of_map e.toHomeomorph.isOpenEmbedding (isLocallyEuclideanAt_circle_pi r _)⟩

end Torus

end TopComb
