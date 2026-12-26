module

public import TopComb.FramedSurgery.Operation
public import TopComb.FramedSurgery.CoreComplement
public import TopComb.Homotopy.TruncatedAux
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

@[expose] public section

/-!
# The effect of the replacement of a tube on homotopy groups

Let `φ : Sⁱ × ℝˡ⁺¹ → X` be a tube, `i, l ≥ 1`, in a path connected manifold `X`.

* `TopComb.FramedSurgery.IsSphereTube.isNConnected_val`: the inclusion `X ∖ φ(Sⁱ × 0) → X` is
  `l`-connected;
* `TopComb.FramedSurgery.IsReplacement.isNConnected_left`: the inclusion `X ∖ φ(Sⁱ × 0) → X_φ` is
  `i`-connected;
* `TopComb.FramedSurgery.IsReplacement.isNConnected`: `X_φ` is `n`-connected if `X` is,
  `n ≤ i`, `n < l`;
* `TopComb.FramedSurgery.IsReplacement.nullhomotopic_of_homotopic`: for `i < l`, a map
  `Sⁱ → X ∖ φ(Sⁱ × 0)` that is homotopic to `φ|Sⁱ × 0` in `X` is null-homotopic in `X_φ`;
* `TopComb.FramedSurgery.IsReplacement.exists_quotient`: for `i < l` there is a surjection
  `π_i(X) → π_i(X_φ)` that sends the class of `φ|Sⁱ × 0` to 1.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module TopologicalSpace

open scoped ContDiff Manifold EuclideanSpace Topology.Homotopy

namespace TopComb.FramedSurgery

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [T2Space X] [TopologicalSpace Y] [ChartedSpace E Y] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X}

theorem pathConnectedSpace_unitSphere {n : ℕ} (hn : n ≠ 0) : PathConnectedSpace (UnitSphere n) := by
  have h1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h1 0 zero_le_one)

/-- The inclusion `X ∖ φ(Sⁱ × 0) → X`. -/
def IsSphereTube.val (h : IsSphereTube (E := E) φ) : C(h.compl, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `X ∖ φ(Sⁱ × 0) → X_φ`. -/
def IsReplacement.left {h : IsSphereTube (E := E) φ} {s₁ : h.compl → Y}
    {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y} (r : IsReplacement h s₁ s₂) :
    C(h.compl, Y) := ⟨s₁, r.isOpenEmbedding_left.continuous⟩

variable (h : IsSphereTube (E := E) φ)

/-- **The complement of the core is path connected** if `X` is path connected. -/
theorem IsSphereTube.pathConnectedSpace_compl [PathConnectedSpace X] (hi : i ≠ 0) (hl : l ≠ 0) :
    PathConnectedSpace h.compl := by
  have := pathConnectedSpace_unitSphere hi
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have h1 : IsPreconnected (h.compl : Set X) := isPreconnected_compl_core
    (by rw [finrank_euclideanSpace_fin]; omega) h.isOpenEmbedding
    (isOpen_compl_iff.1 h.compl.isOpen)
  have h2 : IsPathConnected (h.compl : Set X) := (h.compl.isOpen.isConnected_iff_isPathConnected).1
    ⟨nonempty_coe_sort.1 h.nonempty_compl, h1⟩
  exact isPathConnected_iff_pathConnectedSpace.1 h2

/-- **The inclusion** `X ∖ φ(Sⁱ × 0) → X` is `l`-connected. -/
theorem IsSphereTube.isNConnected_val [PathConnectedSpace X] (hi : i ≠ 0) (hl : l ≠ 0) :
    h.val.IsNConnected l := by
  have h1 := h.pathConnectedSpace_compl hi hl
  exact isNConnected_compl_core hl (by rw [finrank_euclideanSpace_fin]) h.isOpenEmbedding
    (isOpen_compl_iff.1 h.compl.isOpen) (isPathConnected_iff_pathConnectedSpace.2 h1)

variable {h} {s₁ : h.compl → Y} {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y}

/-- **The inclusion** `X ∖ φ(Sⁱ × 0) → X_φ` is `i`-connected. -/
theorem IsReplacement.isNConnected_left [PathConnectedSpace X]
    (r : IsReplacement h s₁ s₂) (hi : i ≠ 0) (hl : l ≠ 0) : r.left.IsNConnected i := by
  have h1 := h.pathConnectedSpace_compl hi hl
  let j : UnitSphere l × EuclideanSpace ℝ (Fin (i + 1)) → Y := s₂ ∘ Prod.swap
  have hj : IsOpenEmbedding j :=
    r.isOpenEmbedding_right.comp (Homeomorph.prodComm _ _).isOpenEmbedding
  have hc : (tubeCore j)ᶜ = range s₁ := by
    ext z
    constructor
    · intro hz
      refine (r.mem_range_or z).elim id ?_
      rintro ⟨q, rfl⟩
      have hq : q.1 ≠ 0 := fun h0 ↦ hz ⟨q.2, congrArg s₂ (Prod.ext h0.symm rfl)⟩
      have h2 : (polarInv i l q).2 ≠ 0 := polarMap_fst_ne_zero (p := q.swap) hq
      exact ⟨⟨_, h.apply_mem_compl.2 h2⟩, (r.eq_iff _ _).2 ⟨_, h2, rfl,
        congrArg Prod.swap (polarInv_polarMap (p := q.swap) hq)⟩⟩
    · rintro ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨p, hp, -, h2⟩ := (r.eq_iff x _).1 hy.symm
      exact polarMap_fst_ne_zero hp (congrArg Prod.fst h2)
  let e : h.compl ≃ₜ ((tubeCore j)ᶜ : Set Y) :=
    r.isOpenEmbedding_left.isEmbedding.toHomeomorph.trans (.setCongr hc.symm)
  have h2 : IsPathConnected (tubeCore j)ᶜ := by
    rw [hc]
    exact isPathConnected_range r.isOpenEmbedding_left.continuous
  have h3 := isNConnected_compl_core (j := j) hi (by rw [finrank_euclideanSpace_fin]) hj
    (isOpen_compl_iff.1 (by rw [hc]; exact r.isOpenEmbedding_left.isOpen_range)) h2
  exact h3.comp (e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected i)

/-- **The connectivity of** `X_φ`: it is `n`-connected if `X` is, for `n ≤ i` and `n < l`. -/
theorem IsReplacement.isNConnected (r : IsReplacement h s₁ s₂) (hi : i ≠ 0) {n : ℕ}
    (hX : IsNConnected n X) (hni : n ≤ i) (hnl : n < l) : IsNConnected n Y := by
  have := hX.pathConnectedSpace
  have h1 := isNConnected_source ((h.isNConnected_val hi (by omega)).mono hnl) hX
  exact isNConnected_target ((r.isNConnected_left hi (by omega)).mono hni) h1

/-- **Path connectedness of** `X_φ` for path connected `X`, if `i ≠ 0` and `l ≠ 0`. -/
theorem IsReplacement.pathConnectedSpace [PathConnectedSpace X]
    (r : IsReplacement h s₁ s₂) (hi : i ≠ 0) (hl : l ≠ 0) : PathConnectedSpace Y :=
  (r.isNConnected hi (isNConnected_zero_iff_pathConnectedSpace.2 ‹_›) (Nat.zero_le _)
    (Nat.pos_of_ne_zero hl)).pathConnectedSpace

/-- The sphere `x ↦ φ(x, y)`, `‖y‖ = 1`, parallel to the core. -/
def IsSphereTube.parallel (h : IsSphereTube (E := E) φ) (y : UnitSphere l) :
    C(UnitSphere i, h.compl) :=
  ⟨fun x ↦ ⟨φ (x, y), h.apply_mem_compl.2 (ne_zero_of_mem_unit_sphere y)⟩,
    (h.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The core of a tube as a map of `Sⁱ`. -/
def IsSphereTube.core (h : IsSphereTube (E := E) φ) : C(UnitSphere i, X) :=
  ⟨fun x ↦ φ (x, 0), h.continuous.comp (by fun_prop)⟩

theorem IsSphereTube.homotopic_parallel (h : IsSphereTube (E := E) φ) (y : UnitSphere l) :
    (h.val.comp (h.parallel y)).Homotopic h.core :=
  ⟨{ toFun := fun p ↦ φ (p.2, (1 - (p.1 : ℝ)) • (y : EuclideanSpace ℝ (Fin (l + 1))))
     continuous_toFun := h.continuous.comp (by fun_prop)
     map_zero_left := fun x ↦ by
      change φ (x, (1 - (0 : ℝ)) • (y : EuclideanSpace ℝ (Fin (l + 1)))) = φ (x, y)
      rw [sub_zero, one_smul]
     map_one_left := fun x ↦ by
      change φ (x, (1 - (1 : ℝ)) • (y : EuclideanSpace ℝ (Fin (l + 1)))) = φ (x, 0)
      rw [sub_self, zero_smul] }⟩

/-- **The core bounds a disk in** `X_φ`: the sphere `x ↦ φ(x, y)` is null-homotopic in `X_φ`. -/
theorem IsReplacement.nullhomotopic_parallel (r : IsReplacement h s₁ s₂) (y : UnitSphere l) :
    (r.left.comp (h.parallel y)).Nullhomotopic := by
  have h1 : ∀ x : UnitSphere i,
      s₁ (h.parallel y x) = s₂ ((x : EuclideanSpace ℝ (Fin (i + 1))), y) := fun x ↦
    (r.eq_iff _ _).2 ⟨(x, y), ne_zero_of_mem_unit_sphere y, rfl, by
      have h := polarMap_smul x y one_pos
      rwa [one_smul, one_smul] at h⟩
  refine ⟨s₂ (0, y), ⟨{ toFun := fun p ↦ s₂ ((1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ _), y)
                        continuous_toFun := r.isOpenEmbedding_right.continuous.comp (by fun_prop)
                        map_zero_left := fun x ↦ ?_
                        map_one_left := fun x ↦ ?_ }⟩⟩
  · change s₂ ((1 - (0 : ℝ)) • (x : EuclideanSpace ℝ (Fin (i + 1))), y) = s₁ (h.parallel y x)
    rw [sub_zero, one_smul, h1]
  · change s₂ ((1 - (1 : ℝ)) • (x : EuclideanSpace ℝ (Fin (i + 1))), y) = s₂ (0, y)
    rw [sub_self, zero_smul]

/-- **The class of the core is trivial in** `X_φ`: for `i < l`, a map `g : Sⁱ → X ∖ φ(Sⁱ × 0)` that
is homotopic to `φ|Sⁱ × 0` in `X` is null-homotopic in `X_φ`. -/
theorem IsReplacement.nullhomotopic_of_homotopic [PathConnectedSpace X]
    (r : IsReplacement h s₁ s₂) (hi : i ≠ 0) (hil : i < l) {g : C(UnitSphere i, h.compl)}
    (hg : (h.val.comp g).Homotopic h.core) : (r.left.comp g).Nullhomotopic := by
  let := sphereCWComplex (ι := Fin (i + 1)) (n := i) (by simp)
  have hs : Truncated.Small (sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) i := by
    intro m hm
    have hF := finite_sphereCWComplex (ι := Fin (i + 1)) (n := i) (by simp)
    have := hF.toFiniteType.finite_cell m
    have h1 : Nat.card (Topology.RelCWComplex.cell
        (sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1) m) ≠ 0 := Nat.card_pos.ne'
    rw [nat_card_cell_sphereCWComplex] at h1
    by_contra h2
    exact h1 (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  have h1 : g.Homotopic (h.parallel (basePoint l)) := Truncated.unique_low
    ((h.isNConnected_val hi (by omega)).mono hil) hs
      (hg.trans (h.homotopic_parallel (basePoint l)).symm)
  obtain ⟨z, hz⟩ := r.nullhomotopic_parallel (basePoint l)
  exact ⟨z, ((ContinuousMap.Homotopic.refl r.left).comp h1).trans hz⟩

/-- **The homotopy group** `π_i(X_φ)`, `1 ≤ i < l`: there is a surjective homomorphism
`π_i(X) → π_i(X_φ)` that is compatible with the maps of `π_i(X ∖ φ(Sⁱ × 0))` and that sends every
class represented by a map that is homotopic to `φ|Sⁱ × 0` to 1. -/
theorem IsReplacement.exists_quotient [PathConnectedSpace X] [NeZero i]
    (r : IsReplacement h s₁ s₂) (hil : i < l) (x₀ : h.compl) :
    ∃ ψ : HomotopyGroup (Fin i) X (x₀ : X) →* HomotopyGroup (Fin i) Y (s₁ x₀), Surjective ψ ∧
      (∀ g, ψ (HomotopyGroup.mapHom h.val rfl g) = HomotopyGroup.mapHom r.left rfl g) ∧
      ∀ p : Ω^ (Fin i) X (x₀ : X), (GenLoop.toSphere p).Homotopic h.core → ψ ⟦p⟧ = 1 := by
  have hi : i ≠ 0 := NeZero.ne i
  have c₁ := h.isNConnected_val hi (by omega)
  have c₂ := r.isNConnected_left hi (by omega)
  let e : HomotopyGroup (Fin i) h.compl x₀ ≃* HomotopyGroup (Fin i) X (x₀ : X) :=
    MulEquiv.ofBijective (HomotopyGroup.mapHom h.val rfl)
      ⟨c₁.injective i hil x₀, c₁.surjective i hil.le x₀⟩
  have he : ∀ g, e.symm (HomotopyGroup.mapHom h.val rfl g) = g := e.symm_apply_apply
  refine ⟨(HomotopyGroup.mapHom r.left rfl).comp e.symm.toMonoidHom,
    (c₂.surjective i le_rfl x₀).comp e.symm.surjective, fun g ↦ congrArg _ (he g), fun p hp ↦ ?_⟩
  obtain ⟨g, hg⟩ := e.surjective ⟦p⟧
  obtain ⟨q, rfl⟩ := Quotient.exists_rep g
  have h1 : (GenLoop.toSphere (GenLoop.map h.val rfl q)).Homotopic h.core :=
    (GenLoop.homotopic_iff_toSphere.1 (Quotient.exact hg)).homotopic.trans hp
  change HomotopyGroup.map r.left rfl (e.symm ⟦p⟧) = 1
  rw [← hg, show e.symm (e ⟦q⟧) = ⟦q⟧ from e.symm_apply_apply _, HomotopyGroup.map_mk]
  refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).2 ?_
  rw [GenLoop.toSphere_map]
  rw [GenLoop.toSphere_map] at h1
  exact r.nullhomotopic_of_homotopic hi hil h1

end TopComb.FramedSurgery
