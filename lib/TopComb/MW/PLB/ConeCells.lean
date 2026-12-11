module

public import TopComb.MW.PLB.GenPos
public import TopComb.Unknot.CubeForms
public import TopComb.Unknot.LinkBoundary
public import TopComb.PLMfd.Geometric

@[expose] public section

/-!
# The cells of the cone on a triangulated polyhedron (for cone-building)

* `TopComb.MW.L4.CB.exists_cellChart`: a PL homeomorphism from the closed unit cube `I^{k+1}` onto a
  coordinate simplex `stdFace W` (`|W| = k + 2`) carrying the boundary sphere onto the points
  with a vanishing `W`-coordinate.
-/

noncomputable section

open Set Metric TopComb TauCeti PreAbstractSimplicialComplex

namespace TopComb.MW.L4.CB

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The cell chart.** -/
theorem exists_cellChart (W : Finset ι) {k : ℕ} (hW : W.card = k + 2) :
    ∃ (χ : (Fin (k + 1) → ℝ) → ι → ℝ) (χi : (ι → ℝ) → Fin (k + 1) → ℝ),
      TauCeti.IsPiecewiseAffineOn χ (Cube (k + 1)) ∧
      TauCeti.IsPiecewiseAffineOn χi (stdFace W) ∧
      MapsTo χ (Cube (k + 1)) (stdFace W) ∧ MapsTo χi (stdFace W) (Cube (k + 1)) ∧
      LeftInvOn χi χ (Cube (k + 1)) ∧ LeftInvOn χ χi (stdFace W) ∧
      ∀ x ∈ Cube (k + 1), (x ∈ CubeBd (k + 1) ↔ ∃ i ∈ W, χ x i = 0) := by
  -- re-indexing `W ≃ Fin (k + 2)`
  set eW : Fin (k + 2) ≃ W := (W.equivFinOfCardEq hW).symm
  let R : (ι → ℝ) →L[ℝ] (Fin (k + 2) → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (eW j : ι)
  let Ex : (Fin (k + 2) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      if h : i ∈ W then ContinuousLinearMap.proj (eW.symm ⟨i, h⟩) else 0
  have hR : ∀ y j, R y j = y (eW j) := fun _ _ => rfl
  have hEx : ∀ z i, Ex z i = if h : i ∈ W then z (eW.symm ⟨i, h⟩) else 0 := fun z i => by
    simp only [Ex, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hsumW : ∀ f : ι → ℝ, ∑ j, f (eW j) = ∑ i ∈ W, f i := fun f => by
    rw [Equiv.sum_comp eW (fun x : W => f x)]
    exact Finset.sum_coe_sort W f
  have hExR : ∀ z, R (Ex z) = z := fun z => by
    funext j; rw [hR, hEx, dite_eq_left (eW j).2]; simp
  have hREx : ∀ y ∈ stdFace W, Ex (R y) = y := fun y hy => by
    funext i
    rw [hEx]
    split_ifs with h
    · rw [hR]; simp
    · exact ((mem_stdFace_iff.1 hy).2.2 i h).symm
  have hExm : MapsTo Ex (stdFace (Finset.univ : Finset (Fin (k + 2)))) (stdFace W) := by
    intro z hz
    obtain ⟨h0, h1, -⟩ := mem_stdFace_iff.1 hz
    refine mem_stdFace_iff.2 ⟨fun i => ?_, ?_, fun i hi => by rw [hEx, dite_eq_right hi]⟩
    · rw [hEx]; split_ifs
      · exact h0 _
      · exact le_rfl
    · rw [← Finset.sum_subset (Finset.subset_univ W) fun i _ hi => by rw [hEx, dite_eq_right hi],
        ← hsumW]
      simpa [hEx] using h1
  have hRm : MapsTo R (stdFace W) (stdFace (Finset.univ : Finset (Fin (k + 2)))) := by
    intro y hy
    obtain ⟨h0, h1, h2⟩ := mem_stdFace_iff.1 hy
    refine mem_stdFace_iff.2 ⟨fun j => h0 _, ?_, fun j hj => absurd (Finset.mem_univ j) hj⟩
    simp only [hR]
    rw [hsumW, Finset.sum_subset (Finset.subset_univ W) fun i _ hi => h2 i hi]
    exact h1
  -- the PL homeomorphism `I^{k+1} ≅ Δ^{k+1}`
  obtain ⟨e1⟩ := isPLBall_closedBall (k + 1)
  obtain ⟨e2⟩ := isPLBall_stdFace_univ k
  set g := e1.symm.trans e2
  obtain ⟨φ, hφ, hφeq⟩ := g.exists_isPLOn_toFun
  obtain ⟨ψ, hψ, hψeq⟩ := g.exists_isPLOn_invFun
  have hφm : MapsTo φ (Cube (k + 1)) (stdFace (Finset.univ : Finset (Fin (k + 2)))) :=
    fun x hx => by rw [hφeq ⟨x, hx⟩]; exact (g.toFun ⟨x, hx⟩).2
  have hψm : MapsTo ψ (stdFace (Finset.univ : Finset (Fin (k + 2)))) (Cube (k + 1)) :=
    fun y hy => by rw [hψeq ⟨y, hy⟩]; exact (g.invFun ⟨y, hy⟩).2
  have hψφ : LeftInvOn ψ φ (Cube (k + 1)) := fun x hx => by
    have h1 : φ x = (g.toFun ⟨x, hx⟩ : _) := hφeq ⟨x, hx⟩
    have h2 := hψeq (g.toFun ⟨x, hx⟩)
    rw [h1, h2, g.left_inv]
  have hφψ : LeftInvOn φ ψ (stdFace (Finset.univ : Finset (Fin (k + 2)))) := fun y hy => by
    have h1 : ψ y = (g.invFun ⟨y, hy⟩ : _) := hψeq ⟨y, hy⟩
    have h2 := hφeq (g.invFun ⟨y, hy⟩)
    rw [h1, h2, g.right_inv]
  have hstdc : IsCompact (stdFace (Finset.univ : Finset (Fin (k + 2)))) := (isCell_stdFace _).2
  have hWc : IsCompact (stdFace W) := (isCell_stdFace _).2
  refine ⟨fun x => Ex (φ x), fun y => ψ (R y), ?_, ?_, fun x hx => hExm (hφm hx),
    fun y hy => hψm (hRm hy), fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap Ex.toContinuousAffineMap univ).comp
      (hφ.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _))
      (mapsTo_univ _ _)
  · exact (hψ.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hstdc).comp
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap R.toContinuousAffineMap _) hRm
  · show ψ (R (Ex (φ x))) = x
    rw [hExR, hψφ hx]
  · show Ex (φ (ψ (R y))) = y
    rw [hφψ (hRm hy), hREx y hy]
  · -- the boundary
    have hb : x ∈ CubeBd (k + 1) ↔ ∃ j, φ x j = 0 := by
      rw [CubeBd, ← plBoundary_closedBall, ← PLEquiv.image_plBoundary (isPLBall_closedBall _) g
        ⟨x, hx⟩, show (g.toHomeomorph ⟨x, hx⟩ : Fin (k + 2) → ℝ) = φ x from (hφeq ⟨x, hx⟩).symm]
      exact mem_plBoundary_stdFace_iff (hφm hx)
    rw [hb]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨eW j, (eW j).2, ?_⟩
      show Ex (φ x) (eW j) = 0
      rw [hEx, dite_eq_left (eW j).2]; simpa using hj
    · rintro ⟨i, hi, h⟩
      refine ⟨eW.symm ⟨i, hi⟩, ?_⟩
      change Ex (φ x) i = 0 at h
      rw [hEx, dite_eq_left hi] at h; exact h

end Chart

/-! ### The cone on an abstract complex, in coordinates

Coordinates `Option V → ℝ`: `none` is the apex, `some v` the vertex `v`. A point of the cone is a
probability vector whose support off the apex is empty or a face. -/

section Cone

variable {V : Type*} [Fintype V] [DecidableEq V] (A : PreAbstractSimplicialComplex V)

/-- The support off the apex. -/
def rsupp (y : Option V → ℝ) : Finset V := Finset.univ.filter fun v => y (some v) ≠ 0

/-- The cone. -/
def CS : Set (Option V → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ (rsupp y = ∅ ∨ rsupp y ∈ A)}

/-- The base, apex and the cells over the faces in `P`. -/
def Dom (P : Set (Finset V)) : Set (Option V → ℝ) :=
  {y | y ∈ CS A ∧ (y none = 0 ∨ rsupp y = ∅ ∨ rsupp y ∈ P)}

/-- The vertex set of the cell over `σ`. -/
def cellV (σ : Finset V) : Finset (Option V) := insert none (σ.image some)

/-- The cell over `σ`: the cone on the face `σ`. -/
def cell (σ : Finset V) : Set (Option V → ℝ) := stdFace (cellV σ)

/-- The apex. -/
def apex : Option V → ℝ := Pi.single none 1

/-- The base. -/
def base : Set (Option V → ℝ) := {y | y ∈ CS A ∧ y none = 0}

variable {A}

omit [DecidableEq V] in
theorem mem_rsupp {y : Option V → ℝ} {v : V} : v ∈ rsupp y ↔ y (some v) ≠ 0 := by
  simp [rsupp]

omit [Fintype V] in
theorem card_cellV (σ : Finset V) : (cellV σ).card = σ.card + 1 := by
  rw [cellV, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    (Option.some_injective V)]

theorem mem_cell_iff {σ : Finset V} {y : Option V → ℝ} :
    y ∈ cell σ ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ rsupp y ⊆ σ := by
  rw [cell, mem_stdFace_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h v hv => ?_, fun h i hi => ?_⟩
  · by_contra hvσ
    exact mem_rsupp.1 hv (h _ (by simp [cellV, hvσ]))
  · cases i with
    | none => exact absurd (Finset.mem_insert_self _ _) hi
    | some v =>
      by_contra hne
      exact hi (by simp [cellV, h (mem_rsupp.2 hne)])

omit [Fintype V] in
theorem exists_zero_cellV_iff {σ : Finset V} {y : Option V → ℝ} :
    (∃ i ∈ cellV σ, y i = 0) ↔ y none = 0 ∨ ∃ v ∈ σ, y (some v) = 0 := by
  simp [cellV]

omit [Fintype V] [DecidableEq V] in
theorem mem_of_rsupp_subset {σ : Finset V} (hσ : σ ∈ A) {τ : Finset V} (hτ : τ ⊆ σ) :
    τ = ∅ ∨ τ ∈ A := by
  rcases τ.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr ((A.isRelLowerSet_faces hσ).2 hτ h)

theorem cell_subset_CS {σ : Finset V} (hσ : σ ∈ A) : cell σ ⊆ CS A := fun y hy => by
  obtain ⟨h0, h1, h2⟩ := mem_cell_iff.1 hy
  exact ⟨h0, h1, mem_of_rsupp_subset hσ h2⟩

/-- Adding a cell whose proper faces are present. -/
theorem Dom_insert {P : Set (Finset V)} {σ : Finset V} (hσ : σ ∈ A)
    (hP : ∀ τ ∈ A, τ ⊂ σ → τ ∈ P) : Dom A (insert σ P) = Dom A P ∪ cell σ := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    rcases h with h | h | h
    · exact Or.inl ⟨hy, Or.inl h⟩
    · exact Or.inl ⟨hy, Or.inr (Or.inl h)⟩
    · rcases h with h | h
      · exact Or.inr (mem_cell_iff.2 ⟨hy.1, hy.2.1, h.le⟩)
      · exact Or.inl ⟨hy, Or.inr (Or.inr h)⟩
  · rintro (⟨hy, h⟩ | hy)
    · exact ⟨hy, h.imp_right (Or.imp_right (Or.inr))⟩
    · refine ⟨cell_subset_CS hσ hy, Or.inr ?_⟩
      have hs := (mem_cell_iff.1 hy).2.2
      rcases eq_or_ne (rsupp y) σ with h | h
      · exact Or.inr (Or.inl h)
      · rcases mem_of_rsupp_subset hσ hs with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (hP _ h' (Finset.ssubset_iff_subset_ne.2 ⟨hs, h⟩)))

/-- The boundary of a cell lies in the earlier domain. -/
theorem mem_Dom_of_bd {P : Set (Finset V)} {σ : Finset V} (hσ : σ ∈ A)
    (hP : ∀ τ ∈ A, τ ⊂ σ → τ ∈ P) {y : Option V → ℝ} (hy : y ∈ cell σ)
    (hb : ∃ i ∈ cellV σ, y i = 0) : y ∈ Dom A P := by
  refine ⟨cell_subset_CS hσ hy, ?_⟩
  have hs := (mem_cell_iff.1 hy).2.2
  rcases exists_zero_cellV_iff.1 hb with h | ⟨v, hv, h⟩
  · exact Or.inl h
  · have hne : rsupp y ⊂ σ := Finset.ssubset_iff_subset_ne.2 ⟨hs, fun e => by
      rw [← e] at hv; exact mem_rsupp.1 hv h⟩
    rcases mem_of_rsupp_subset hσ hs with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (hP _ h' hne))

/-- The interior of a new cell misses the earlier domain. -/
theorem not_mem_Dom_of_int {P : Set (Finset V)} {σ : Finset V} (hσ : σ ∈ A) (hσP : σ ∉ P)
    {y : Option V → ℝ} (hy : y ∈ cell σ) (hb : ¬ ∃ i ∈ cellV σ, y i = 0) : y ∉ Dom A P := by
  rw [exists_zero_cellV_iff] at hb
  push Not at hb
  have hs := (mem_cell_iff.1 hy).2.2
  have heq : rsupp y = σ := le_antisymm hs fun v hv => mem_rsupp.2 (hb.2 v hv)
  rintro ⟨-, h | h | h⟩
  · exact hb.1 h
  · rw [heq] at h
    exact (A.isRelLowerSet_faces hσ).1.ne_empty h
  · rw [heq] at h; exact hσP h

theorem apex_mem_CS : (apex : Option V → ℝ) ∈ CS A := by
  refine ⟨fun i => ?_, ?_, Or.inl ?_⟩
  · simp only [apex, Pi.single_apply]; split_ifs <;> norm_num
  · simp [apex]
  · ext v; simp [rsupp, apex]

theorem eq_apex_of_rsupp {y : Option V → ℝ} (hy : y ∈ CS A) (h : rsupp y = ∅) :
    y = apex := by
  have hz : ∀ v, y (some v) = 0 := fun v => by
    by_contra hv
    have := mem_rsupp.2 hv
    rw [h] at this; simp at this
  have h1 := hy.2.1
  rw [Fintype.sum_option] at h1
  simp only [hz, Finset.sum_const_zero, add_zero] at h1
  funext i
  cases i with
  | none => simp [apex, h1]
  | some v => simp [apex, hz]

/-- The starting domain: base and apex. -/
theorem Dom_empty : Dom A ∅ = base A ∪ {apex} := by
  ext y
  constructor
  · rintro ⟨hy, h | h | h⟩
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr (eq_apex_of_rsupp hy h)
    · exact absurd h (Set.notMem_empty _)
  · rintro (⟨hy, h⟩ | h)
    · exact ⟨hy, Or.inl h⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨apex_mem_CS, Or.inr (Or.inl (by ext v; simp [rsupp, apex]))⟩

omit [DecidableEq V] in
/-- The final domain is the cone. -/
theorem Dom_all : Dom A {σ | σ ∈ A} = CS A := by
  ext y
  refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
  rcases hy.2.2 with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Reading the vertex coordinates. -/
def res : (Option V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (some v)

/-- The base inclusion: apex coordinate `0`. -/
def lift : (V → ℝ) →L[ℝ] (Option V → ℝ) :=
  ContinuousLinearMap.pi fun i => Option.elim i 0 fun v => ContinuousLinearMap.proj v

omit [Fintype V] [DecidableEq V] in
@[simp] theorem res_apply (y : Option V → ℝ) (v : V) : res y v = y (some v) := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem lift_none (z : V → ℝ) : lift z none = 0 := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem lift_some (z : V → ℝ) (v : V) : lift z (some v) = z v := rfl

omit [Fintype V] [DecidableEq V] in
theorem res_lift (z : V → ℝ) : res (lift z) = z := rfl

omit [Fintype V] [DecidableEq V] in
theorem lift_res {y : Option V → ℝ} (h : y none = 0) : lift (res y) = y := by
  funext i; cases i with
  | none => exact h.symm
  | some v => rfl

theorem mem_base_iff {y : Option V → ℝ} :
    y ∈ base A ↔ y none = 0 ∧ res y ∈ realizedCoords A := by
  rw [mem_realizedCoords_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hn⟩
    refine ⟨hn, fun v => h0 _, ?_, ?_⟩
    · rw [Fintype.sum_option, hn, zero_add] at h1; exact h1
    · rcases h2 with h | h
      · have := eq_apex_of_rsupp (A := A) ⟨h0, h1, Or.inl h⟩ h
        rw [this] at hn; simp [apex] at hn
      · exact h
  · rintro ⟨hn, h0, h1, h2⟩
    refine ⟨⟨fun i => ?_, ?_, Or.inr h2⟩, hn⟩
    · cases i with
      | none => rw [hn]
      | some v => exact h0 v
    · rw [Fintype.sum_option, hn, zero_add]; exact h1

theorem base_eq : base A = lift '' realizedCoords A := by
  ext y
  rw [mem_base_iff]
  constructor
  · rintro ⟨hn, hr⟩; exact ⟨res y, hr, lift_res hn⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨rfl, by rw [res_lift]; exact hz⟩

theorem isCompactPolyhedron_base : IsCompactPolyhedron (base A) := by
  rw [base_eq]
  exact (isCompactPolyhedron_realizedCoords A).image
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap lift.toContinuousAffineMap _).isPLOn

/-- **The cone is the cone on the base.** -/
theorem CS_eq_coneSet (hne : (base A).Nonempty) : CS A = coneSet apex (base A) := by
  ext y
  constructor
  · intro hy
    obtain ⟨h0, h1, h2⟩ := hy
    set t := 1 - y none
    by_cases ht : t = 0
    · obtain ⟨b, hb⟩ := hne
      have hnone : y none = 1 := by simp only [t] at ht; linarith
      have hy' : y = apex := by
        refine eq_apex_of_rsupp ⟨h0, h1, h2⟩ ?_
        ext v
        simp only [mem_rsupp, Finset.notMem_empty, iff_false, not_not]
        have hs := h1
        rw [Fintype.sum_option, hnone] at hs
        have hsum0 : ∑ v, y (some v) = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h0 _).1 hsum0 v (Finset.mem_univ _)
      exact ⟨b, hb, 0, ⟨le_rfl, zero_le_one⟩, by rw [hy']; simp⟩
    · have htpos : 0 < t := by
        have hs := h1
        rw [Fintype.sum_option] at hs
        have : 0 ≤ ∑ v, y (some v) := Finset.sum_nonneg fun v _ => h0 _
        exact lt_of_le_of_ne (by simp only [t]; linarith) (Ne.symm ht)
      refine ⟨lift (t⁻¹ • res y), ?_, t, ⟨htpos.le, by simp only [t]; linarith [h0 none]⟩, ?_⟩
      · refine ⟨⟨fun i => ?_, ?_, ?_⟩, rfl⟩
        · cases i with
          | none => simp
          | some v => simp only [lift_some, Pi.smul_apply, smul_eq_mul, res_apply]
                      exact mul_nonneg (inv_nonneg.2 htpos.le) (h0 _)
        · rw [Fintype.sum_option]
          simp only [lift_none, lift_some, Pi.smul_apply, smul_eq_mul, res_apply, zero_add,
            ← Finset.mul_sum]
          have hs := h1
          rw [Fintype.sum_option] at hs
          rw [show ∑ v, y (some v) = t by simp only [t]; linarith]
          exact inv_mul_cancel₀ ht
        · have : rsupp (lift (t⁻¹ • res y)) = rsupp y := by
            ext v; simp [mem_rsupp, ht]
          rw [this]; exact h2
      · funext i
        cases i with
        | none => simp [apex, t]
        | some v => simp [apex, smul_smul, mul_inv_cancel₀ ht]
  · rintro ⟨b, ⟨⟨hb0, hb1, hb2⟩, hbn⟩, t, ht, rfl⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, apex]
      exact add_nonneg (mul_nonneg ht.1 (hb0 i))
        (mul_nonneg (by linarith [ht.2]) (by simp only [Pi.single_apply]; split_ifs <;> norm_num))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hb1, apex]
      simp
    · by_cases ht0 : t = 0
      · left; ext v; simp [mem_rsupp, ht0, apex]
      · have : rsupp (t • b + (1 - t) • apex) = rsupp b := by
          ext v; simp [mem_rsupp, apex, ht0]
        rw [this]; exact hb2

/-- The apex sees the base injectively. -/
theorem isConeInjective_base : IsConeInjective apex (base A) := by
  intro y hy y' hy' t ht t' ht' h
  have hn := congrFun h none
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy.2, hy'.2, apex, Pi.single_eq_same,
    mul_zero, zero_add, mul_one] at hn
  have htt : t = t' := by linarith
  subst htt
  by_cases ht0 : t = 0
  · exact Or.inl ⟨ht0, ht0⟩
  · refine Or.inr ⟨rfl, ?_⟩
    have := add_right_cancel h
    exact smul_right_injective _ ht0 this

/-- **Dimension of the cone.** -/
theorem dimLE_CS {D : ℕ} (hD : ∀ σ ∈ A, σ.card ≤ D) : DimLE (CS A) (D : ℤ) := by
  have hsub : CS A ⊆ {apex} ∪ ⋃ σ ∈ {σ : Finset V | σ ∈ A}, cell σ := by
    intro y hy
    rcases hy.2.2 with h | h
    · exact Or.inl (eq_apex_of_rsupp hy h)
    · exact Or.inr (mem_biUnion (show rsupp y ∈ {σ : Finset V | σ ∈ A} from h)
        (mem_cell_iff.2 ⟨hy.1, hy.2.1, subset_rfl⟩))
  refine (DimLE.union ?_ (DimLE.biUnion (Set.toFinite _) fun σ hσ => ?_)).mono hsub le_rfl
  · refine dimLE_of_subset (P := AffineSubspace.mk' apex ⊥) (by simp) ?_
    rw [AffineSubspace.direction_mk', finrank_bot]; positivity
  · refine dimLE_of_subset (P := affineSpan ℝ (cell σ)) (subset_affineSpan ℝ _) ?_
    rw [direction_affineSpan, cell, finrank_vectorSpan_stdFace (card_cellV σ)]
    exact_mod_cast hD σ hσ

end Cone

end TopComb.MW.L4.CB
