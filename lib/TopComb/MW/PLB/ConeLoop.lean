module

public import TopComb.MW.PLB.ConeCells
public import TopComb.MW.PLB.ConeNumerics
public import TopComb.MW.Global.Ball.Generic
public import TopComb.PLMfd.SliceManifold
public import TopComb.MW.PLB.Support
public import TopComb.Unknot.ExpansionTools

@[expose] public section

/-!
# Cone-building from per-cell surgery steps

`TopComb.MW.L4.coneBuildStmt_of (hS : ∀ k, SurgStepStmt k) (hC : ConeImageCollapsesStmt) :
∀ w, ConeBuildStmt w`.

For each moving sheet `i` in turn:
1. triangulate `Z` (`|σ| ≤ w + 1` by general position) and take the coordinate cone `CS` on the
   abstract complex (`PLB/ConeCells.lean`), its base mapped onto `Z` by the barycentric map and its
   apex to a point of `Mᵢ` off the other slices (`exists_apex`);
2. add the cells `C(σ)` in order of dimension: the boundary sphere of `C(σ)` already has its
   image `u` in `Mᵢ`; one surgery (`SurgStepStmt`) gives a new slice in which `u` bounds an
   embedded disc missing the earlier image and meeting the other slices only in `Z`;
3. the image of the cone is `Cᵢ`; it collapses onto the image of the apex by
   `ConeImageCollapsesStmt`.
Surgeries on `σᵢ` keep the other sheets, all pairwise intersections, `Z` and the level.
-/

noncomputable section

open Set Metric TopComb TauCeti PreAbstractSimplicialComplex

namespace TopComb.MW.L4

namespace CB

variable {q s c : ℕ} {n : Fin q → ℕ}

/-! ### Steps between sliced configurations -/

/-- `S'` arises from `S` by changing sheet `i` only, rel `∂`, keeping the pairwise intersections. -/
structure Rel (S S' : SlicedConfig q s c n) (i : Fin q) : Prop where
  b : S'.b = S.b
  δ : S'.δ ≤ S.δ
  others : ∀ j, j ≠ i → S'.F j = S.F j
  bd : EqOn (S'.F i) (S.F i) (sphere 0 1)
  pairs : ∀ j, j ≠ i → S'.F i '' Cube (n i) ∩ S'.F j '' Cube (n j) =
    S.F i '' Cube (n i) ∩ S.F j '' Cube (n j)

/-- `S'` arises from `S` rel `∂`, keeping all pairwise intersections. -/
structure Rel0 (S S' : SlicedConfig q s c n) : Prop where
  b : S'.b = S.b
  δ : S'.δ ≤ S.δ
  bd : ∀ i, EqOn (S'.F i) (S.F i) (sphere 0 1)
  pairs : ∀ i j, i ≠ j → S'.F i '' Cube (n i) ∩ S'.F j '' Cube (n j) =
    S.F i '' Cube (n i) ∩ S.F j '' Cube (n j)

theorem Rel.refl (S : SlicedConfig q s c n) (i : Fin q) : Rel S S i :=
  ⟨rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Rel.trans {S S' S'' : SlicedConfig q s c n} {i : Fin q} (h : Rel S S' i)
    (h' : Rel S' S'' i) : Rel S S'' i :=
  ⟨h'.b.trans h.b, h'.δ.trans h.δ, fun j hj => (h'.others j hj).trans (h.others j hj),
    fun _ hx => (h'.bd hx).trans (h.bd hx), fun j hj => (h'.pairs j hj).trans (h.pairs j hj)⟩

theorem Rel0.refl (S : SlicedConfig q s c n) : Rel0 S S :=
  ⟨rfl, le_rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Rel0.trans {S S' S'' : SlicedConfig q s c n} (h : Rel0 S S') (h' : Rel0 S' S'') :
    Rel0 S S'' :=
  ⟨h'.b.trans h.b, h'.δ.trans h.δ, fun i _ hx => (h'.bd i hx).trans (h.bd i hx),
    fun i j hij => (h'.pairs i j hij).trans (h.pairs i j hij)⟩

theorem Rel.rel0 {S S' : SlicedConfig q s c n} {i : Fin q} (h : Rel S S' i) : Rel0 S S' := by
  refine ⟨h.b, h.δ, fun j => ?_, fun a b hab => ?_⟩
  · by_cases hj : j = i
    · subst hj; exact h.bd
    · rw [h.others j hj]; exact fun _ _ => rfl
  · by_cases ha : a = i
    · subst ha; exact h.pairs b (Ne.symm hab)
    · by_cases hb : b = i
      · subst hb; rw [inter_comm, h.pairs a ha, inter_comm]
      · rw [h.others a ha, h.others b hb]

theorem M_eq {S S' : SlicedConfig q s c n} {j : Fin q} (hb : S'.b = S.b) (hF : S'.F j = S.F j) :
    S'.M j = S.M j := by
  ext x; simp [SlicedConfig.M, hb, hF]

theorem M_inter_eq {S S' : SlicedConfig q s c n} (h : Rel0 S S') {a b : Fin q} (hab : a ≠ b) :
    S'.M a ∩ S'.M b = S.M a ∩ S.M b := by
  ext x
  have := congrArg (fun T => (x, S.b) ∈ T) (h.pairs a b hab)
  simp only [mem_inter_iff, eq_iff_iff] at this
  simp only [SlicedConfig.M, mem_inter_iff, mem_ofPred_eq, h.b]
  exact this

theorem Z_eq {S S' : SlicedConfig q s c n} (h : Rel0 S S') (hq : 2 ≤ q) : S'.Z = S.Z := by
  have hpart : ∀ a : Fin q, ∃ b, b ≠ a := fun a =>
    ⟨if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h0 <;> intro e <;> simp [Fin.ext_iff] at e <;> omega⟩
  ext x
  simp only [SlicedConfig.Z, mem_iInter]
  constructor
  · intro hx a
    obtain ⟨b, hb⟩ := hpart a
    have h2 : x ∈ S'.M a ∩ S'.M b := ⟨hx a, hx b⟩
    rw [M_inter_eq h (Ne.symm hb)] at h2
    exact h2.1
  · intro hx a
    obtain ⟨b, hb⟩ := hpart a
    have h2 : x ∈ S.M a ∩ S.M b := ⟨hx a, hx b⟩
    rw [← M_inter_eq h (Ne.symm hb)] at h2
    exact h2.1

theorem genPos_of_rel0 {S S' : SlicedConfig q s c n} (h : Rel0 S S') (hq : 2 ≤ q) {w : ℕ}
    (hg : S.GenPos w) : S'.GenPos w :=
  ⟨by rw [Z_eq h hq]; exact hg.1, fun a b hab => by rw [M_inter_eq h hab]; exact hg.2.1 a b hab,
    fun a b hab => by rw [h.pairs a b hab]; exact hg.2.2 a b hab⟩

/-- `Z` is a compact polyhedron. -/
theorem isCompactPolyhedron_Z (S : SlicedConfig q s c n) (hq : 0 < q) :
    IsCompactPolyhedron S.Z := by
  have hM : ∀ i, IsCompactPolyhedron (S.M i) := fun i =>
    isCompactPolyhedron_slice ((isCompactPolyhedron_cube _).image (S.pl i).isPLOn) S.b
  have key : ∀ T : Finset (Fin q), T.Nonempty → IsCompactPolyhedron (⋂ i ∈ T, S.M i) := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hM a
    | cons a T ha hT ih =>
      rw [Finset.cons_eq_insert, Finset.set_biInter_insert]
      exact (hM a).inter ih
  have := key Finset.univ ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  simpa [SlicedConfig.Z] using this

/-! ### The state of the cone construction on one sheet -/

/-- The hypotheses of `ConeBuildStmt w`. -/
structure Hyp (q s c w : ℕ) (n : Fin q → ℕ) : Prop where
  hq : 2 ≤ q
  hW : ∀ i, n i + w + 3 ≤ s + c
  hc : w + 3 ≤ c
  hns : ∀ i, n i ≤ s
  hsum : ∑ i, n i + s = q * (s + c) + w

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The state after the cells over `P`: the configuration `S` (sheet `i` changed from `S₀`) and the
embedding `κ` of the partial cone `Dom A P` into the slice `Mᵢ`, equal to `coneBary` on the base and
meeting the other slices only in `Z`. -/
def Good (S₀ S : SlicedConfig q s c n) (i : Fin q) (A : PreAbstractSimplicialComplex V)
    (coneBary : (Option V → ℝ) → Fin s → ℝ) (P : Set (Finset V))
    (κ : (Option V → ℝ) → Fin s → ℝ) : Prop :=
  Rel S₀ S i ∧ IsCompactPolyhedron (Dom A P) ∧ TauCeti.IsPiecewiseAffineOn κ (Dom A P) ∧
    InjOn κ (Dom A P) ∧ MapsTo κ (Dom A P) (S.M i ∩ ball 0 1) ∧
    (∀ y ∈ base A, κ y = coneBary y) ∧ ∀ j, j ≠ i → κ '' Dom A P ∩ S.M j ⊆ S₀.Z

open Classical in
/-- **One cell.** If the proper faces of `σ` are done, one surgery adds the cell over `σ`. -/
theorem good_step (hS : ∀ k, SurgStepStmt k) {w : ℕ} (H : Hyp q s c w n)
    {S₀ S : SlicedConfig q s c n} (hgen₀ : S₀.GenPos w) {i : Fin q}
    {A : PreAbstractSimplicialComplex V} {coneBary : (Option V → ℝ) → Fin s → ℝ}
    {P : Set (Finset V)} {κ : (Option V → ℝ) → Fin s → ℝ} (hG : Good S₀ S i A coneBary P κ)
    (hAcard : ∀ τ ∈ A, τ.card ≤ w + 1) {σ : Finset V} (hσ : σ ∈ A) (hσP : σ ∉ P)
    (hP : ∀ τ ∈ A, τ ⊂ σ → τ ∈ P) :
    ∃ S' κ', Good S₀ S' i A coneBary (insert σ P) κ' := by
  obtain ⟨hR, hpoly, hpl, hinj, hmaps, hbase, hoff⟩ := hG
  have hσne := (A.isRelLowerSet_faces hσ).1
  set k := σ.card - 1 with hk
  have hσk : σ.card = k + 1 := by have := hσne.card_pos; omega
  have hkw : k ≤ w := by have := hAcard σ hσ; omega
  obtain ⟨χ, χi, hχpl, hχipl, hχm, hχim, hχl, hχr, hχbd⟩ :=
    CB.exists_cellChart (cellV σ) (k := k) (by rw [card_cellV]; omega)
  have hR0 := hR.rel0
  have hgenS : S.GenPos w := genPos_of_rel0 hR0 H.hq hgen₀
  have hZS : S.Z = S₀.Z := Z_eq hR0 H.hq
  set Ξ := κ '' Dom A P
  have hbdDom : MapsTo χ (CubeBd (k + 1)) (Dom A P) := fun x hx =>
    mem_Dom_of_bd hσ hP (hχm (sphere_subset_closedBall hx)) ((hχbd x (sphere_subset_closedBall hx)).1 hx)
  set u : (Fin (k + 1) → ℝ) → Fin s → ℝ := fun x => κ (χ x)
  have hu_pl : TauCeti.IsPiecewiseAffineOn u (CubeBd (k + 1)) :=
    hpl.comp (hχpl.mono sphere_subset_closedBall) hbdDom
  have hu_inj : InjOn u (CubeBd (k + 1)) :=
    hinj.comp (hχl.injOn.mono sphere_subset_closedBall) hbdDom
  have hu_m : MapsTo u (CubeBd (k + 1)) Ξ := fun x hx => ⟨_, hbdDom hx, rfl⟩
  have hΞpoly : IsCompactPolyhedron Ξ := hpoly.image hpl.isPLOn
  have hΞdim : DimLE Ξ ((w : ℤ) + 1) := by
    have := DimLE.image_of_isPiecewiseAffineOn hpl subset_rfl
      ((dimLE_CS (D := w + 1) hAcard).mono (fun y hy => hy.1) le_rfl)
    push_cast at this; exact this
  have hΞM : Ξ ⊆ S.M i := fun _ ⟨y, hy, e⟩ => e ▸ (hmaps hy).1
  have hΞb : Ξ ⊆ ball 0 1 := fun _ ⟨y, hy, e⟩ => e ▸ (hmaps hy).2
  have hΞoff : ∀ j, j ≠ i → Ξ ∩ S.M j ⊆ S.Z := fun j hj => hZS ▸ hoff j hj
  obtain ⟨S', D, hb', hδ', hoth', hbd', hpair', hΞM', hDpl, hDinj, hDu, hDm, hDΞ, hDoff⟩ :=
    hS k q s c w n H.hq H.hW H.hc H.hns H.hsum hkw S hgenS i Ξ hΞpoly hΞdim hΞM hΞb hΞoff
      u hu_pl hu_inj hu_m
  have hR' : Rel S S' i := ⟨hb', hδ', hoth', hbd', hpair'⟩
  set κ' : (Option V → ℝ) → Fin s → ℝ := fun y => if y ∈ Dom A P then κ y else D (χi y)
  have hκ'D : EqOn κ' κ (Dom A P) := fun y hy => by simp only [κ', hy, ite_true]
  -- on the new cell, `κ'` is `D ∘ χi`
  have hint : ∀ y ∈ cell σ, y ∉ Dom A P → χi y ∉ CubeBd (k + 1) := fun y hy hyD hb => by
    have := (hχbd _ (hχim hy)).1 hb
    rw [hχr hy] at this
    exact hyD (mem_Dom_of_bd hσ hP hy this)
  have hcell : EqOn κ' (fun y => D (χi y)) (cell σ) := by
    intro y hy
    by_cases hyD : y ∈ Dom A P
    · have hb : ∃ j ∈ cellV σ, y j = 0 := by
        by_contra hb
        exact not_mem_Dom_of_int hσ hσP hy hb hyD
      have hxb : χi y ∈ CubeBd (k + 1) := (hχbd _ (hχim hy)).2 (by rw [hχr hy]; exact hb)
      simp only [κ', hyD, ite_true]
      rw [hDu hxb]
      simp only [u, hχr hy]
    · simp only [κ', hyD, ite_false]
  have hcellpoly : IsCompactPolyhedron (cell σ) := (isCell_stdFace _).isCompactPolyhedron
  have hDom' : Dom A (insert σ P) = Dom A P ∪ cell σ := Dom_insert hσ hP
  have hpoly' : IsCompactPolyhedron (Dom A (insert σ P)) := hDom' ▸ hpoly.union hcellpoly
  have hDχ : InjOn (fun y => D (χi y)) (cell σ) := hDinj.comp hχr.injOn hχim
  refine ⟨S', κ', ⟨hR.trans hR', hpoly', ?_, ?_, ?_, fun y hy => ?_, fun j hj => ?_⟩⟩
  · -- PL
    rw [hDom']
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional ?_
      (hDom' ▸ hpoly'.isCompact)
    exact isPLOn_union hpoly hcellpoly (hpl.congr hκ'D).isPLOn
      ((hDpl.comp hχipl hχim).congr hcell).isPLOn
  · -- injective
    rw [hDom']
    have hmix : ∀ y ∈ Dom A P, ∀ y' ∈ cell σ, κ' y = κ' y' → y' ∈ Dom A P := by
      intro y hy y' hy' e
      by_contra hy'D
      rw [hκ'D hy, hcell hy'] at e
      have hmem : D (χi y') ∈ D '' Cube (k + 1) ∩ Ξ := ⟨⟨_, hχim hy', rfl⟩, ⟨y, hy, e⟩⟩
      rw [hDΞ] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      have : x = χi y' := hDinj (sphere_subset_closedBall hx) (hχim hy') (by rw [← hxe, hDu hx])
      exact hint y' hy' hy'D (this ▸ hx)
    intro y hy y' hy' e
    rcases hy with hy | hy <;> rcases hy' with hy' | hy'
    · exact hinj hy hy' (by rwa [hκ'D hy, hκ'D hy'] at e)
    · have := hmix y hy y' hy' e
      exact hinj hy this (by rwa [hκ'D hy, hκ'D this] at e)
    · have := hmix y' hy' y hy e.symm
      exact hinj this hy' (by rwa [hκ'D this, hκ'D hy'] at e)
    · exact hDχ hy hy' (by rwa [hcell hy, hcell hy'] at e)
  · -- into the new slice
    rw [hDom']
    rintro y (hy | hy)
    · rw [hκ'D hy]; exact ⟨hΞM' ⟨y, hy, rfl⟩, hΞb ⟨y, hy, rfl⟩⟩
    · rw [hcell hy]; exact hDm (hχim hy)
  · -- the base
    have hyD : y ∈ Dom A P := ⟨hy.1, Or.inl hy.2⟩
    rw [hκ'D hyD]; exact hbase y hy
  · -- the other slices
    rw [M_eq hb' (hoth' j hj)]
    rintro _ ⟨⟨y, hy, rfl⟩, hyj⟩
    rw [hDom'] at hy
    rcases hy with hy | hy
    · rw [hκ'D hy] at hyj ⊢
      exact hoff j hj ⟨⟨y, hy, rfl⟩, hyj⟩
    · rw [hcell hy] at hyj ⊢
      rw [← hZS]
      exact hDoff j hj ⟨⟨_, hχim hy, rfl⟩, by rwa [← M_eq hb' (hoth' j hj)] at hyj⟩

omit [DecidableEq V] in
theorem Good.congr_P {S₀ S : SlicedConfig q s c n} {i : Fin q} {A : PreAbstractSimplicialComplex V}
    {coneBary : (Option V → ℝ) → Fin s → ℝ} {P P' : Set (Finset V)} {κ : (Option V → ℝ) → Fin s → ℝ}
    (h : Good S₀ S i A coneBary P κ) (hP : P = P') : Good S₀ S i A coneBary P' κ := hP ▸ h

omit [Fintype V] in
theorem apex_none : (apex : Option V → ℝ) none = 1 := by simp [apex]

open Classical in
/-- **The start**: the base onto `Z` by `coneBary`, the apex to a point `p` of `Mᵢ` off the other
slices. -/
theorem good_init {S₀ : SlicedConfig q s c n} {i : Fin q} {A : PreAbstractSimplicialComplex V}
    {coneBary : (Option V → ℝ) → Fin s → ℝ} (hbpl : TauCeti.IsPiecewiseAffineOn coneBary univ)
    (hbinj : InjOn coneBary (base A)) (hbimg : coneBary '' base A = S₀.Z) (hZM : S₀.Z ⊆ S₀.M i)
    (hZb : S₀.Z ⊆ ball 0 1) {p : Fin s → ℝ} (hp : p ∈ S₀.M i ∩ ball 0 1)
    (hpj : ∀ j, j ≠ i → p ∉ S₀.M j) (hj : ∃ j, j ≠ i) :
    ∃ κ, Good S₀ S₀ i A coneBary ∅ κ := by
  set κ : (Option V → ℝ) → Fin s → ℝ := fun y => if y = apex then p else coneBary y
  have hapex : apex ∉ base A := fun h => by
    have := h.2; rw [apex_none] at this; exact one_ne_zero this
  have hκb : EqOn κ coneBary (base A) := fun y hy => by
    have : y ≠ apex := fun e => hapex (e ▸ hy)
    simp only [κ, this, ite_false]
  have hbZ : ∀ y ∈ base A, coneBary y ∈ S₀.Z := fun y hy => hbimg ▸ ⟨y, hy, rfl⟩
  have hpZ : p ∉ S₀.Z := fun h => by
    obtain ⟨j, hj⟩ := hj
    exact hpj j hj (mem_iInter.1 h j)
  have hpt : IsCompactPolyhedron ({apex} : Set (Option V → ℝ)) := by
    simpa using isCompactPolyhedron_convexHull_finset ({apex} : Finset (Option V → ℝ))
  refine ⟨κ, Rel.refl S₀ i, ?_, ?_, ?_, ?_, fun y hy => hκb hy, fun j hj => ?_⟩
  · rw [Dom_empty]; exact isCompactPolyhedron_base.union hpt
  · rw [Dom_empty]
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional ?_
      (isCompactPolyhedron_base.union hpt).isCompact
    refine isPLOn_union isCompactPolyhedron_base hpt
      ((hbpl.mono (subset_univ _)).congr hκb).isPLOn ?_
    exact ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ (Option V → ℝ) p) _).congr fun y hy => by
        rw [mem_singleton_iff.1 hy]; simp [κ]).isPLOn
  · rw [Dom_empty]
    rintro y (hy | hy) y' (hy' | hy') e
    · rw [hκb hy, hκb hy'] at e; exact hbinj hy hy' e
    · rw [mem_singleton_iff.1 hy', hκb hy] at e
      simp only [κ, ite_true] at e
      exact absurd (e ▸ hbZ y hy) hpZ
    · rw [mem_singleton_iff.1 hy, hκb hy'] at e
      simp only [κ, ite_true] at e
      exact absurd (e.symm ▸ hbZ y' hy') hpZ
    · rw [mem_singleton_iff.1 hy, mem_singleton_iff.1 hy']
  · rw [Dom_empty]
    rintro y (hy | hy)
    · rw [hκb hy]; exact ⟨hZM (hbZ y hy), hZb (hbZ y hy)⟩
    · rw [mem_singleton_iff.1 hy]; simp only [κ, ite_true]; exact hp
  · rw [Dom_empty]
    rintro _ ⟨⟨y, hy | hy, rfl⟩, hyj⟩
    · rw [hκb hy]; exact hbZ y hy
    · rw [mem_singleton_iff.1 hy] at hyj ⊢
      simp only [κ, ite_true] at hyj
      exact absurd hyj (hpj j hj)

open Classical in
/-- **All the cells**, in order of dimension. -/
theorem good_all (hS : ∀ k, SurgStepStmt k) {w : ℕ} (H : Hyp q s c w n)
    {S₀ : SlicedConfig q s c n} (hgen₀ : S₀.GenPos w) {i : Fin q}
    {A : PreAbstractSimplicialComplex V} {coneBary : (Option V → ℝ) → Fin s → ℝ}
    (hAcard : ∀ τ ∈ A, τ.card ≤ w + 1) (h0 : ∃ κ, Good S₀ S₀ i A coneBary ∅ κ) :
    ∃ S κ, Good S₀ S i A coneBary {σ | σ ∈ A} κ := by
  set P : ℕ → Set (Finset V) := fun m => {σ | σ ∈ A ∧ σ.card ≤ m}
  have hstep : ∀ m, ∃ S κ, Good S₀ S i A coneBary (P m) κ := by
    intro m
    induction m with
    | zero =>
      obtain ⟨κ, hκ⟩ := h0
      refine ⟨S₀, κ, hκ.congr_P ?_⟩
      ext σ
      simp only [P, mem_empty_iff_false, false_iff, mem_ofPred_eq, nonpos_iff_eq_zero,
        Finset.card_eq_zero, not_and]
      exact fun hσ e => (A.isRelLowerSet_faces hσ).1.ne_empty e
    | succ m ih =>
      set T : Finset (Finset V) := Finset.univ.filter fun σ => σ ∈ A ∧ σ.card = m + 1
      have hU : ∀ U : Finset (Finset V), U ⊆ T →
          ∃ S κ, Good S₀ S i A coneBary (P m ∪ (U : Set (Finset V))) κ := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨S, κ, h⟩ := ih
          exact ⟨S, κ, h.congr_P (by simp)⟩
        | @insert σ U hσU ihU =>
          intro hsub
          obtain ⟨S, κ, h⟩ := ihU ((Finset.subset_insert _ _).trans hsub)
          have hσT := hsub (Finset.mem_insert_self σ U)
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσT
          obtain ⟨S', κ', h'⟩ := good_step hS H hgen₀ h hAcard hσT.1
            (by
              rintro (⟨-, hc⟩ | hc)
              · omega
              · exact hσU hc)
            (fun τ hτ hτσ => Or.inl ⟨hτ, by
              have := Finset.card_lt_card hτσ; omega⟩)
          refine ⟨S', κ', h'.congr_P ?_⟩
          ext τ
          simp only [mem_insert_iff, mem_union, Finset.coe_insert, mem_insert_iff,
            Finset.mem_coe]
          tauto
      obtain ⟨S, κ, h⟩ := hU T subset_rfl
      refine ⟨S, κ, h.congr_P ?_⟩
      ext σ
      simp only [P, T, mem_union, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge σ.card (m + 1) with h3 | h3
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
  obtain ⟨S, κ, h⟩ := hstep (w + 1)
  exact ⟨S, κ, h.congr_P (by ext σ; simp only [P, mem_ofPred_eq]; exact ⟨fun h => h.1,
    fun h => ⟨h, hAcard σ h⟩⟩)⟩

/-- Cones commute with linear maps. -/
theorem coneSet_image_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F →ₗ[ℝ] G) (a : F) (S : Set F) :
    coneSet (f a) (f '' S) = f '' coneSet a S := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    exact ⟨t • y + (1 - t) • a, ⟨y, hy, t, ht, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, t, ht, by simp⟩

/-- **The image of the coordinate cone collapses to the image of the apex**
(`ConeImageCollapsesStmt`, after re-indexing the coordinates by `Fin N`). -/
theorem collapses_image_CS (hC : ConeImageCollapsesStmt)
    {A : PreAbstractSimplicialComplex V} (hne : (base A).Nonempty) {m : ℕ}
    {κ : (Option V → ℝ) → Fin m → ℝ} (hpl : TauCeti.IsPiecewiseAffineOn κ (CS A))
    (hinj : InjOn κ (CS A)) : Collapses (κ '' CS A) {κ apex} := by
  set N := Fintype.card (Option V)
  set ℓ : (Option V → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Option V)).symm
  have hcs : CS A = coneSet apex (base A) := CS_eq_coneSet hne
  have hcone : coneSet (ℓ apex) (ℓ '' base A) = ℓ '' CS A := by
    rw [hcs]; exact coneSet_image_linear ℓ.toLinearMap apex (base A)
  have hℓpl : ∀ X : Set (Option V → ℝ), TauCeti.IsPiecewiseAffineOn ℓ X := fun X =>
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap ℓ.toLinearMap).toContinuousAffineMap X
  have hℓ'pl : ∀ X : Set (Fin N → ℝ), TauCeti.IsPiecewiseAffineOn ℓ.symm X := fun X =>
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap ℓ.symm.toLinearMap).toContinuousAffineMap X
  have hinjc : IsConeInjective (ℓ apex) (ℓ '' base A) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' e
    have e' : ℓ (t • y + (1 - t) • apex) = ℓ (t' • y' + (1 - t') • apex) := by simpa using e
    rcases isConeInjective_base y hy y' hy' t ht t' ht' (ℓ.injective e') with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by rw [h2]⟩
  have hmaps : MapsTo ℓ.symm (coneSet (ℓ apex) (ℓ '' base A)) (CS A) := by
    rw [hcone]; rintro _ ⟨y, hy, rfl⟩; simpa using hy
  have := hC N m (ℓ apex) (ℓ '' base A)
    (isCompactPolyhedron_base.image (hℓpl _).isPLOn) (hne.image _) hinjc
    (fun z => κ (ℓ.symm z)) (hpl.comp (hℓ'pl _) hmaps)
    (hinj.comp ℓ.symm.injective.injOn hmaps)
  rw [hcone] at this
  simp only [LinearEquiv.symm_apply_apply] at this
  convert this using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨ℓ y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp⟩

/-! ### One sheet -/

/-- The properties of the cone `Cᵢ` in the configuration `S` (relative to the original `Z`). -/
def ConeOK (Z₀ : Set (Fin s → ℝ)) (S : SlicedConfig q s c n) (w : ℕ) (i : Fin q)
    (C : Set (Fin s → ℝ)) : Prop :=
  (∃ x₀ ∈ C, Collapses C {x₀}) ∧ Z₀ ⊆ C ∧ C ⊆ S.M i ∧ C ⊆ ball 0 1 ∧ DimLE C ((w : ℤ) + 1) ∧
    ∀ j, j ≠ i → C ∩ S.M j ⊆ Z₀

open Classical in
/-- **Cone-building on one sheet.** -/
theorem cone_on_sheet (hS : ∀ k, SurgStepStmt k) (hC : ConeImageCollapsesStmt) {w : ℕ}
    (H : Hyp q s c w n) {S₀ : SlicedConfig q s c n} (hZb : ∀ x ∈ S₀.Z, x ∈ ball 0 1)
    (hZne : S₀.Z.Nonempty) (hgen₀ : S₀.GenPos w) (i : Fin q) :
    ∃ S C, Rel S₀ S i ∧ ConeOK S₀.Z S w i C := by
  have hq0 : 0 < q := by have := H.hq; omega
  obtain ⟨K, hK⟩ := isCompactPolyhedron_Z S₀ hq0
  have : Fintype K.vertices := (finite_vertices hK.1).fintype
  set A := vertexComplex K
  set coneBary : (Option K.vertices → ℝ) → Fin s → ℝ := fun y => baryMap K (res y)
  have hZdim : DimLE S₀.Z (w : ℤ) := hgen₀.1.mono (fun x hx => ⟨hx, hZb x hx⟩) le_rfl
  have hAcard : ∀ τ ∈ A, τ.card ≤ w + 1 := by
    intro τ hτ
    have hτ' : τ.map (Function.Embedding.subtype _) ∈ K.faces := hτ
    have h := TopComb.MW.DimLE.card_le (hK.2 ▸ hZdim) (K.indep hτ')
      ((A.isRelLowerSet_faces hτ).1.map) (K.convexHull_subset_space hτ')
    rw [Finset.card_map] at h
    omega
  have hrc : res '' base A = realizedCoords A := by
    rw [base_eq, image_image]; simp [res_lift]
  have hbimg : coneBary '' base A = S₀.Z := by
    rw [show coneBary '' base A = baryMap K '' (res '' base A) by rw [image_image], hrc,
      image_baryMap, hK.2]
  have hbinj : InjOn coneBary (base A) := fun y hy y' hy' e => by
    have h := injOn_baryMap (mem_base_iff.1 hy).2 (mem_base_iff.1 hy').2 e
    rw [← lift_res hy.2, ← lift_res hy'.2, h]
  have hbpl : TauCeti.IsPiecewiseAffineOn coneBary univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((baryMap K).comp res).toContinuousAffineMap univ
  have hne : (base A).Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    rw [← hbimg] at hz
    obtain ⟨y, hy, -⟩ := hz
    exact ⟨y, hy⟩
  obtain ⟨p, hp, hpj⟩ := exists_apex S₀ hgen₀ hZne hZb H.hW i
  have hj : ∃ j, j ≠ i :=
    ⟨if i.val = 0 then ⟨1, by have := H.hq; omega⟩ else ⟨0, hq0⟩, by
      split_ifs with h0 <;> intro e <;> simp [Fin.ext_iff] at e <;> omega⟩
  obtain ⟨S, κ, hR, -, hpl, hinj, hmaps, hbase, hoff⟩ := good_all hS H hgen₀ hAcard
    (good_init hbpl hbinj hbimg (fun x hx => mem_iInter.1 hx i) (fun x hx => hZb x hx) hp hpj hj)
  rw [Dom_all] at hpl hinj hmaps hoff
  refine ⟨S, κ '' CS A, hR, ⟨κ apex, ⟨apex, apex_mem_CS, rfl⟩, collapses_image_CS hC hne hpl hinj⟩,
    fun z hz => ?_,
    fun _ ⟨y, hy, e⟩ => e ▸ (hmaps hy).1, fun _ ⟨y, hy, e⟩ => e ▸ (hmaps hy).2, ?_, hoff⟩
  · rw [← hbimg] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy.1, hbase y hy⟩
  · have := DimLE.image_of_isPiecewiseAffineOn hpl subset_rfl (dimLE_CS (D := w + 1) hAcard)
    push_cast at this; exact this

/-! ### All the sheets -/

theorem coneBuild_upto (hS : ∀ k, SurgStepStmt k) (hC : ConeImageCollapsesStmt) {w : ℕ}
    (H : Hyp q s c w n) {S₀ : SlicedConfig q s c n} (hZb : ∀ x ∈ S₀.Z, x ∈ ball 0 1)
    (hZne : S₀.Z.Nonempty) (hgen₀ : S₀.GenPos w) :
    ∀ m, m ≤ q → ∃ (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      Rel0 S₀ S ∧ ∀ i : Fin q, i.val < m → ConeOK S₀.Z S w i (C i) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨S₀, fun _ => ∅, Rel0.refl S₀, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨S, C, hR, hC'⟩ := ih (by omega)
    set i : Fin q := ⟨m, by omega⟩
    have hZ : S.Z = S₀.Z := Z_eq hR H.hq
    obtain ⟨S', Ci, hR', hCi⟩ := cone_on_sheet hS hC H (S₀ := S) (hZ ▸ hZb) (hZ ▸ hZne)
      (genPos_of_rel0 hR H.hq hgen₀) i
    rw [hZ] at hCi
    have hR'0 := hR'.rel0
    refine ⟨S', Function.update C i Ci, hR.trans hR'0, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact hCi
    · rw [Function.update_of_ne hji]
      have hjm : j.val < m := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact h
        · exact absurd (Fin.ext h) hji
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC' j hjm
      have hMj : S'.M j = S.M j := M_eq hR'.b (hR'.others j hji)
      refine ⟨h1, h2, hMj ▸ h3, h4, h5, fun k hk x hx => ?_⟩
      by_cases hki : k = i
      · subst hki
        have hx2 : x ∈ S'.M j ∩ S'.M _ := ⟨hMj ▸ h3 hx.1, hx.2⟩
        rw [M_inter_eq hR'0 hk.symm] at hx2
        exact h6 _ hk ⟨hx.1, hx2.2⟩
      · rw [M_eq hR'.b (hR'.others k hki)] at hx
        exact h6 k hk hx

end CB

/-- **Cone-building from per-cell surgery steps**: `ConeBuildStmt w` for every `w`, from
`SurgStepStmt k` for every `k` (from LML, `TopComb.MW.surgStepStmt_all`) and
`ConeImageCollapsesStmt`. -/
theorem coneBuildStmt_of (hS : ∀ k, SurgStepStmt k) (hC : ConeImageCollapsesStmt) :
    ∀ w, ConeBuildStmt w := by
  intro w q s c n hq hW hc hns hsum S hZb hZne hgen
  have H : CB.Hyp q s c w n := ⟨hq, hW, hc, hns, hsum⟩
  obtain ⟨S', C, hR, hC'⟩ := CB.coneBuild_upto hS hC H hZb hZne hgen q le_rfl
  exact ⟨S', C, hR.b, hR.δ, hR.bd, CB.Z_eq hR hq, hR.pairs, fun i => hC' i i.2⟩

end TopComb.MW.L4
