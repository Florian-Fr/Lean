module

public import TopComb.Manifold.Surface.A3Lift

/-!
# Polygon complex models, `0`-handles and `2`-handles

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
A `Model X B` is a polygon complex `C` with at least two edges on each disc and with boundary
cycles, and a homeomorphism `X ≃ₜ C.Space` carrying `B` onto the free boundary. Attaching a
`0`-handle (`exists_model_zero`: a new disc) or a `2`-handle (`exists_model_two`: the attaching
circle is a whole boundary cycle, capped by a disc glued along its edges, after subdividing a
one-edge cycle) to a modelled space gives a modelled space.
-/

@[expose] public section

open Set Topology Function Real CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

/-- **A polygon complex model of a space `X` with boundary `B`.** -/
structure Model (X : Type u) [TopologicalSpace X] (B : Set X) where
  /-- The polygon complex. -/
  C : PolyComplex
  /-- The homeomorphism. -/
  e : X ≃ₜ C.Space
  he : e '' B = C.freeBoundary
  two : ∀ j, 2 ≤ C.e j
  /-- The boundary cycles. -/
  bd : C.Bdry

namespace PolyComplex

variable {C : PolyComplex}

theorem isClosed_range_curve [T2Space C.Space] {L : List C.OEdge} (hL : L ≠ [])
    (hl : CycChain C.Link L) : _root_.IsClosed (range (C.curve L hL)) := by
  have hc := C.continuous_curve hL hl
  have : range (C.curve L hL) = C.curve L hL '' Icc 0 1 := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      rw [← curve_add_int _ _ _ _ ⌊t⌋, Int.fract_add_floor]
    · rintro ⟨t, -, rfl⟩
      exact ⟨t, rfl⟩
  rw [this]
  exact (isCompact_Icc.image hc).isClosed

/-- **A connected subset of the free boundary lies on one boundary cycle.** -/
theorem Bdry.subset_range_curve [T2Space C.Space] (B : C.Bdry) {S : Set C.Space}
    (hS : IsPreconnected S) (hSB : S ⊆ C.freeBoundary) {L : List C.OEdge} (hL : L ∈ B.cyc)
    {t : ℝ} (ht : C.curve L (B.ne_nil L hL) t ∈ S) : S ⊆ range (C.curve L (B.ne_nil L hL)) := by
  let T : List C.OEdge → Set C.Space := fun M => {q | ∃ h : M ≠ [], q ∈ range (C.curve M h)}
  have hT : ∀ M ∈ B.cyc, _root_.IsClosed (T M) := by
    intro M hM
    have : T M = range (C.curve M (B.ne_nil M hM)) := by
      ext q; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨B.ne_nil M hM, h⟩⟩
    rw [this]; exact isClosed_range_curve _ (B.link M hM)
  let v := ⋃ M ∈ {M | M ∈ B.cyc ∧ M ≠ L}, T M
  have hv : _root_.IsClosed v := by
    refine Set.Finite.isClosed_biUnion ?_ fun M hM => hT M hM.1
    exact (B.cyc.finite_toSet).subset fun M hM => hM.1
  have hsub : S ⊆ range (C.curve L (B.ne_nil L hL)) ∪ v := by
    intro q hq
    obtain ⟨M, hM, t', rfl⟩ := B.exists_curve_of_mem_freeBoundary (hSB hq)
    by_cases hML : M = L
    · subst hML; exact Or.inl ⟨t', rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨M, ⟨hM, hML⟩, B.ne_nil M hM, t', rfl⟩)
  have hdisj : S ∩ (range (C.curve L (B.ne_nil L hL)) ∩ v) = ∅ := by
    ext q
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨t₁, ht₁⟩ hq
    obtain ⟨M, ⟨hM, hML⟩, h'⟩ := mem_iUnion₂.1 hq
    obtain ⟨_, t₂, ht₂⟩ := h'
    exact hML (B.curve_eq_curve hM hL (ht₂.trans ht₁.symm)).1
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hS) _ v
    (isClosed_range_curve _ (B.link L hL)) hv hsub hdisj with h | h
  · exact h
  · exfalso
    obtain ⟨M, ⟨hM, hML⟩, h'⟩ := mem_iUnion₂.1 (h ht)
    obtain ⟨_, t', ht'⟩ := h'
    exact hML (B.curve_eq_curve hM hL ht').1

end PolyComplex

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### `0`-handles -/

/-- The `0`-handle as the closed disc. -/
def handleZero : Disk ≃ₜ (TopCat.disk.{u} 0 × TopCat.disk.{u} (2 - 0)) where
  toFun z := (default, diskTwo z)
  invFun p := diskTwo.symm p.2
  left_inv z := by simp
  right_inv p := Prod.ext (Subsingleton.elim _ _) (by simp)
  continuous_toFun := continuous_const.prodMk diskTwo.continuous
  continuous_invFun := diskTwo.symm.continuous.comp continuous_snd

/-- **Attaching a `0`-handle to a modelled space.** -/
theorem exists_model_zero [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 0 × TopCat.disk.{u} (2 - 0)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 0 × TopCat.disk.{u} (2 - 0)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 0).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 0)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B) : Nonempty (Model Y B') := by
  let G : M.C.GlueData :=
    { m := 2
      m_pos := by norm_num
      att := fun _ => none
      flag := fun _ => false
      att_free := fun _ _ _ h => by cases h
      att_inj := fun _ _ _ _ _ h => by cases h }
  obtain ⟨Ψ, hΨB, -, -, hinj, hY2, hY3⟩ := exists_homeomorph_glue 0 B B' α χ j sq hαinj hχB
    hjB M.C M.e M.he G handleZero
    (fun z => ⟨fun h => absurd h (not_mem_range_incl_zero _),
      fun ⟨_, _, _, h, _⟩ => by cases h⟩)
    (fun _ _ _ h => by cases h)
    (fun z => by
      change diskTwo z ∈ _ ↔ _
      rw [mem_range_incl_diskTwo]
      constructor
      · intro hz
        obtain ⟨l, hl, τ, hτ, rfl⟩ := exists_edgeDisk (m := 2) (by norm_num) hz
        exact ⟨l, hl, rfl, τ, hτ, rfl⟩
      · rintro ⟨l, -, -, τ, -, rfl⟩
        exact norm_edgeDisk _ _ _)
    (fun _ _ _ _ _ _ s => isEmptyElim s.1)
  refine ⟨⟨G.toComplex, Ψ, hΨB, fun o => ?_, G.bdryZero M.bd rfl (fun _ => rfl) hinj hY2
    fun z q h => ?_⟩⟩
  · cases o with
    | none => exact le_rfl
    | some j => exact M.two j
  · obtain ⟨s, -⟩ := hY3 z q h
    exact isEmptyElim s.1

/-! ### `2`-handles -/

/-- The attaching circle of a `2`-handle. -/
def attCircle {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of X)
    (w : S1) : P.Space :=
  e (α (sphTwo w, default))

theorem continuous_attCircle {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of X) :
    Continuous (attCircle e α) :=
  e.continuous.comp (α.hom.continuous.comp (continuous_sphTwo.prodMk continuous_const))

theorem injective_attCircle {P : PolyComplex} (e : X ≃ₜ P.Space)
    (α : TopCat.of (TopCat.diskBoundary.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of X)
    (hα : Injective α) : Injective (attCircle e α) := fun _ _ h =>
  sphTwo_injective (Prod.mk.inj (hα (e.injective h))).1

/-- The `2`-handle as the closed disc, through the cone over a circle homeomorphism. -/
def handleTwo (ψ : S1 ≃ₜ S1) : Disk ≃ₜ (TopCat.disk.{u} 2 × TopCat.disk.{u} (2 - 2)) where
  toFun z := (diskTwo (coneHomeomorph ψ z), default)
  invFun p := (coneHomeomorph ψ).symm (diskTwo.symm p.1)
  left_inv z := by simp
  right_inv p := Prod.ext (by simp) (Subsingleton.elim _ _)
  continuous_toFun := (diskTwo.continuous.comp (coneHomeomorph ψ).continuous).prodMk
    continuous_const
  continuous_invFun := (coneHomeomorph ψ).symm.continuous.comp
    (diskTwo.symm.continuous.comp continuous_fst)

/-- **Attaching a `2`-handle along a whole boundary cycle with at least two edges.** -/
theorem exists_model_two_core [T2Space X] [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 2).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 2)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B)
    {L : List M.C.OEdge} (hL : L ∈ M.bd.cyc) (hn : 2 ≤ L.length)
    (hsub : ∀ w, attCircle M.e α w ∈ range (M.C.curve L (M.bd.ne_nil L hL))) :
    Nonempty (Model Y B') := by
  classical
  have : T2Space M.C.Space := M.e.symm.isEmbedding.t2Space
  have hLne := M.bd.ne_nil L hL
  have hlink := M.bd.link L hL
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_range_subset (M.C.curve_add_one L hLne)
    (M.C.continuous_curve hLne hlink) (M.bd.curve_injOn hL) (continuous_attCircle M.e α)
    (injective_attCircle M.e α hαinj) (by rintro _ ⟨w, rfl⟩; exact hsub w)
  let B1 := M.bd.ofPerm (List.perm_cons_erase hL)
  have hcyc : B1.cyc = L :: M.bd.cyc.erase L := rfl
  let G : M.C.GlueData :=
    { m := L.length
      m_pos := by omega
      att := fun l => if h : l < L.length then some L[l].1 else none
      flag := fun l => if h : l < L.length then L[l].2 else false
      att_free := fun l hl f hf => by
        simp only [hl, ↓reduceDIte, Option.some.injEq] at hf
        rw [← hf]
        exact M.bd.free_getElem hL hl
      att_inj := fun l hl l' hl' f hf hf' => by
        simp only [hl, hl', ↓reduceDIte, Option.some.injEq] at hf hf'
        exact (M.bd.eq_of_map_eq M.bd.nodup_edge hL hL hl hl' (hf.trans hf'.symm)).2 }
  have hatt : ∀ l (hl : l < L.length), G.att l = some L[l].1 := fun l hl => by
    simp [G, hl]
  have hflag : ∀ l (hl : l < L.length), G.flag l = L[l].2 := fun l hl => by
    simp [G, hl]
  have hcone : ∀ z : Disk, ∀ hz : ‖(z : ℂ)‖ = 1,
      coneHomeomorph ψ z = (ψ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).toDisk := fun z hz =>
    Subtype.ext (coneHomeomorph_of_norm ψ z hz)
  obtain ⟨Ψ, hΨB, -, -, hinj, -, -⟩ := exists_homeomorph_glue 2 B B' α χ j sq hαinj hχB
    hjB M.C M.e M.he G (handleTwo ψ)
    (fun z => by
      change diskTwo (coneHomeomorph ψ z) ∈ _ ↔ _
      rw [mem_range_incl_diskTwo, norm_coneHomeomorph]
      constructor
      · intro hz
        obtain ⟨l, hl, τ, hτ, rfl⟩ := exists_edgeDisk (m := L.length) (by omega) hz
        exact ⟨l, hl, _, hatt l hl, τ, hτ, rfl⟩
      · rintro ⟨l, -, -, -, τ, -, rfl⟩
        exact norm_edgeDisk _ _ _)
    (fun l hl f hf τ hτ s hs => by
      rw [hatt l hl, Option.some.injEq] at hf
      subst hf
      rw [hflag l hl]
      have hz := norm_edgeDisk L.length l τ
      set w : S1 := ⟨edgeDisk L.length l τ, mem_sphere_zero_iff_norm.2 hz⟩ with hw
      have hs1 : TopCat.diskBoundaryInclusion 2 s.1 = diskTwo (ψ w).toDisk := by
        have := congrArg Prod.fst hs
        simp only at this
        rw [this]
        change diskTwo (coneHomeomorph ψ _) = _
        rw [hcone _ hz]
      rw [← incl_sphTwo] at hs1
      have hs' : s = (sphTwo (ψ w), default) :=
        Prod.ext (incl_injective 2 hs1) (Subsingleton.elim _ _)
      have h1 : M.e (α s) = attCircle M.e α (ψ w) := by rw [hs']; rfl
      have hwc : w = circS ((l + τ) / L.length) := Subtype.ext (by
        rw [hw]; exact coe_edgeDisk _ _ _)
      rw [h1, hψ, hwc, circLift_circS (M.C.curve_add_one L hLne)]
      have := M.C.curve_eq hLne hlink hl hτ 0
      rw [Int.cast_zero, add_zero] at this
      rw [this]
      rfl)
    (fun z => ⟨fun h => absurd h (not_mem_range_incl_zero _), by
      rintro ⟨l, hl, h, -⟩
      rw [hatt l hl] at h
      cases h⟩)
    (fun f hf hfree hsrc τ hτ s hs => by
      exfalso
      obtain ⟨w, hw⟩ := exists_sphTwo s.1
      have hs' : s = (sphTwo w, default) := Prod.ext hw.symm (Subsingleton.elim _ _)
      have h1 : M.e (α s) ∈ range (M.C.curve L hLne) := by rw [hs']; exact hsub w
      obtain ⟨N, hN, x, hx, hxf⟩ := M.bd.cover f hf hfree
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h2 := M.C.curve_eq (M.bd.ne_nil N hN) (M.bd.link N hN) hk
        (flipParam_mem (b := N[k].2) hτ) 0
      rw [Int.cast_zero, add_zero] at h2
      obtain ⟨t, ht⟩ := h1
      have h3 : M.C.curve L hLne t = M.C.curve N (M.bd.ne_nil N hN)
          ((k + flipParam N[k].2 τ) / N.length) := by
        rw [ht, hs, h2, PolyComplex.opt, flipParam_flipParam, hxf]
      obtain ⟨rfl, -⟩ := M.bd.curve_eq_curve hL hN h3
      rw [G.src_eq_none_iff] at hsrc
      exact hsrc k hk (by rw [hatt k hk, hxf]))
  refine ⟨⟨G.toComplex, Ψ, hΨB, fun o => ?_, G.bdryTwo B1 hcyc ?_ ?_ hinj⟩⟩
  · cases o with
    | none => exact hn
    | some j => exact M.two j
  · intro f
    constructor
    · rintro ⟨l, hl, h⟩
      rw [hatt l hl, Option.some.injEq] at h
      exact ⟨L[l], List.getElem_mem _, h⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨k, hk, hatt k hk⟩
  · intro l hl
    rw [hatt l hl]
    simp

theorem surjective_circS : Surjective circS := fun z =>
  ⟨angleFrom 0 z, Subtype.ext (circ_angleFrom 0 (norm_coe_S1 z))⟩

/-- **Attaching a `2`-handle to a modelled space.** -/
theorem exists_model_two [T2Space X] [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 2 × TopCat.disk.{u} (2 - 2)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 2).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α) (hαB : ∀ s, α s ∈ B)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 2)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B) :
    Nonempty (Model Y B') := by
  classical
  have hrange : ∀ N : Model X B, range (attCircle N.e α) ⊆ N.C.freeBoundary := by
    rintro N _ ⟨w, rfl⟩; rw [← N.he]; exact ⟨_, hαB _, rfl⟩
  have hconn : ∀ N : Model X B, IsPreconnected (range (attCircle N.e α)) := by
    intro N
    rw [← surjective_circS.range_comp]
    exact isPreconnected_range ((continuous_attCircle _ _).comp continuous_circS)
  have key : ∀ N : Model X B, ∀ L (hL : L ∈ N.bd.cyc) (t : ℝ) (w₀ : S1),
      attCircle N.e α w₀ = N.C.curve L (N.bd.ne_nil L hL) t →
        ∀ w, attCircle N.e α w ∈ range (N.C.curve L (N.bd.ne_nil L hL)) := by
    intro N L hL t w₀ h w
    have : T2Space N.C.Space := N.e.symm.isEmbedding.t2Space
    exact N.bd.subset_range_curve (hconn N) (hrange N) hL (by rw [← h]; exact ⟨w₀, rfl⟩) ⟨w, rfl⟩
  have : T2Space M.C.Space := M.e.symm.isEmbedding.t2Space
  obtain ⟨L, hL, t, ht⟩ := M.bd.exists_curve_of_mem_freeBoundary (hrange M ⟨circS 0, rfl⟩)
  have hsub := key M L hL t _ ht
  by_cases hn : 2 ≤ L.length
  · exact exists_model_two_core B B' α χ j sq hαinj hχB hjB M hL hn hsub
  -- a cycle with one edge: subdivide it first
  have hLne := M.bd.ne_nil L hL
  have hlink := M.bd.link L hL
  obtain ⟨x, rfl⟩ : ∃ x, L = [x] := by
    match L, hLne, hn with
    | [x], _, _ => exact ⟨x, rfl⟩
    | _ :: _ :: _, _, hn => simp at hn
  have hx := M.bd.free [x] hL x (List.mem_singleton_self x)
  let D : M.C.SubdivData := ⟨x.1.1, x.1.2, hx.1, hx.2, 1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hD : (D.j₀, D.i) = x.1 := rfl
  let M' : Model X B :=
    { C := D.toComplex
      e := M.e.trans D.homeomorph
      he := by
        rw [show ⇑(M.e.trans D.homeomorph) = D.homeomorph ∘ M.e from rfl, image_comp, M.he,
          D.image_freeBoundary]
      two := fun j' => by
        change 2 ≤ D.e' j'
        unfold PolyComplex.SubdivData.e'
        split_ifs
        · have := M.two D.j₀; omega
        · exact M.two j'
      bd := D.bdry M.bd }
  have hL' : [x].flatMap D.subO ∈ M'.bd.cyc := List.mem_map_of_mem hL
  have hlen : ([x].flatMap D.subO).length = 2 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold PolyComplex.SubdivData.subO
    rw [ite_eq_left_of_eq_true _ _ (eq_true hD.symm)]
    split_ifs <;> rfl
  -- the attaching circle passes through the new vertex
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_range_subset (M.C.curve_add_one [x] hLne)
    (M.C.continuous_curve hLne hlink) (M.bd.curve_injOn hL) (continuous_attCircle M.e α)
    (injective_attCircle M.e α hαinj) (by rintro _ ⟨w, rfl⟩; exact hsub w)
  have hmid : attCircle M'.e α (ψ (circS (1 / 2))) = D.mid := by
    change D.homeomorph (attCircle M.e α _) = _
    rw [hψ, circLift_circS (M.C.curve_add_one [x] hLne)]
    have := M.C.curve_eq hLne hlink (k := 0) (by simp) (τ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ 0
    simp only [List.length_singleton, Nat.cast_zero, zero_add, Nat.cast_one, div_one,
      Int.cast_zero, add_zero, List.getElem_singleton] at this
    rw [this, PolyComplex.SubdivData.mid]
    congr 2
    rcases Bool.eq_false_or_eq_true x.2 with hb | hb
    · simp [PolyComplex.opt, hb, D]; norm_num
    · simp [PolyComplex.opt, hb, D]
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ [x].flatMap D.subO, D.toComplex.startPt y = D.mid := by
    have hm := D.map_startPt_subO x hx.1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hD.symm)] at hm
    have : D.mid ∈ (D.subO x).map D.toComplex.startPt := by rw [hm]; simp
    obtain ⟨y, hy, hy'⟩ := List.mem_map.1 this
    exact ⟨y, by simpa using hy, hy'⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hsub' := key M' _ hL' _ _ (hmid.trans (hy'.symm.trans (M'.bd.startPt_eq_curve hL' hk)))
  exact exists_model_two_core B B' α χ j sq hαinj hχB hjB M' hL' (by rw [hlen]) hsub'

end TopComb.Surface
