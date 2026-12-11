module

public import TopComb.PLMfd.SpherePathConnected

@[expose] public section

/-!
# Embedded PL arcs in a PL sphere off a set of codimension two (lemma (C′))

**Main result** (`TopComb.IsPLSphere.joinedArc_diff`). Let `S` be a PL `n`-sphere, `n ≥ 4`, and
`B` with `DimLE B (n - 2)`. Then any two distinct points of `S ∖ B` are joined by an *injective*
PL path in `S ∖ B` (`TopComb.SpherePath.JoinedArc`). This is the form of lemma (C) needed for the
vertex sectors of `PushOffStmt 1`, whose cones must be embedded.

**Proof.** The facet walk of `TopComb.SpherePath.joinedPL_frontier`, with the intermediate points
chosen in general position: every new point avoids the affine spans of at most three earlier
points (`Gen4`: every `≤ 4` of the points are affinely independent). A polygon through such
points is injective, since two non-adjacent edges span four independent points and two adjacent
edges three (`TopComb.SpherePath.polygon_arc`). The ridges have dimension `n - 1 > 2`, which is
where `n ≥ 4` is used.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb

namespace SpherePath

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Concatenation -/

/-- The concatenation of two paths on `[0,1]`. -/
def concat (γ γ' : ℝ → V) : ℝ → V := fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem concat_zero (γ γ' : ℝ → V) : concat γ γ' 0 = γ 0 := by simp [concat]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem concat_one (γ γ' : ℝ → V) : concat γ γ' 1 = γ' 1 := by
  simp only [concat]; norm_num

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem concat_mem {γ γ' : ℝ → V} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, concat γ γ' t = γ s) ∨ ∃ s ∈ Icc (0 : ℝ) 1, concat γ γ' t = γ' s := by
  simp only [concat]
  split_ifs with h
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

theorem concat_pl {γ γ' : ℝ → V} (hpl : TauCeti.IsPiecewiseAffineOn γ (Icc 0 1))
    (hpl' : TauCeti.IsPiecewiseAffineOn γ' (Icc 0 1)) (hj : γ 1 = γ' 0) :
    TauCeti.IsPiecewiseAffineOn (concat γ γ') (Icc 0 1) := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hpl
  obtain ⟨n', C', A', hC', hcov', heq'⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hpl'
  let φ₁ : ℝ →ᴬ[ℝ] ℝ := lineCAM 0 2
  let φ₂ : ℝ →ᴬ[ℝ] ℝ := lineCAM (-1) 1
  have hφ₁ : ∀ t, φ₁ t = 2 * t := fun t => by
    simp only [φ₁, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  have hφ₂ : ∀ t, φ₂ t = 2 * t - 1 := fun t => by
    simp only [φ₂, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  let g : ℝ →ᴬ[ℝ] ℝ := lineCAM (-(1 / 2)) (1 / 2)
  have hg : ∀ t, g t = t - 1 / 2 := fun t => by
    simp only [g, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  let L : Set ℝ := {t | g t ≤ 0}
  let R : Set ℝ := {t | (-g) t ≤ 0}
  have hL : TauCeti.IsConvexPolyhedron L := TauCeti.isConvexPolyhedron_setOf_le g
  have hR : TauCeti.IsConvexPolyhedron R := TauCeti.isConvexPolyhedron_setOf_le (-g)
  have hmemL : ∀ t, t ∈ L ↔ t ≤ 1 / 2 := fun t => by
    simp only [L, mem_ofPred_eq, hg]; constructor <;> intro h <;> linarith
  have hmemR : ∀ t, t ∈ R ↔ 1 / 2 ≤ t := fun t => by
    simp only [R, mem_ofPred_eq, ContinuousAffineMap.neg_apply, hg]
    constructor <;> intro h <;> linarith
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n ⊕ Fin n')
    (C := Sum.elim (fun k => L ∩ φ₁ ⁻¹' C k) (fun k => R ∩ φ₂ ⁻¹' C' k))
    (A := Sum.elim (fun k => (A k).comp φ₁) (fun k => (A' k).comp φ₂))
    (fun k => ?_) (fun t ht => ?_) (fun k t ht => ?_)
  · rcases k with k | k
    exacts [hL.inter ((hC k).preimage φ₁), hR.inter ((hC' k).preimage φ₂)]
  · by_cases h2 : t ≤ 1 / 2
    · have hmem : φ₁ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₁]; exact ⟨by linarith [ht.1], by linarith⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hmem)
      exact mem_iUnion.2 ⟨.inl k, (hmemL t).2 h2, hk⟩
    · have hmem : φ₂ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₂]; exact ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov' hmem)
      exact mem_iUnion.2 ⟨.inr k, (hmemR t).2 (by linarith), hk⟩
  · obtain ⟨ht, hk⟩ := ht
    rcases k with k | k
    · obtain ⟨htL, htC⟩ := hk
      have h2 := (hmemL t).1 htL
      have hmem : φ₁ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₁]; exact ⟨by linarith [ht.1], by linarith⟩
      simp only [concat, h2, ↓reduceIte, Sum.elim_inl, ContinuousAffineMap.comp_apply]
      rw [← heq k ⟨hmem, htC⟩, hφ₁]
    · obtain ⟨htR, htC⟩ := hk
      have h2 := (hmemR t).1 htR
      have hmem : φ₂ t ∈ Icc (0 : ℝ) 1 := by
        rw [hφ₂]; exact ⟨by linarith, by linarith [ht.2]⟩
      simp only [Sum.elim_inr, ContinuousAffineMap.comp_apply]
      rw [← heq' k ⟨hmem, htC⟩, hφ₂]
      by_cases h3 : t ≤ 1 / 2
      · have : t = 1 / 2 := le_antisymm h3 h2
        simp only [concat, this]
        norm_num
        rw [hj]
      · simp only [concat, h3, ↓reduceIte]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Concatenating two injective paths that meet only at the junction gives an injective path. -/
theorem concat_injOn {γ γ' : ℝ → V} (hγ : InjOn γ (Icc 0 1)) (hγ' : InjOn γ' (Icc 0 1))
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ' t → s = 1 ∧ t = 0) :
    InjOn (concat γ γ') (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  simp only [concat] at h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht h2 =>
    ⟨by linarith [ht.1], by linarith⟩
  have hmem' : ∀ t ∈ Icc (0 : ℝ) 1, ¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht h2 =>
    ⟨by linarith, by linarith [ht.2]⟩
  split_ifs at h with h1 h2 h2
  · have := hγ (hmem t₁ ht₁ h1) (hmem t₂ ht₂ h2) h; linarith
  · have := (hmeet _ (hmem t₁ ht₁ h1) _ (hmem' t₂ ht₂ h2) h).2; exact absurd h2 (by linarith)
  · have := (hmeet _ (hmem t₂ ht₂ h2) _ (hmem' t₁ ht₁ h1) h.symm).2; exact absurd h1 (by linarith)
  · have := hγ' (hmem' t₁ ht₁ h1) (hmem' t₂ ht₂ h2) h; linarith

/-! ### Segments of points in general position -/

theorem segment_subset_line (a b : V) :
    segment ℝ a b ⊆ (affineSpan ℝ ({a, b} : Set V) : Set V) := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, -, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

/-- If `x ∈ [c, d]` and `x ≠ c`, then `d` is on the line through `c` and `x`. -/
theorem mem_line_of_mem_segment {c d x : V} (hx : x ∈ segment ℝ c d) (hxc : x ≠ c) :
    d ∈ affineSpan ℝ ({c, x} : Set V) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, -, rfl⟩ := hx
  have ht : t ≠ 0 := by rintro rfl; exact hxc (AffineMap.lineMap_apply_zero (k := ℝ) c d)
  have : d = AffineMap.lineMap c (AffineMap.lineMap c d t) t⁻¹ := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_vsub_left, smul_smul, inv_mul_cancel₀ ht,
      one_smul, vsub_vadd]
  have key := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t⁻¹ c (AffineMap.lineMap c d t)
  rwa [← this] at key

/-- Two segments spanned by four affinely independent points are disjoint. -/
theorem segment_disjoint_of_indep {a b c d : V} (h : AffineIndepOn ℝ id ({a, b, c, d} : Set V))
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) {x : V}
    (hx : x ∈ segment ℝ a b) (hx' : x ∈ segment ℝ c d) : False := by
  have hab : affineSpan ℝ ({a, b} : Set V) ≤ affineSpan ℝ ({a, b, c, d} \ {d} : Set V) :=
    affineSpan_mono ℝ fun z hz => by
      rcases hz with rfl | rfl
      · exact ⟨by simp, by simpa using hda.symm⟩
      · exact ⟨by simp, by simpa using hdb.symm⟩
  by_cases hxc : x = c
  · subst hxc
    apply h.notMem_affineSpan_sdiff (i := x) (by simp)
    rw [image_id]
    refine affineSpan_mono ℝ (fun z hz => ?_) (segment_subset_line a b hx)
    rcases hz with rfl | rfl
    · exact ⟨by simp, by simpa using hca.symm⟩
    · exact ⟨by simp, by simpa using hcb.symm⟩
  · have hd := mem_line_of_mem_segment hx' hxc
    apply h.notMem_affineSpan_sdiff (i := d) (by simp)
    rw [image_id]
    refine (affineSpan_le.2 fun z hz => ?_) hd
    rcases hz with rfl | rfl
    · exact subset_affineSpan ℝ _ ⟨by simp, by simpa using hcd⟩
    · exact hab (segment_subset_line a b hx)

/-- Two adjacent segments spanned by three affinely independent points meet only at the common
endpoint. -/
theorem eq_of_mem_segment_of_indep {a b c : V} (h : AffineIndepOn ℝ id ({a, b, c} : Set V))
    (hca : c ≠ a) (hcb : c ≠ b) {x : V} (hx : x ∈ segment ℝ a b) (hx' : x ∈ segment ℝ b c) :
    x = b := by
  by_contra hxb
  have hc := mem_line_of_mem_segment hx' hxb
  apply h.notMem_affineSpan_sdiff (i := c) (by simp)
  rw [image_id]
  refine (affineSpan_le.2 fun z hz => ?_) hc
  have hab : affineSpan ℝ ({a, b} : Set V) ≤ affineSpan ℝ ({a, b, c} \ {c} : Set V) :=
    affineSpan_mono ℝ fun z hz => by
      rcases hz with rfl | rfl
      · exact ⟨by simp, by simpa using hca.symm⟩
      · exact ⟨by simp, by simpa using hcb.symm⟩
  rcases hz with rfl | rfl
  · exact hab (right_mem_affineSpan_pair ℝ _ _)
  · exact hab (segment_subset_line a b hx)

/-! ### General position of a finite set of points -/

/-- Every at most four of the points of `S` are affinely independent. -/
def Gen4 (S : Set V) : Prop := ∀ s ⊆ S, s.ncard ≤ 4 → AffineIndepOn ℝ id s

theorem gen4_pair (x y : V) : Gen4 ({x, y} : Set V) := fun _ hs _ =>
  (affineIndepOn_pair ℝ x y).mono hs

theorem Gen4.mono {S T : Set V} (h : Gen4 T) (hST : S ⊆ T) : Gen4 S := fun s hs =>
  h s (hs.trans hST)

/-- Adding a point outside the spans of all at most three earlier points keeps `Gen4`. -/
theorem Gen4.insert {S : Set V} (h : Gen4 S) (hfin : S.Finite) {q : V}
    (hq : ∀ s ⊆ S, s.ncard ≤ 3 → q ∉ affineSpan ℝ s) : Gen4 (insert q S) := by
  intro s hs hcard
  by_cases hqs : q ∈ s
  · have hs' : s \ {q} ⊆ S := fun z hz => (hs hz.1).resolve_left hz.2
    have hcard' : (s \ {q}).ncard ≤ 3 := by
      have := ncard_sdiff_singleton_add_one hqs ((hfin.insert q).subset hs)
      omega
    have hind := h _ hs' (by omega)
    have := hind.id_insert (hq _ hs' hcard')
    rwa [insert_sdiff_singleton, insert_eq_of_mem hqs] at this
  · exact h s (fun z hz => (hs hz).resolve_left fun h => hqs (h ▸ hz)) hcard

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem ncard_three_le (a b c : V) : ({a, b, c} : Set V).ncard ≤ 3 := by
  refine (ncard_insert_le _ _).trans ?_
  have := ncard_insert_le b ({c} : Set V)
  rw [ncard_singleton] at this
  omega

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem ncard_four_le (a b c d : V) : ({a, b, c, d} : Set V).ncard ≤ 4 := by
  refine (ncard_insert_le _ _).trans ?_
  have := ncard_three_le b c d
  omega

/-- The subspaces spanned by at most three points of a finite set. -/
def spans3 (S : Set V) : Set (AffineSubspace ℝ V) :=
  (fun s => affineSpan ℝ s) '' {s | s ⊆ S ∧ s.ncard ≤ 3}

theorem spans3_finite {S : Set V} (hS : S.Finite) : (spans3 S).Finite :=
  (hS.finite_subsets.subset fun _ (hs : _ ∈ {s : Set V | s ⊆ S ∧ s.ncard ≤ 3}) => hs.1).image _

theorem finrank_le_of_mem_spans3 [FiniteDimensional ℝ V] {S : Set V} (hS : S.Finite)
    {Q : AffineSubspace ℝ V} (hQ : Q ∈ spans3 S) : finrank ℝ Q.direction ≤ 2 := by
  classical
  obtain ⟨s, ⟨hsS, hs3⟩, rfl⟩ := hQ
  have hsf : s.Finite := hS.subset hsS
  rw [direction_affineSpan]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [vectorSpan_empty, finrank_bot]; omega
  have hc := finrank_vectorSpan_image_finset_le ℝ id hsf.toFinset
    (n := hsf.toFinset.card - 1) (by
      have := (Set.Finite.toFinset_nonempty hsf).2 hne
      have := this.card_pos
      omega)
  rw [show (hsf.toFinset.image id : Finset V) = hsf.toFinset from Finset.image_id,
    Set.Finite.coe_toFinset] at hc
  have : hsf.toFinset.card = s.ncard := (ncard_eq_toFinset_card s hsf).symm
  omega

/-! ### Polygons -/

/-- `a` and `b` are joined by an injective PL path `[0,1] → T`. -/
def JoinedArc (T : Set V) (a b : V) : Prop :=
  ∃ γ : ℝ → V, TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = a ∧
    γ 1 = b ∧ MapsTo γ (Icc 0 1) T

theorem lineMap_injective {p q : V} (hpq : p ≠ q) :
    Function.Injective (AffineMap.lineMap p q : ℝ → V) := by
  intro s t h
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_right_cancel_iff] at h
  have h2 : (s - t) • (q -ᵥ p) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h2 with h1 | h1
  · linarith
  · exact absurd (vsub_eq_zero_iff_eq.1 h1).symm hpq

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Consecutive entries of a list without duplicates are distinct. -/
theorem zip_tail_ne : ∀ (l : List V) (x : V), (x :: l).Nodup → ∀ ab ∈ (x :: l).zip l, ab.1 ≠ ab.2
  | [], _, _, ab, hab => by simp at hab
  | y :: l, x, hnd, ab, hab => by
    simp only [List.zip_cons_cons, List.mem_cons] at hab
    rcases hab with rfl | hab
    · intro h
      simp only at h
      exact (List.nodup_cons.1 hnd).1 (List.mem_cons.2 (Or.inl h))
    · exact zip_tail_ne l y (List.nodup_cons.1 hnd).2 ab hab

/-- **Polygons in general position are arcs.** -/
theorem polygon_arc {T S : Set V} (hS : Gen4 S) :
    ∀ (rest : List V) (p q : V), (∀ x ∈ p :: q :: rest, x ∈ S) → (p :: q :: rest).Nodup →
      (∀ ab ∈ (p :: q :: rest).zip (q :: rest), segment ℝ ab.1 ab.2 ⊆ T) →
      ∃ γ : ℝ → V, TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧
        γ 1 = (q :: rest).getLast (List.cons_ne_nil _ _) ∧ MapsTo γ (Icc 0 1) T ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ ab ∈ (p :: q :: rest).zip (q :: rest), γ t ∈ segment ℝ ab.1 ab.2 := by
  intro rest
  induction rest with
  | nil =>
    intro p q _ hnd hseg
    have hpq : p ≠ q := by simpa using hnd
    have hs : segment ℝ p q ⊆ T := hseg (p, q) (by simp)
    refine ⟨lineCAM p q, TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _,
      fun s _ t _ h => lineMap_injective hpq h, by simp [lineCAM_apply],
      by simp [lineCAM_apply], fun t ht => hs ?_, fun t ht => ⟨(p, q), by simp, ?_⟩⟩
    all_goals rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
  | cons r rest ih =>
    intro p q hmem hnd hseg
    obtain ⟨γ', hpl', hinj', h0', h1', hT', himg'⟩ := ih q r (fun x hx => hmem x (by simp_all))
      (List.nodup_cons.1 hnd).2 (fun ab hab => hseg ab (by simp_all))
    have hpq : p ≠ q := by
      have := (List.nodup_cons.1 hnd).1; simp_all
    have hs : segment ℝ p q ⊆ T := hseg (p, q) (by simp)
    have hpS : p ∈ S := hmem p (by simp)
    have hqS : q ∈ S := hmem q (by simp)
    refine ⟨concat (lineCAM p q) γ', concat_pl
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _) hpl' (by simp [lineCAM_apply, h0']),
      concat_injOn (fun s _ t _ h => lineMap_injective hpq h) hinj' ?_, by
        simp [concat_zero, lineCAM_apply], by simpa [concat_one] using h1', fun t ht => ?_,
      fun t ht => ?_⟩
    · -- the first segment meets the rest only at `q`
      intro s hs' t ht h
      obtain ⟨ab, hab, hx⟩ := himg' t ht
      have hxpq : lineCAM p q s ∈ segment ℝ p q := by
        rw [segment_eq_image_lineMap]; exact ⟨s, hs', rfl⟩
      rw [← h] at hx
      have hxq : lineCAM p q s = q := by
        simp only [List.zip_cons_cons, List.mem_cons] at hab
        rcases hab with rfl | hab
        · -- adjacent segment `[q, r]`
          have hnd' := hnd
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
          exact eq_of_mem_segment_of_indep (a := p) (b := q) (c := r) (hS _ (by
              intro z hz; rcases hz with rfl | rfl | rfl
              · exact hpS
              · exact hqS
              · exact hmem _ (by simp)) (ncard_three_le p q r |>.trans (by norm_num)))
            (Ne.symm hnd'.1.2.1) (Ne.symm hnd'.2.1.1) hxpq hx
        · -- a later segment
          exfalso
          have hab1 : ab.1 ∈ r :: rest := List.of_mem_zip hab |>.1
          have hab2 : ab.2 ∈ rest := List.of_mem_zip hab |>.2
          have hnd' := hnd
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
          have hne1p : ab.1 ≠ p := fun h => by
            rcases List.mem_cons.1 hab1 with h1 | h1
            · exact hnd'.1.2.1 (h ▸ h1 ▸ rfl)
            · exact hnd'.1.2.2 (h ▸ h1)
          have hne1q : ab.1 ≠ q := fun h => by
            rcases List.mem_cons.1 hab1 with h1 | h1
            · exact hnd'.2.1.1 (h ▸ h1 ▸ rfl)
            · exact hnd'.2.1.2 (h ▸ h1)
          have hne2p : ab.2 ≠ p := fun h => hnd'.1.2.2 (h ▸ hab2)
          have hne2q : ab.2 ≠ q := fun h => hnd'.2.1.2 (h ▸ hab2)
          have hne12 : ab.1 ≠ ab.2 := by
            -- consecutive entries of a nodup list are distinct
            exact zip_tail_ne rest r (List.nodup_cons.2 hnd'.2.2) ab hab
          exact segment_disjoint_of_indep (hS _ (by
              intro z hz; rcases hz with rfl | rfl | rfl | rfl
              · exact hpS
              · exact hqS
              · exact hmem _ (by simp [hab1])
              · exact hmem _ (by simp [hab2])) (ncard_four_le _ _ _ _))
            hne1p hne1q hne2p hne2q hne12 hxpq hx
      refine ⟨?_, ?_⟩
      · have h1 : AffineMap.lineMap p q s = AffineMap.lineMap p q (1 : ℝ) := by
          rw [AffineMap.lineMap_apply_one]; exact hxq
        exact lineMap_injective hpq h1
      · rw [hxq, ← h0'] at h
        exact hinj' ht ⟨le_rfl, zero_le_one⟩ h.symm
    · rcases concat_mem (γ := lineCAM p q) (γ' := γ') ht with ⟨s, hs', h⟩ | ⟨s, hs', h⟩
      · rw [h]; apply hs; rw [segment_eq_image_lineMap]; exact ⟨s, hs', rfl⟩
      · rw [h]; exact hT' hs'
    · rcases concat_mem (γ := lineCAM p q) (γ' := γ') ht with ⟨s, hs', h⟩ | ⟨s, hs', h⟩
      · refine ⟨(p, q), by simp, ?_⟩
        rw [h, segment_eq_image_lineMap]; exact ⟨s, hs', rfl⟩
      · obtain ⟨ab, hab, hx⟩ := himg' s hs'
        exact ⟨ab, List.mem_cons_of_mem _ hab, h ▸ hx⟩

/-! ### The generic walk on the boundary of the cube -/

variable {N : ℕ}

/-- `exists_generic_face` for a finite set of subspaces. -/
theorem exists_generic_face_set (J : Finset (Fin N)) (b : Fin N → ℝ)
    (hb : ∀ j ∈ J, b j = 0 ∨ b j = 1) {𝓠 : Set (AffineSubspace ℝ (Fin N → ℝ))} (h𝓠 : 𝓠.Finite)
    (hdim : ∀ Q ∈ 𝓠, finrank ℝ Q.direction + J.card < N) :
    ∃ c : Fin N → ℝ, c ∈ unitCube N ∧ (∀ j ∈ J, c j = b j) ∧ ∀ Q ∈ 𝓠, c ∉ Q := by
  set F := h𝓠.toFinset
  obtain ⟨c, hc, hcJ, hcQ⟩ := exists_generic_face J b hb (fun k => (F.equivFin.symm k).1)
    (fun k => hdim _ ((Set.Finite.mem_toFinset h𝓠).1 (F.equivFin.symm k).2))
  refine ⟨c, hc, hcJ, fun Q hQ hcQ' => hcQ (F.equivFin ⟨Q, (Set.Finite.mem_toFinset h𝓠).2 hQ⟩) ?_⟩
  simpa using hcQ'

theorem ne_of_avoid {P : Set (Fin N → ℝ)} {c p : Fin N → ℝ}
    (h : ∀ s ⊆ P, s.ncard ≤ 3 → c ∉ affineSpan ℝ s) (hp : p ∈ P) : c ≠ p := fun hcp =>
  h {p} (singleton_subset_iff.2 hp) (by rw [ncard_singleton]; norm_num)
    (hcp ▸ mem_affineSpan ℝ (mem_singleton c))

theorem avoid_of_spans3 {P : Set (Fin N → ℝ)} {c : Fin N → ℝ} (h : ∀ Q ∈ spans3 P, c ∉ Q) :
    ∀ s ⊆ P, s.ncard ≤ 3 → c ∉ affineSpan ℝ s := fun s hs h3 => h _ ⟨s, ⟨hs, h3⟩, rfl⟩

variable {n : ℕ} {Q : Fin n → AffineSubspace ℝ (Fin N → ℝ)} {B : Set (Fin N → ℝ)}

/-- A generic point of a facet for the walk. -/
theorem choose_facet (hN : 4 ≤ N) (hQ : ∀ k, finrank ℝ (Q k).direction + 3 ≤ N) {i : Fin N}
    {b : ℝ} (hb : b = 0 ∨ b = 1) {P : Set (Fin N → ℝ)} (hP : P.Finite) (z₁ z₂ : Fin N → ℝ) :
    ∃ a ∈ facet i b, (∀ k, a ∉ Q k ⊔ affineSpan ℝ {z₁}) ∧ (∀ k, a ∉ Q k ⊔ affineSpan ℝ {z₂}) ∧
      ∀ s ⊆ P, s.ncard ≤ 3 → a ∉ affineSpan ℝ s := by
  set 𝓠 := range (fun k => Q k ⊔ affineSpan ℝ {z₁}) ∪ range (fun k => Q k ⊔ affineSpan ℝ {z₂}) ∪
    spans3 P
  have h𝓠 : 𝓠.Finite := ((finite_range _).union (finite_range _)).union (spans3_finite hP)
  obtain ⟨a, ha, haJ, haQ⟩ := exists_generic_face_set {i} (fun _ => b) (by simpa using hb) h𝓠
    (by
      rintro Q' ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hQ')
      · have := finrank_sup_affineSpan_singleton_le (Q k) z₁
        have := hQ k
        rw [Finset.card_singleton]; dsimp only; omega
      · have := finrank_sup_affineSpan_singleton_le (Q k) z₂
        have := hQ k
        rw [Finset.card_singleton]; dsimp only; omega
      · have := finrank_le_of_mem_spans3 hP hQ'
        rw [Finset.card_singleton]; omega)
  exact ⟨a, ⟨ha, haJ i (Finset.mem_singleton_self i)⟩,
    fun k h => haQ _ (Or.inl (Or.inl ⟨k, rfl⟩)) h, fun k h => haQ _ (Or.inl (Or.inr ⟨k, rfl⟩)) h,
    avoid_of_spans3 fun Q' hQ' => haQ Q' (Or.inr hQ')⟩

/-- A generic point of a ridge for the walk. -/
theorem choose_ridge (hN : 5 ≤ N) (hQ : ∀ k, finrank ℝ (Q k).direction + 3 ≤ N)
    (hBQ : B ⊆ ⋃ k, (Q k : Set (Fin N → ℝ))) {i j : Fin N} (hij : i ≠ j) {b b' : ℝ}
    (hb : b = 0 ∨ b = 1) (hb' : b' = 0 ∨ b' = 1) {P : Set (Fin N → ℝ)} (hP : P.Finite) :
    ∃ c, c ∈ facet i b ∧ c ∈ facet j b' ∧ c ∉ B ∧ ∀ s ⊆ P, s.ncard ≤ 3 → c ∉ affineSpan ℝ s := by
  classical
  set 𝓠 := range Q ∪ spans3 P
  have h𝓠 : 𝓠.Finite := (finite_range _).union (spans3_finite hP)
  obtain ⟨c, hc, hcJ, hcQ⟩ := exists_generic_face_set {i, j} (fun l => if l = i then b else b')
    (by
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa using hb
      · rw [Finset.mem_singleton.1 hl]; simp only [hij.symm, ↓reduceIte]; exact hb')
    h𝓠 (by
      rw [Finset.card_pair hij]
      rintro Q' (⟨k, rfl⟩ | hQ')
      · have := hQ k; omega
      · have := finrank_le_of_mem_spans3 hP hQ'; omega)
  refine ⟨c, ⟨hc, by simpa using hcJ i (by simp)⟩, ⟨hc, by simpa [hij.symm] using hcJ j (by simp)⟩,
    fun hcB => ?_, avoid_of_spans3 fun Q' hQ' => hcQ Q' (Or.inr hQ')⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hBQ hcB)
  exact hcQ _ (Or.inl ⟨k, rfl⟩) hk

/-- One edge of the walk: inside a facet, from a point off `B` to a generic point. -/
theorem segment_step (hBQ : B ⊆ ⋃ k, (Q k : Set (Fin N → ℝ))) {i : Fin N} {b : ℝ}
    (hb : b = 0 ∨ b = 1) {z a : Fin N → ℝ} (hz : z ∈ facet i b) (ha : a ∈ facet i b) (hzB : z ∉ B)
    (haQ : ∀ k, a ∉ Q k ⊔ affineSpan ℝ {z}) :
    segment ℝ z a ⊆ frontier (unitCube N) \ B := fun p hp =>
  ⟨facet_subset_frontier hb ((convex_facet i b).segment_subset hz ha hp), fun hpB => by
    by_cases hpz : p = z
    · exact hzB (hpz ▸ hpB)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hBQ hpB)
      exact segment_disjoint (haQ k) p hp hpz hk⟩

theorem gen4_insert' {P : Set (Fin N → ℝ)} (h : Gen4 P) (hP : P.Finite) {c : Fin N → ℝ}
    (hc : ∀ s ⊆ P, s.ncard ≤ 3 → c ∉ affineSpan ℝ s) : Gen4 (insert c P) :=
  h.insert hP hc

/-- **The generic walk.** For `N ≥ 5`, two distinct points of `∂[0,1]^N` off a set covered by
affine subspaces of dimension `≤ N - 3` are joined by an arc in `∂[0,1]^N` off that set. -/
theorem joinedArc_frontier (hN : 5 ≤ N) (hQ : ∀ k, finrank ℝ (Q k).direction + 3 ≤ N)
    (hBQ : B ⊆ ⋃ k, (Q k : Set (Fin N → ℝ))) {x y : Fin N → ℝ}
    (hx : x ∈ frontier (unitCube N)) (hy : y ∈ frontier (unitCube N)) (hxB : x ∉ B)
    (hyB : y ∉ B) (hxy : x ≠ y) : JoinedArc (frontier (unitCube N) \ B) x y := by
  classical
  have hN4 : 4 ≤ N := by omega
  have hon : ∀ z ∈ frontier (unitCube N), ∃ i, ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ z ∈ facet i b := by
    intro z hz
    rw [frontier_unitCube] at hz
    obtain ⟨hz, i, hi⟩ := hz
    rcases hi with h | h
    · exact ⟨i, 0, Or.inl rfl, hz, h⟩
    · exact ⟨i, 1, Or.inr rfl, hz, h⟩
  have hfinP : ∀ (P : Set (Fin N → ℝ)) (c : Fin N → ℝ), P.Finite → (insert c P).Finite :=
    fun P c h => h.insert c
  set T := frontier (unitCube N) \ B
  have hsymm : ∀ {z a : Fin N → ℝ}, segment ℝ z a ⊆ T → segment ℝ a z ⊆ T := fun h =>
    (segment_symm ℝ _ _).subset.trans h
  obtain ⟨i, b, hb, hxi⟩ := hon x hx
  obtain ⟨j, b', hb', hyj⟩ := hon y hy
  have hP0 : ({x, y} : Set (Fin N → ℝ)).Finite := (finite_singleton y).insert x
  have hG0 := gen4_pair x y
  -- a polygon through a list of points of a `Gen4` set is an arc
  have finish : ∀ (S : Set (Fin N → ℝ)) (l : List (Fin N → ℝ)) (p q : Fin N → ℝ), Gen4 S →
      (∀ z ∈ p :: q :: l, z ∈ S) → (p :: q :: l).Nodup →
      (∀ ab ∈ (p :: q :: l).zip (q :: l), segment ℝ ab.1 ab.2 ⊆ T) →
      (q :: l).getLast (List.cons_ne_nil _ _) = y → p = x → JoinedArc T x y := by
    intro S l p q hS hmem hnd hseg hlast hp
    obtain ⟨γ, h1, h2, h3, h4, h5, -⟩ := polygon_arc hS l p q hmem hnd hseg
    exact ⟨γ, h1, h2, hp ▸ h3, hlast ▸ h4, h5⟩
  by_cases hij : i = j
  · subst hij
    by_cases hbb : b = b'
    · -- same facet: `x → a → y`
      subst hbb
      obtain ⟨a, haF, haQ₁, haQ₂, haP⟩ := choose_facet hN4 hQ (i := i) hb hP0 x y
      have hax := ne_of_avoid haP (by simp : x ∈ ({x, y} : Set _))
      have hay := ne_of_avoid haP (by simp : y ∈ ({x, y} : Set _))
      refine finish _ [y] x a (gen4_insert' hG0 hP0 haP) (by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp) (by
        (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true];
          and_intros <;> first | assumption | exact Ne.symm (by assumption))) (by
        intro ab hab
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hab
        rcases hab with rfl | rfl
        · exact segment_step hBQ hb hxi haF hxB haQ₁
        · exact hsymm (segment_step hBQ hb hyj haF hyB haQ₂)) rfl rfl
    · -- opposite facets: through a third facet `l`
      obtain ⟨l, hl⟩ : ∃ l : Fin N, l ≠ i := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; simp [Fin.ext_iff] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
      have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 := Or.inl rfl
      obtain ⟨c₁, hc₁i, hc₁l, hc₁B, hc₁P⟩ := choose_ridge hN hQ hBQ hl.symm hb h0 hP0
      have hP1 := hfinP _ c₁ hP0
      obtain ⟨c₂, hc₂l, hc₂i, hc₂B, hc₂P⟩ := choose_ridge hN hQ hBQ hl h0 hb' hP1
      have hP2 := hfinP _ c₂ hP1
      obtain ⟨a₁, ha₁F, ha₁Q₁, ha₁Q₂, ha₁P⟩ := choose_facet hN4 hQ (i := i) hb hP2 x c₁
      have hP3 := hfinP _ a₁ hP2
      obtain ⟨a₂, ha₂F, ha₂Q₁, ha₂Q₂, ha₂P⟩ := choose_facet hN4 hQ h0 (i := l) hP3 c₁ c₂
      have hP4 := hfinP _ a₂ hP3
      obtain ⟨a₃, ha₃F, ha₃Q₁, ha₃Q₂, ha₃P⟩ := choose_facet hN4 hQ (i := i) hb' hP4 c₂ y
      have hG := gen4_insert' (gen4_insert' (gen4_insert' (gen4_insert' (gen4_insert' hG0 hP0
        hc₁P) hP1 hc₂P) hP2 ha₁P) hP3 ha₂P) hP4 ha₃P
      -- distinctness
      have d1 := ne_of_avoid hc₁P (by simp : x ∈ ({x, y} : Set _))
      have d2 := ne_of_avoid hc₁P (by simp : y ∈ ({x, y} : Set _))
      have d3 := ne_of_avoid hc₂P (by simp : x ∈ insert c₁ ({x, y} : Set _))
      have d4 := ne_of_avoid hc₂P (by simp : y ∈ insert c₁ ({x, y} : Set _))
      have d5 := ne_of_avoid hc₂P (by simp : c₁ ∈ insert c₁ ({x, y} : Set _))
      have d6 := ne_of_avoid ha₁P (by simp : x ∈ insert c₂ (insert c₁ ({x, y} : Set _)))
      have d7 := ne_of_avoid ha₁P (by simp : y ∈ insert c₂ (insert c₁ ({x, y} : Set _)))
      have d8 := ne_of_avoid ha₁P (by simp : c₁ ∈ insert c₂ (insert c₁ ({x, y} : Set _)))
      have d9 := ne_of_avoid ha₁P (by simp : c₂ ∈ insert c₂ (insert c₁ ({x, y} : Set _)))
      have e1 := ne_of_avoid ha₂P (by simp : x ∈ insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _))))
      have e2 := ne_of_avoid ha₂P (by simp : y ∈ insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _))))
      have e3 := ne_of_avoid ha₂P (by simp : c₁ ∈ insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _))))
      have e4 := ne_of_avoid ha₂P (by simp : c₂ ∈ insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _))))
      have e5 := ne_of_avoid ha₂P (by simp : a₁ ∈ insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _))))
      have f1 := ne_of_avoid ha₃P
        (by simp : x ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      have f2 := ne_of_avoid ha₃P
        (by simp : y ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      have f3 := ne_of_avoid ha₃P
        (by simp : c₁ ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      have f4 := ne_of_avoid ha₃P
        (by simp : c₂ ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      have f5 := ne_of_avoid ha₃P
        (by simp : a₁ ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      have f6 := ne_of_avoid ha₃P
        (by simp : a₂ ∈ insert a₂ (insert a₁ (insert c₂ (insert c₁ ({x, y} : Set _)))))
      refine finish _ [c₁, a₂, c₂, a₃, y] x a₁ hG (by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (by
        (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true];
          and_intros <;> first | assumption | exact Ne.symm (by assumption))) (by
        intro ab hab
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl | rfl | rfl
        · exact segment_step hBQ hb hxi ha₁F hxB ha₁Q₁
        · exact hsymm (segment_step hBQ hb hc₁i ha₁F hc₁B ha₁Q₂)
        · exact segment_step hBQ h0 hc₁l ha₂F hc₁B ha₂Q₁
        · exact hsymm (segment_step hBQ h0 hc₂l ha₂F hc₂B ha₂Q₂)
        · exact segment_step hBQ hb' hc₂i ha₃F hc₂B ha₃Q₁
        · exact hsymm (segment_step hBQ hb' hyj ha₃F hyB ha₃Q₂)) rfl rfl
  · -- adjacent facets: `x → a₁ → c → a₂ → y`
    obtain ⟨c, hci, hcj, hcB, hcP⟩ := choose_ridge hN hQ hBQ hij hb hb' hP0
    have hP1 := hfinP _ c hP0
    obtain ⟨a₁, ha₁F, ha₁Q₁, ha₁Q₂, ha₁P⟩ := choose_facet hN4 hQ (i := i) hb hP1 x c
    have hP2 := hfinP _ a₁ hP1
    obtain ⟨a₂, ha₂F, ha₂Q₁, ha₂Q₂, ha₂P⟩ := choose_facet hN4 hQ hb' (i := j) hP2 c y
    have hG := gen4_insert' (gen4_insert' (gen4_insert' hG0 hP0 hcP) hP1 ha₁P) hP2 ha₂P
    have d1 := ne_of_avoid hcP (by simp : x ∈ ({x, y} : Set _))
    have d2 := ne_of_avoid hcP (by simp : y ∈ ({x, y} : Set _))
    have d3 := ne_of_avoid ha₁P (by simp : x ∈ insert c ({x, y} : Set _))
    have d4 := ne_of_avoid ha₁P (by simp : y ∈ insert c ({x, y} : Set _))
    have d5 := ne_of_avoid ha₁P (by simp : c ∈ insert c ({x, y} : Set _))
    have d6 := ne_of_avoid ha₂P (by simp : x ∈ insert a₁ (insert c ({x, y} : Set _)))
    have d7 := ne_of_avoid ha₂P (by simp : y ∈ insert a₁ (insert c ({x, y} : Set _)))
    have d8 := ne_of_avoid ha₂P (by simp : c ∈ insert a₁ (insert c ({x, y} : Set _)))
    have d9 := ne_of_avoid ha₂P (by simp : a₁ ∈ insert a₁ (insert c ({x, y} : Set _)))
    refine finish _ [c, a₂, y] x a₁ hG (by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) (by
      (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true];
          and_intros <;> first | assumption | exact Ne.symm (by assumption))) (by
      intro ab hab
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl
      · exact segment_step hBQ hb hxi ha₁F hxB ha₁Q₁
      · exact hsymm (segment_step hBQ hb hci ha₁F hcB ha₁Q₂)
      · exact segment_step hBQ hb' hcj ha₂F hcB ha₂Q₁
      · exact hsymm (segment_step hBQ hb' hyj ha₂F hyB ha₂Q₂)) rfl rfl

end SpherePath

open SpherePath in
/-- **Lemma (C′).** In a PL `n`-sphere, `n ≥ 4`, two distinct points off a set of dimension
`≤ n - 2` are joined by an injective PL path off that set. -/
theorem IsPLSphere.joinedArc_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {S B : Set E} (hS : IsPLSphere n S) (hn : 4 ≤ n)
    (hB : DimLE B ((n : ℤ) - 2)) {p q : E} (hp : p ∈ S \ B) (hq : q ∈ S \ B) (hpq : p ≠ q) :
    JoinedArc (S \ B) p q := by
  set X := frontier (unitCube (n + 1))
  obtain ⟨e⟩ := hS
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hXc : IsCompact X := (isCompact_unitCube _).of_isClosed_subset isClosed_frontier
    (isCompact_unitCube _).isClosed.frontier_subset
  have hfX : MapsTo f X S := fun x hx => by rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hgS : MapsTo g S X := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact (e.toHomeomorph.symm ⟨y, hy⟩).2
  have hfg : ∀ y ∈ S, f (g y) = y := fun y hy => by
    rw [hge ⟨y, hy⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]; simp
  have hgf : ∀ x ∈ X, g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge ⟨_, (e.toHomeomorph ⟨x, hx⟩).2⟩]; simp
  have hSc : IsCompact S := by
    have hsurj : f '' X = S := by
      refine Subset.antisymm (image_subset_iff.2 hfX) fun y hy => ⟨g y, hgS hy, hfg y hy⟩
    exact hsurj ▸ hXc.image_of_continuousOn hf.continuousOn
  have hgpa : TauCeti.IsPiecewiseAffineOn g S :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hSc
  have hginj : InjOn g S := fun y hy y' hy' h => by
    rw [← hfg y hy, ← hfg y' hy', h]
  obtain ⟨m, Q, hBQ, hQ⟩ := dimLE_image hgpa inter_subset_left
    (hB.mono inter_subset_right le_rfl)
  have hQ3 : ∀ k, finrank ℝ (Q k).direction + 3 ≤ n + 1 := fun k => by have := hQ k; omega
  have hoff : ∀ y ∈ S \ B, g y ∉ g '' (S ∩ B) := by
    rintro y hy ⟨z, hz, hzy⟩
    exact hy.2 (hginj hz.1 hy.1 hzy ▸ hz.2)
  obtain ⟨γ, hγ, hγinj, hγ0, hγ1, hγT⟩ := joinedArc_frontier (by omega) hQ3 hBQ (hgS hp.1)
    (hgS hq.1) (hoff p hp) (hoff q hq) (fun h => hpq (hginj hp.1 hq.1 h))
  have hγX : MapsTo γ (Icc 0 1) X := fun t ht => (hγT ht).1
  refine ⟨f ∘ γ, (hf.comp hγ.isPLOn hγX).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    isCompact_Icc, fun s hs t ht h => hγinj hs ht ?_, by simp [hγ0, hfg p hp.1],
    by simp [hγ1, hfg q hq.1], fun t ht => ?_⟩
  · have := congrArg g h
    simp only [Function.comp_apply] at this
    rwa [hgf _ (hγX hs), hgf _ (hγX ht)] at this
  refine ⟨hfX (hγX ht), fun hB' => (hγT ht).2 ?_⟩
  exact ⟨f (γ t), ⟨hfX (hγX ht), hB'⟩, hgf _ (hγX ht)⟩

end TopComb
