module

public import TopComb.GCW.Subcomplex
public import TopComb.GCW.Adjunction

/-!
# Constructions of relative `G`-CW complexes

* **Attaching cells** (T. tom Dieck, *Transformation Groups*, II(1.10)): if `(A, D)` is a relative
  `G`-complex and `B` is obtained from `A` by attaching `n`-cells along maps into `A_{n-1}`, then
  `(B, D)` is a relative `G`-complex, with skeleta `A_q` for `q < n` and `A_q ∪ (B ∖ A)` for
  `q ≥ n` (`TopComb.RelGCWComplex.attachCells`).
* **A base point as a `0`-cell** (`TopComb.RelGCWComplex.ofPoint`): a relative `G`-complex over a
  closed `G`-fixed point is a `G`-complex, the point becoming a `0`-cell of type `G/G`.
* **Quotients** (II(1.11) and Exercise II.1.17.1): for a subcomplex `E` of a relative `G`-complex
  `(X, D)` containing `D`, the quotient `X/E` (`TopComb.Collapse`, the adjunction space collapsing
  `E` to a point, a `G`-space for locally compact `G`) is a relative `G`-complex over the point,
  with skeleta the images of the skeleta of `X` together with the point
  (`TopComb.RelGCWComplex.quotient`). For a `G`-complex `X` and a subcomplex `A`, `ofPoint` makes
  `X/A` a `G`-complex with skeleta `X_n/A_n`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v w

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

namespace RelGCWComplex

/-! ### Attaching cells -/

section AttachCells

variable {A D : Set X} (K : RelGCWComplex G A D) {B : Set X} {n : ℕ}
  (c : GCellAttachment.{u, v, w} G A B n)
  (hc : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → c.charMap j x ∈ K.skeletonLT n)

/-- The skeleta of `B`: `A_{m-1}` for `m ≤ n`, and `A_{m-1} ∪ (B ∖ A)` for `m > n`. -/
def attachCellsSkeletonLT (m : ℕ) : Set X :=
  if m ≤ n then K.skeletonLT m else K.skeletonLT m ∪ (B \ A)

theorem attachCellsSkeletonLT_of_le {m : ℕ} (h : m ≤ n) :
    K.attachCellsSkeletonLT (B := B) (n := n) m = K.skeletonLT m := by
  simp only [attachCellsSkeletonLT, h, ↓reduceIte]

theorem attachCellsSkeletonLT_of_lt {m : ℕ} (h : n < m) :
    K.attachCellsSkeletonLT (B := B) (n := n) m = K.skeletonLT m ∪ (B \ A) := by
  simp only [attachCellsSkeletonLT, not_le.2 h, ↓reduceIte]

include c in
theorem diff_smul_mem {g : G} {x : X} (hx : x ∈ B \ A) : g • x ∈ B \ A :=
  ⟨c.smul_mem hx.1, fun h ↦ hx.2 (c.smul_mem_base_iff.1 h)⟩

include K c hc in
/-- The closed cells of the attached cells lie in `A_{n-1} ∪ (B ∖ A)`. -/
theorem cellMap_mem_attach (j : c.ι) (p : G × CubeDisk n) :
    c.cellMap j p ∈ K.skeletonLT n ∪ (B \ A) := by
  rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
  · exact .inr ⟨c.cellMap_mem j p, (c.cellMap_mem_base_iff j p).not.2 hp.ne⟩
  · exact .inl (K.smul_mem_skeletonLT p.1 (hc j p.2 hp))

variable [ContinuousSMul G X]

/-- **tom Dieck II(1.10).** Attaching `n`-cells to a relative `G`-complex `(A, D)` along maps into
`A_{n-1}` gives a relative `G`-complex `(B, D)` with skeleta `attachCellsSkeletonLT`. -/
@[simps]
def attachCells : RelGCWComplex G B D where
  skeletonLT := K.attachCellsSkeletonLT (B := B) (n := n)
  skeletonLT_zero := by rw [attachCellsSkeletonLT_of_le K (Nat.zero_le n), K.skeletonLT_zero]
  isGCellAttachment m := by
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · rw [attachCellsSkeletonLT_of_le K hmn.le, attachCellsSkeletonLT_of_le K hmn]
      exact K.isGCellAttachment m
    · rw [attachCellsSkeletonLT_of_le K le_rfl, attachCellsSkeletonLT_of_lt K (Nat.lt_succ_self m)]
      have c' := c.restrictBase (K.skeletonLT_subset m) (fun g _ hx ↦ K.smul_mem_skeletonLT g hx) hc
      have hu := (K.cells m).union c' (by
        rintro x ⟨hx, hx' | hx'⟩
        · exact hx'
        · exact absurd (K.skeletonLT_subset _ hx) hx'.2)
      rw [← union_assoc, union_eq_left.2 (K.skeletonLT_subset_succ m)] at hu
      exact hu.isGCellAttachment
    · rw [attachCellsSkeletonLT_of_lt K hmn, attachCellsSkeletonLT_of_lt K (hmn.trans
        (Nat.lt_succ_self m))]
      let c₀ := K.cells m
      have hN : ∀ x ∈ B \ A, x ∉ K.skeletonLT (m + 1) := fun x hx h ↦ hx.2 (K.skeletonLT_subset _ h)
      exact GCellAttachment.isGCellAttachment
        { ι := c₀.ι
          isotropy := c₀.isotropy
          isClosed_isotropy := c₀.isClosed_isotropy
          charMap := c₀.charMap
          smul_charMap := c₀.smul_charMap
          subset := union_subset_union_left _ c₀.subset
          smul_mem_base := fun g x hx ↦ hx.elim (fun h ↦ .inl (c₀.smul_mem_base g x h))
            fun h ↦ .inr (diff_smul_mem c h)
          smul_charMap_mem := fun j g x ↦ .inl (c₀.smul_charMap_mem j g x)
          charMap_mem_base := fun j x hx ↦ .inl (c₀.charMap_mem_base j x hx)
          charMap_notMem_base := fun j x hx h ↦ h.elim (c₀.charMap_notMem_base j x hx)
            fun h' ↦ hN _ h' (c₀.charMap_mem j x)
          injective := c₀.injective
          exists_eq := fun y hy hy' ↦ by
            rcases hy with hy | hy
            · exact c₀.exists_eq y hy fun h ↦ hy' (.inl h)
            · exact absurd (.inr hy) hy'
          isClosed_of := fun S hS hSb hcell ↦ by
            have hA : IsClosed A := K.isClosed
            -- the trace on `A` is closed
            have hSA : IsClosed (S ∩ A) := by
              have h1 : S ∩ A = S ∩ K.skeletonLT (m + 1) := by
                ext x
                refine ⟨fun ⟨hxS, hxA⟩ ↦ ⟨hxS, ?_⟩, fun ⟨hxS, hx⟩ ↦ ⟨hxS, K.skeletonLT_subset _ hx⟩⟩
                rcases hS hxS with h | h
                exacts [h, absurd hxA h.2]
              rw [h1]
              refine c₀.isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
              · have h2 : S ∩ K.skeletonLT (m + 1) ∩ K.skeletonLT m =
                    S ∩ (K.skeletonLT m ∪ (B \ A)) ∩ A := by
                  ext x
                  constructor
                  · rintro ⟨⟨hxS, -⟩, hx⟩
                    exact ⟨⟨hxS, .inl hx⟩, K.skeletonLT_subset _ hx⟩
                  · rintro ⟨⟨hxS, hx | hx⟩, hxA⟩
                    · exact ⟨⟨hxS, K.skeletonLT_subset_succ m hx⟩, hx⟩
                    · exact absurd hxA hx.2
                rw [h2]
                exact hSb.inter hA
              · simpa [c₀.smul_charMap_mem] using hcell j
            refine c.isClosed_of S (hS.trans (union_subset ((K.skeletonLT_subset _).trans c.subset)
              sdiff_subset)) hSA fun j ↦ ?_
            have h3 : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} =
                {p | c.cellMap j p ∈ S ∩ (K.skeletonLT m ∪ (B \ A))} := by
              ext p
              refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
              rcases cellMap_mem_attach K c hc j p with h' | h'
              exacts [.inl (K.skeletonLT_mono hmn.le h'), .inr h']
            rw [h3]
            exact hSb.preimage (c.continuous_cellMap j) }
  isClosed_base := K.isClosed_base
  iUnion_skeletonLT := by
    refine Subset.antisymm (iUnion_subset fun m ↦ ?_) fun x hx ↦ ?_
    · by_cases hm : m ≤ n
      · rw [attachCellsSkeletonLT_of_le K hm]
        exact (K.skeletonLT_subset m).trans c.subset
      · rw [attachCellsSkeletonLT_of_lt K (not_le.1 hm)]
        exact union_subset ((K.skeletonLT_subset m).trans c.subset) sdiff_subset
    · refine mem_iUnion.2 ?_
      by_cases hxA : x ∈ A
      · obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset hxA)
        refine ⟨m + n + 1, ?_⟩
        rw [attachCellsSkeletonLT_of_lt K (by omega)]
        exact .inl (K.skeletonLT_mono (by omega) hm)
      · refine ⟨n + 1, ?_⟩
        rw [attachCellsSkeletonLT_of_lt K (Nat.lt_succ_self n)]
        exact .inr ⟨hx, hxA⟩
  isClosed_of_inter S hS hSm := by
    refine c.isClosed_of S hS ?_ fun j ↦ ?_
    · refine K.isClosed_of_inter _ inter_subset_right fun m ↦ ?_
      have hM := hSm (m + n + 1)
      rw [attachCellsSkeletonLT_of_lt K (by omega)] at hM
      have : S ∩ A ∩ K.skeletonLT m =
          S ∩ (K.skeletonLT (m + n + 1) ∪ (B \ A)) ∩ K.skeletonLT m := by
        ext x
        constructor
        · rintro ⟨⟨hxS, -⟩, hx⟩
          exact ⟨⟨hxS, .inl (K.skeletonLT_mono (by omega) hx)⟩, hx⟩
        · rintro ⟨⟨hxS, -⟩, hx⟩
          exact ⟨⟨hxS, K.skeletonLT_subset _ hx⟩, hx⟩
      rw [this]
      exact hM.inter (K.isClosed_skeletonLT m)
    · have hM := hSm (n + 1)
      rw [attachCellsSkeletonLT_of_lt K (Nat.lt_succ_self n)] at hM
      have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} =
          {p | c.cellMap j p ∈ S ∩ (K.skeletonLT (n + 1) ∪ (B \ A))} := by
        ext p
        refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
        rcases cellMap_mem_attach K c hc j p with h' | h'
        exacts [.inl (K.skeletonLT_subset_succ n h'), .inr h']
      rw [this]
      exact hM.preimage (c.continuous_cellMap j)

end AttachCells

/-! ### A base point as a `0`-cell -/

/-- A relative `G`-complex over a `G`-fixed point is a `G`-complex: the point becomes a `0`-cell
of type `G/G`, and the higher skeleta are unchanged. -/
@[simps]
def ofPoint {C : Set X} {x₀ : X} (K : RelGCWComplex G C {x₀}) (hfix : ∀ g : G, g • x₀ = x₀) :
    GCWComplex G C where
  skeletonLT m := if m = 0 then ∅ else K.skeletonLT m
  skeletonLT_zero := by simp
  isGCellAttachment m := by
    rcases m with _ | m
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hx₀ : IsClosed ({x₀} : Set X) := K.isClosed_base
      have c₁ := GCellAttachment.point.{u, v, 0} G x₀ hfix hx₀
      have c₂ := (K.cells 0).restrictBase (A' := ∅)
        (by rw [K.skeletonLT_zero]; exact empty_subset _)
        (fun _ _ h ↦ h.elim) fun _ x hx ↦ absurd hx (by rw [CubeDisk.norm_eq_zero x]; norm_num)
      have hu := c₁.union c₂ (by
        rintro x ⟨rfl, hx | hx⟩
        · exact hx
        · exact absurd (K.skeletonLT_zero.symm.subset (mem_singleton x)) hx.2)
      have : {x₀} ∪ (∅ ∪ (K.skeletonLT (0 + 1) \ K.skeletonLT 0)) = K.skeletonLT (0 + 1) := by
        rw [empty_union, K.skeletonLT_zero, union_sdiff_self, union_eq_right, singleton_subset_iff]
        exact K.skeletonLT_subset_succ 0 (K.skeletonLT_zero.symm.subset (mem_singleton _))
      rw [this] at hu
      exact hu.isGCellAttachment
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rcases m with _ | m
      · simpa using K.isGCellAttachment 1
      · exact K.isGCellAttachment (m + 1 + 1)
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := by
    refine Subset.antisymm (iUnion_subset fun m ↦ ?_) ?_
    · split_ifs
      exacts [empty_subset _, K.skeletonLT_subset m]
    · refine K.iUnion_skeletonLT.symm.subset.trans (iUnion_subset fun m ↦ ?_)
      refine (K.skeletonLT_mono (Nat.le_succ m)).trans ?_
      exact subset_iUnion_of_subset (m + 1) (by simp)
  isClosed_of_inter S hS hSm := K.isClosed_of_inter S hS fun m ↦ by
    rcases m with _ | m
    · have h1 := hSm 1
      simp only [one_ne_zero, ↓reduceIte] at h1
      have : S ∩ K.skeletonLT 0 = (S ∩ K.skeletonLT 1) ∩ {x₀} := by
        rw [K.skeletonLT_zero, inter_assoc, inter_eq_right.2 (singleton_subset_iff.2
          (K.skeletonLT_subset_succ 0 (K.skeletonLT_zero.symm.subset (mem_singleton _))))]
      rw [this]
      exact h1.inter K.isClosed_base
    · simpa using hSm (m + 1)

end RelGCWComplex

end TopComb
