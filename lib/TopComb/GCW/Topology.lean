module

public import TopComb.GCW.Basic
public import TopComb.GCW.CellAttachmentHausdorff

/-!
# Point-set topology of relative `G`-CW complexes

T. tom Dieck, *Transformation Groups*, II(1.6): for a relative `G`-complex `(C, D)`,

* (i) `C` is Hausdorff when `D` is (`TopComb.RelGCWComplex.t2Space`), for closed isotropy groups
  (part of the definition);
* (ii) the skeleta are closed (`TopComb.RelGCWComplex.isClosed_skeletonLT`, in `Basic`);
* (iii) a subset of `C` is closed when it meets `D` and each closed cell in a relatively closed set
  (`isClosed_iff_closedCell`);
* (iv) a compact subset of `C` lies in the union of `D` and finitely many open cells
  (`exists_finset_of_isCompact`).

For (i), open subsets of a skeleton are extended over the higher cells by iterated radial
thickening (`extend`, `extend_inter_skeletonLT`, `isClosed_diff_extend`, `disjoint_extend`). For
(iv), a set meeting each open cell in at most one point and missing `D` has only closed subsets,
so it is discrete and closed; in a compact set it is finite.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, u} G A B n)

/-- The preimage of a point of an open cell under its characteristic map is a coset of the
isotropy group times a point, hence closed. -/
theorem isClosed_cellMap_preimage_singleton [IsTopologicalGroup G] (j : c.ι) (g₀ : G)
    {z₀ : CubeDisk n} (hz₀ : ‖(z₀ : Fin n → ℝ)‖ < 1) :
    IsClosed {p : G × CubeDisk n | c.cellMap j p = c.cellMap j (g₀, z₀)} := by
  have : {p : G × CubeDisk n | c.cellMap j p = c.cellMap j (g₀, z₀)} =
      {p | p.2 = z₀} ∩ (fun p : G × CubeDisk n ↦ g₀⁻¹ * p.1) ⁻¹' (c.isotropy j : Set G) := by
    ext p
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
      · obtain ⟨-, h1, h2⟩ := c.injective hp hz₀ h
        refine ⟨h1, ?_⟩
        have := inv_mem h2
        simpa using this
      · refine absurd ((c.cellMap_mem_base_iff j p).2 hp) ?_
        rw [h, c.cellMap_mem_base_iff]
        exact hz₀.ne
    · have h2' : g₀⁻¹ * p.1 ∈ c.isotropy j := h2
      change p.1 • c.charMap j p.2 = g₀ • c.charMap j z₀
      rw [show p.2 = z₀ from h1]
      conv_rhs => rw [← c.smul_charMap j _ h2' z₀]
      rw [smul_smul, mul_inv_cancel_left]
  rw [this]
  exact (isClosed_eq continuous_snd continuous_const).inter
    ((c.isClosed_isotropy j).preimage (continuous_const.mul continuous_fst))

end GCellAttachment

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex G C D)

/-! ### (iii): closedness is tested on closed cells -/

/-- **tom Dieck II(1.6)(iii).** A subset of `C` is closed if (and only if) it meets `D` in a closed
set and each closed cell in a relatively closed set. -/
theorem isClosed_iff_closedCell [ContinuousSMul G X] {S : Set X} (hS : S ⊆ C) :
    IsClosed S ↔ IsClosed (S ∩ D) ∧
      ∀ n (j : K.cell n), IsClosed ((↑) ⁻¹' S : Set (K.closedCell n j)) := by
  refine ⟨fun h ↦ ⟨h.inter K.isClosed_base, fun n j ↦ h.preimage continuous_subtype_val⟩,
    fun ⟨hD, hcell⟩ ↦ K.isClosed_of_inter S hS fun k ↦ ?_⟩
  induction k with
  | zero => rwa [K.skeletonLT_zero]
  | succ k ih =>
    refine (K.cells k).isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
    · rwa [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset_succ k)]
    · have : {p : G × CubeDisk k | p.1 • (K.cells k).charMap j p.2 ∈ S ∩ K.skeletonLT (k + 1)} =
          (fun p ↦ (⟨(K.cells k).cellMap j p, p, rfl⟩ : K.closedCell k j)) ⁻¹'
            ((↑) ⁻¹' S) := by
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (K.cells k).smul_charMap_mem j p.1 p.2⟩⟩
      rw [this]
      exact (hcell k j).preimage (((K.cells k).continuous_cellMap j).subtype_mk fun p ↦ ⟨p, rfl⟩)

/-! ### (i): the Hausdorff property -/

section Hausdorff

/-- The radial thickening of `U ⊆ X_{m-1}` over the cells of dimension `m, m + 1, …, m + i - 1`. -/
def extendSeq (m : ℕ) (U : Set X) : ℕ → Set X
  | 0 => U
  | i + 1 => (K.cells (m + i)).thicken (extendSeq m U i)

/-- The thickening of `U ⊆ X_{m-1}` over all cells of dimension `≥ m`. -/
def extend (m : ℕ) (U : Set X) : Set X := ⋃ i, K.extendSeq m U i

variable {K}

theorem extendSeq_subset {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m) (i : ℕ) :
    K.extendSeq m U i ⊆ K.skeletonLT (m + i) := by
  induction i with
  | zero => exact hU
  | succ i ih => exact (K.cells (m + i)).thicken_subset ih

theorem extendSeq_succ_inter {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m) (i : ℕ) :
    K.extendSeq m U (i + 1) ∩ K.skeletonLT (m + i) = K.extendSeq m U i :=
  (K.cells (m + i)).thicken_inter_base (extendSeq_subset hU i)

theorem extendSeq_mono {m : ℕ} {U : Set X} : Monotone (K.extendSeq m U) :=
  monotone_nat_of_le_succ fun i ↦ (K.cells (m + i)).subset_thicken _

theorem extendSeq_inter_of_le {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m) {i l : ℕ}
    (h : i ≤ l) : K.extendSeq m U l ∩ K.skeletonLT (m + i) = K.extendSeq m U i := by
  induction l, h using Nat.le_induction with
  | base => exact inter_eq_left.2 (extendSeq_subset hU i)
  | succ l hil ih =>
    rw [← ih, ← extendSeq_succ_inter hU l, inter_assoc,
      inter_eq_right.2 (K.skeletonLT_mono (by omega))]

theorem extend_inter_skeletonLT {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m) (i : ℕ) :
    K.extend m U ∩ K.skeletonLT (m + i) = K.extendSeq m U i := by
  refine Subset.antisymm ?_ fun x hx ↦ ⟨mem_iUnion.2 ⟨i, hx⟩, extendSeq_subset hU i hx⟩
  rintro x ⟨hx, hxi⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hx
  rcases le_total l i with h | h
  · exact extendSeq_mono h hl
  · rw [← extendSeq_inter_of_le hU h]
    exact ⟨hl, hxi⟩

theorem extend_subset {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m) : K.extend m U ⊆ C :=
  iUnion_subset fun i ↦ (extendSeq_subset hU i).trans (K.skeletonLT_subset _)

theorem subset_extend (m : ℕ) (U : Set X) : U ⊆ K.extend m U :=
  subset_iUnion (K.extendSeq m U) 0

variable [ContinuousSMul G X]

theorem isClosed_diff_extendSeq {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m)
    (hUc : IsClosed (K.skeletonLT m \ U)) (i : ℕ) :
    IsClosed (K.skeletonLT (m + i) \ K.extendSeq m U i) := by
  induction i with
  | zero => exact hUc
  | succ i ih => exact (K.cells (m + i)).isClosed_diff_thicken (extendSeq_subset hU i) ih

/-- The thickening of a subset of `X_{m-1}` with closed complement there has closed complement
in `C`. -/
theorem isClosed_diff_extend {m : ℕ} {U : Set X} (hU : U ⊆ K.skeletonLT m)
    (hUc : IsClosed (K.skeletonLT m \ U)) : IsClosed (C \ K.extend m U) := by
  refine K.isClosed_of_inter _ sdiff_subset fun k ↦ ?_
  have hk : K.skeletonLT k ⊆ K.skeletonLT (m + k) := K.skeletonLT_mono (by omega)
  have : (C \ K.extend m U) ∩ K.skeletonLT k =
      (K.skeletonLT (m + k) \ K.extendSeq m U k) ∩ K.skeletonLT k := by
    rw [← extend_inter_skeletonLT hU k]
    ext x
    constructor
    · rintro ⟨⟨-, hxU⟩, hxk⟩
      exact ⟨⟨hk hxk, fun h ↦ hxU h.1⟩, hxk⟩
    · rintro ⟨⟨hxk', hxU⟩, hxk⟩
      exact ⟨⟨K.skeletonLT_subset _ hxk, fun h ↦ hxU ⟨h, hxk'⟩⟩, hxk⟩
  rw [this]
  exact (isClosed_diff_extendSeq hU hUc k).inter (K.isClosed_skeletonLT k)

omit [ContinuousSMul G X] in
theorem disjoint_extend {m : ℕ} {U V : Set X} (hU : U ⊆ K.skeletonLT m)
    (hV : V ⊆ K.skeletonLT m) (h : Disjoint U V) : Disjoint (K.extend m U) (K.extend m V) := by
  have hseq : ∀ i, Disjoint (K.extendSeq m U i) (K.extendSeq m V i) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      exact (K.cells (m + i)).disjoint_thicken (extendSeq_subset hU i) (extendSeq_subset hV i) ih
  rw [disjoint_left]
  intro x hxU hxV
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
  obtain ⟨l, hl⟩ := mem_iUnion.1 hxV
  exact disjoint_left.1 (hseq (max i l)) (extendSeq_mono (le_max_left i l) hi)
    (extendSeq_mono (le_max_right i l) hl)

variable (K)

/-- The skeleta of a relative `G`-complex with Hausdorff base are Hausdorff. -/
theorem t2Space_skeletonLT [IsTopologicalGroup G] [T2Space D] (n : ℕ) :
    T2Space (K.skeletonLT n) := by
  induction n with
  | zero => exact (Homeomorph.setCongr K.skeletonLT_zero).isEmbedding.t2Space
  | succ n ih => exact (K.cells n).t2Space (K.isClosed_skeletonLT n)

include K in
/-- **tom Dieck II(1.6)(i).** A relative `G`-complex with Hausdorff base is Hausdorff. -/
theorem t2Space [IsTopologicalGroup G] [T2Space D] : T2Space C := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset x.2)
  obtain ⟨l, hl⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset y.2)
  set m := max i l
  have hxm : (x : X) ∈ K.skeletonLT m := K.skeletonLT_mono (le_max_left i l) hi
  have hym : (y : X) ∈ K.skeletonLT m := K.skeletonLT_mono (le_max_right i l) hl
  have := K.t2Space_skeletonLT m
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation
    (show (⟨x, hxm⟩ : K.skeletonLT m) ≠ ⟨y, hym⟩ from fun h ↦ hxy (Subtype.ext
      (congrArg Subtype.val h :)))
  have himg : ∀ w : Set (K.skeletonLT m), IsOpen w →
      (↑) '' w ⊆ K.skeletonLT m ∧ IsClosed (K.skeletonLT m \ (↑) '' w) := by
    intro w hw
    refine ⟨by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_⟩
    have : K.skeletonLT m \ (↑) '' w = (↑) '' wᶜ := by
      ext z
      refine ⟨fun ⟨hz, hzw⟩ ↦ ⟨⟨z, hz⟩, fun h ↦ hzw ⟨_, h, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, fun ⟨a', ha', h⟩ ↦ ha (Subtype.ext h ▸ ha')⟩
    rw [this]
    exact (K.isClosed_skeletonLT m).isClosedMap_subtype_val _ hw.isClosed_compl
  obtain ⟨hu1, hu2⟩ := himg u hu
  obtain ⟨hv1, hv2⟩ := himg v hv
  have hU := isClosed_diff_extend hu1 hu2
  have hV := isClosed_diff_extend hv1 hv2
  refine ⟨(↑) ⁻¹' (C \ K.extend m ((↑) '' u))ᶜ, (↑) ⁻¹' (C \ K.extend m ((↑) '' v))ᶜ,
    hU.isOpen_compl.preimage continuous_subtype_val,
    hV.isOpen_compl.preimage continuous_subtype_val,
    fun h ↦ h.2 (subset_extend m _ ⟨_, hxu, rfl⟩),
    fun h ↦ h.2 (subset_extend m _ ⟨_, hyv, rfl⟩), ?_⟩
  rw [disjoint_left]
  intro z hzU hzV
  have h1 : (z : X) ∈ K.extend m ((↑) '' u) := by
    by_contra h
    exact hzU ⟨z.2, h⟩
  have h2 : (z : X) ∈ K.extend m ((↑) '' v) := by
    by_contra h
    exact hzV ⟨z.2, h⟩
  exact disjoint_left.1 (disjoint_extend hu1 hv1
    ((disjoint_image_iff Subtype.val_injective).2 huv)) h1 h2

end Hausdorff

/-! ### (iv): compact subsets meet finitely many cells -/

/-- **tom Dieck II(1.6)(iv).** A compact subset of a relative `G`-complex lies in the union of the
base with finitely many open cells. -/
theorem exists_finset_of_isCompact [ContinuousSMul G X] [IsTopologicalGroup G] {S : Set X}
    (hS : IsCompact S) (hSC : S ⊆ C) :
    ∃ I : Finset (Σ n, K.cell n), S ⊆ D ∪ ⋃ i ∈ I, K.openCell i.1 i.2 := by
  classical
  let J : Set (Σ n, K.cell n) := {i | (K.openCell i.1 i.2 ∩ S).Nonempty}
  choose pt hpt using fun i : J ↦ i.2
  have hpt_eq : ∀ (i : J) {k : ℕ} {j : K.cell k} {x : X}, x ∈ range pt →
      x ∈ K.openCell k j → pt i ∈ K.openCell k j → x = pt i := by
    rintro i k j _ ⟨i', rfl⟩ hx hi
    have h1 : i'.1 = ⟨k, j⟩ := by
      by_contra h
      exact disjoint_left.1 (K.disjoint_openCell h) (hpt i').1 hx
    have h2 : i.1 = ⟨k, j⟩ := by
      by_contra h
      exact disjoint_left.1 (K.disjoint_openCell h) (hpt i).1 hi
    rw [Subtype.ext (h1.trans h2.symm)]
  have hclosed : ∀ Q ⊆ range pt, IsClosed Q := by
    intro Q hQ
    refine K.isClosed_of_inter Q (hQ.trans (range_subset_iff.2 fun i ↦ hSC (hpt i).2))
      fun k ↦ ?_
    induction k with
    | zero =>
      convert isClosed_empty
      rw [K.skeletonLT_zero, eq_empty_iff_forall_notMem]
      rintro x ⟨hxQ, hxD⟩
      obtain ⟨i, rfl⟩ := hQ hxQ
      exact disjoint_left.1 (K.disjoint_openCell_base _ _) (hpt i).1 hxD
    | succ k ih =>
      refine (K.cells k).isClosed_of _ inter_subset_right
        (by rwa [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset_succ k)]) fun j ↦ ?_
      have hpre : {p : G × CubeDisk k | p.1 • (K.cells k).charMap j p.2 ∈ Q ∩ K.skeletonLT (k + 1)}
          = {p | (K.cells k).cellMap j p ∈ Q ∩ K.skeletonLT k} ∪
            {p | (K.cells k).cellMap j p ∈ Q ∩ K.openCell k j} := by
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
        refine ⟨fun ⟨h1, _⟩ ↦ ?_, ?_⟩
        · rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
          · exact .inr ⟨h1, (K.cells k).smul_charMap_mem_openCell j p.1 hp⟩
          · exact .inl ⟨h1, (K.cells k).charMap_mem_base j p.2 hp |>
              (K.cells k).smul_mem_base p.1 _⟩
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;>
            exact ⟨h1, (K.cells k).smul_charMap_mem j p.1 p.2⟩
      rw [hpre]
      refine (ih.preimage ((K.cells k).continuous_cellMap j)).union ?_
      by_cases hx : (Q ∩ K.openCell k j).Nonempty
      · obtain ⟨x, hxQ, hxc⟩ := hx
        obtain ⟨g₀, z₀, hz₀, rfl⟩ := hxc
        convert (K.cells k).isClosed_cellMap_preimage_singleton j g₀ hz₀ using 1
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨i, hi⟩ := hQ hxQ
          rw [hpt_eq i (hQ h1) h2 (hi ▸ (K.cells k).smul_charMap_mem_openCell j g₀ hz₀)]
          exact hi
        · change p.1 • _ = g₀ • _ at h
          rw [show (K.cells k).cellMap j p = g₀ • (K.cells k).charMap j z₀ from h]
          exact ⟨hxQ, (K.cells k).smul_charMap_mem_openCell j g₀ hz₀⟩
      · have : {p : G × CubeDisk k | (K.cells k).cellMap j p ∈ Q ∩ K.openCell k j} = ∅ :=
          eq_empty_iff_forall_notMem.2 fun p hp ↦ hx ⟨_, hp⟩
        rw [this]
        exact isClosed_empty
  have hPc : IsCompact (range pt) :=
    hS.of_isClosed_subset (hclosed _ Subset.rfl) (range_subset_iff.2 fun i ↦ (hpt i).2)
  have : CompactSpace (range pt) := isCompact_iff_compactSpace.1 hPc
  have : DiscreteTopology (range pt) := by
    refine discreteTopology_iff_forall_isClosed.2 fun T ↦ ?_
    have : T = (↑) ⁻¹' ((↑) '' T : Set X) := (Subtype.val_injective.preimage_image T).symm
    rw [this]
    exact (hclosed _ (by rintro _ ⟨t, -, rfl⟩; exact t.2)).preimage continuous_subtype_val
  have : Finite (range pt) := finite_of_compact_of_discrete
  have hinj : Function.Injective pt := by
    intro i i' h
    by_contra hne
    have h1 : i.1 ≠ i'.1 := fun h' ↦ hne (Subtype.ext h')
    have h2 : pt i ∈ K.openCell i'.1.1 i'.1.2 := by
      rw [h]
      exact (hpt i').1
    exact disjoint_left.1 (K.disjoint_openCell h1) (hpt i).1 h2
  have : Finite J := Finite.of_injective (rangeFactorization pt)
    fun i i' h ↦ hinj (congrArg Subtype.val h)
  have hJ : J.Finite := toFinite J
  refine ⟨hJ.toFinset, fun x hx ↦ ?_⟩
  rcases K.mem_iff.1 (hSC hx) with h | ⟨n, j, hj⟩
  · exact .inl h
  · exact .inr (mem_biUnion (x := (⟨n, j⟩ : Σ n, K.cell n)) (hJ.mem_toFinset.2 ⟨x, hj, hx⟩) hj)

end RelGCWComplex

end TopComb
