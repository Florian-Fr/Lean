module

public import TopComb.ColourfulDepth.Generic

/-!
# Perturbation of arbitrary colour classes

Containment in a finite hull is a closed condition. A small perturbation therefore
retains every non-containment. Varying the barycentric coordinates and the point
values produces a regular configuration whose classes have strictly positive
representations of zero. This permits boundary cases and coincident points.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Subdivisions Filter Topology
open scoped Classical

variable {d : ℕ}

/-- The origin has a positive convex representation in each colour class. -/
def Balanced (q : Data d) : Prop :=
  ∀ i, ∃ u, IsRep (rows q i) u 0 ∧ ∀ j, 0 < u j

theorem isClosed_hit : IsClosed {F : Row d | Hit F} := by
  let S := Set.Icc (0 : Idx d → ℝ) 1 ∩ {w | ∑ i, w i = (1:ℝ)}
  let W := ↥S
  have : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop) continuous_const))
  let U := {x : Row d × W | ∑ i, x.2.val i • x.1 i = 0}
  have hh : Continuous fun x : Row d × W => ∑ i, x.2.val i • x.1 i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply i).comp continuous_fst)
  have hc : IsClosed U := isClosed_eq hh continuous_const
  have he : {F : Row d | Hit F} = Prod.fst '' U := by
    ext F
    simp only [Set.mem_ofPred_eq, Hit, mem_convexHull_range_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hh : w ≤ 1 := fun i => (single_le_sum (f := w)
        (fun j _ => hw.nonneg j) (mem_univ i)).trans_eq hw.sum_eq
      exact ⟨(F, ⟨w, ⟨hw.nonneg, hh⟩, hw.sum_eq⟩), hw.sum_smul, rfl⟩
    rintro ⟨⟨F,w⟩, h, rfl⟩
    exact ⟨w.val, w.property.1.1, w.property.2, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem isOpen_subsystem (F : Points d) :
    IsOpen {q : Data d | edges (system (rows q)) ⊆ edges (system F)} := by
  let U (x : Tuple (d+1)) := {q : Data d | Hit (rainbow (rows q) x) → Hit (rainbow F x)}
  have hu (x) : IsOpen (U x) := by
    by_cases h : Hit (rainbow F x)
    · simp [U, h]
    have hc : Continuous fun q : Data d => rainbow (rows q) x := by
      unfold rainbow rows
      fun_prop
    have he : U x = (fun q : Data d => rainbow (rows q) x) ⁻¹' {p | Hit p}ᶜ := by
      ext q
      simp [U, h]
    exact he ▸ isClosed_hit.isOpen_compl.preimage hc
  rw [show {q : Data d | edges (system (rows q)) ⊆ edges (system F)} = ⋂ x, U x by
    ext q
    simp [Finset.subset_iff, U, system]]
  exact isOpen_iInter_of_finite hu

theorem balanced_centre {w : Weights d} (p : Data d) (hw : ∀ i j, 0 < w i j)
    (hs : ∀ i, ∑ j, w i j = 1) : Balanced (centre w p) := by
  intro i
  refine ⟨w i, ⟨fun j => (hw _ _).le, hs i, ?_⟩, hw i⟩
  simp only [rows, centre, smul_sub, sum_sub_distrib, ← sum_smul, hs i, one_smul]
  exact sub_self _

/-- It suffices to obtain the lower bound for configurations in general position. -/
theorem perturb (F : Points d) (h : ∀ i, Hit (F i)) :
    ∃ q : Data d, Regular q ∧ Balanced q ∧ edges (system (rows q)) ⊆ edges (system F) := by
  choose v hv using fun i => mem_convexHull_range_iff.mp (h i)
  let p : Data d := fun a => a.elim 0 (fun z => F z.1 z.2)
  let w (t : ℝ) (i j : Idx d) := (1-t) * v i j + t / (d+1 : ℝ)
  have he : rows (centre (w 0) p) = F := by
    funext i j
    have hh : mean (w 0) p i = 0 := by
      simpa [mean, w, rows, p] using (hv i).sum_smul
    simp [rows, centre, hh, p]
  let U := {q : Data d | edges (system (rows q)) ⊆ edges (system F)}
  have ho : IsOpen U := isOpen_subsystem F
  have hz : centre (w 0) p ∈ U := by simp [U, he]
  have hc : Continuous (fun t => centre (w t) p) :=
    centre_cont.comp (show Continuous (fun t => (w t,p)) by unfold w; fun_prop)
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), centre (w t) p ∈ U :=
    ((hc.tendsto 0).eventually (ho.eventually_mem hz)).filter_mono nhdsWithin_le_nhds
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hp, ht'⟩ := (hm.and hI).exists
  have hpos : 0 < t := hp
  have hwt (i j) : 0 < w t i j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) ((hv i).nonneg j))
      (by positivity)
  have hsum (i) : ∑ j, w t i j = 1 := by
    simp only [w, sum_add_distrib, ← mul_sum, (hv i).sum_eq, sum_const, card_univ,
      Idx, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hc' : Continuous (centre (w t)) :=
    centre_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hs⟩ := (dense_regular hwt).exists_mem_open (ho.preimage hc') ⟨p, ht⟩
  exact ⟨centre (w t) r, hr, balanced_centre r hwt hsum, hs⟩

end TopComb.ColourfulDepth
