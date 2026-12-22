module

public import GHSpheres.KatzCharts
public import GHSpheres.Remark57

public section

/-!
# Continuous canonical labeling near a marked tetrahedron

For Remark 5.7 of arXiv:2301.00246, every tetrahedron compatible with an ordered
reference tetrahedron inherits its labeling. The condition excluding the other
three labels is open, which gives continuity by openness of the quotient map.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped RealInnerProductSpace Classical

variable {q : ℝ} (hq : q < cutoff) (z : Ordered q)

include hq in
theorem points_small (x : Unordered q) : Small (points x) := by
  obtain ⟨v, rfl⟩ := forget_surjective x
  rw [points_forget]
  exact v.property.small hq

include hq in
theorem Compatible.small {x y : Unordered q} (h : Compatible x y) :
    Small (points x ∪ points y) := by
  obtain ⟨xu, xd⟩ := points_small hq x
  obtain ⟨yu, yd⟩ := points_small hq y
  constructor
  · exact fun a ha => (mem_union.mp ha).elim (xu a) (yu a)
  intro a ha b hb
  rcases mem_union.mp ha with hx | hy <;> rcases mem_union.mp hb with hx' | hy'
  · exact xd a hx b hx'
  · exact (neg_lt_neg hq).trans (h a hx b hy')
  · exact (neg_lt_neg hq).trans (h.symm a hy b hx')
  · exact yd a hy b hy'

private def aligned : Set (Ordered q) :=
  {v | ∀ i j, i ≠ j → ⟪z.val i, v.val j⟫ < cutoff}

private theorem open_aligned : IsOpen (aligned z) := by
  simp only [aligned, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_const.inner ((continuous_apply j).comp continuous_subtype_val))
    continuous_const

include hq in
private theorem exists_label (x : {x : Unordered q // Compatible x (forget z)}) :
    ∃ v : Ordered q, forget v = x.val ∧ (∀ i, Close (z.val i) (v.val i)) ∧ v ∈ aligned z := by
  obtain ⟨w, hw⟩ := forget_surjective x.val
  let A := points (forget w) ∪ points (forget z)
  have h : Small A := Compatible.small hq (hw.symm ▸ x.property)
  have mark (a : Ordered q) (ha : points (forget a) ⊆ A) : Marked A a.val := by
    rw [points_forget] at ha
    exact Marked.mono ⟨a.property.injective hq, a.property.base hq⟩ ha
  have hz := mark z subset_union_right
  have hv := mark w subset_union_left
  obtain ⟨e, he⟩ := hz.align hv h
  refine ⟨reorder e.symm w, ((forget_eq _ _).mpr ⟨e.symm, rfl⟩).symm.trans hw, ?_, ?_⟩
  · intro i
    simpa only [reorder, Function.comp_apply, Equiv.apply_symm_apply] using he (e.symm i)
  intro i j hij
  apply lt_of_not_ge
  intro hclose
  obtain ⟨c, hc⟩ := hz.labels h
  have hh := hc _ (hv.mem (e.symm j))
  apply hij
  have eq := (hh i).mpr hclose
  exact eq.symm.trans (((hh _).mpr (he _)).trans (e.apply_symm_apply j))

private theorem label_unique {u v : Ordered q} (hu : ∀ i, Close (z.val i) (u.val i))
    (hv : v ∈ aligned z) (he : forget u = forget v) : u = v := by
  obtain ⟨e, he⟩ := (forget_eq _ _).mp he
  apply Subtype.ext
  funext i
  have hi : e i = i := by
    by_contra hne
    have hj := hv (e i) i hne
    rw [he] at hj
    exact (hu (e i)).not_gt hj
  rw [he, Function.comp_apply, hi]

/-- Choose the unique ordering that matches the four reference vertices. -/
def labeling : C({x : Unordered q // Compatible x (forget z)}, Ordered q) where
  toFun x := (exists_label hq z x).choose
  continuous_toFun := by
    apply continuous_def.mpr
    intro U hU
    have he : (fun x => (exists_label hq z x).choose) ⁻¹' U =
        Subtype.val ⁻¹' (forget '' (U ∩ aligned z)) := by
      ext x
      obtain ⟨hf, hc, ha⟩ := (exists_label hq z x).choose_spec
      constructor
      · exact fun hx => ⟨_, ⟨hx, ha⟩, hf⟩
      · rintro ⟨v, ⟨hv, hv'⟩, he⟩
        change (exists_label hq z x).choose ∈ U
        rw [label_unique z hc hv' (hf.trans he.symm)]
        exact hv
    rw [he]
    exact (isOpenMap_forget _ (hU.inter (open_aligned z))).preimage continuous_subtype_val

theorem labeling_forget (x : {x : Unordered q // Compatible x (forget z)}) :
    forget (labeling hq z x) = x.val :=
  (exists_label hq z x).choose_spec.1

theorem labeling_close (x : {x : Unordered q // Compatible x (forget z)}) (i : Fin 4) :
    Close (z.val i) ((labeling hq z x).val i) :=
  (exists_label hq z x).choose_spec.2.1 i

end GHSpheres.Katz
