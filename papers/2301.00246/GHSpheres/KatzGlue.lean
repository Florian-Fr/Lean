module

public import GHSpheres.KatzBase
public import GHSpheres.KatzFiber
public import GHSpheres.KatzFrame

@[expose] public section

/-!
# Patching the four-coordinate obstruction

A point of the barycentric zero set can have several tetrahedral supports.
The coordinates coming from any one support are continuous throughout the
open set where that support is present. On intersections they agree because
the four cap sums differ only by a permutation.
-/

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Rips
open scoped Topology Pointwise
open Classical

variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r)

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- A labeling of the four vertices of a tetrahedron about zero in the finite set `A`. -/
def Marked (A : Finset E) (v : Fin 4 → E) : Prop :=
  Function.Injective v ∧ Base A (Finset.univ.image v)

variable {A B : Finset E} {v : Fin 4 → E}

theorem Marked.mem (h : Marked A v) (i : Fin 4) : v i ∈ A :=
  h.2.sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem Marked.mono (h : Marked A v) (hab : A ⊆ B) : Marked B v :=
  ⟨h.1, h.2.sub.trans hab, h.2.card, h.2.zero⟩

theorem Marked.neg {x : fiber hr h0} (h : Marked (supp hr h0 x) v) :
    Marked (supp hr h0 (flip hr h0 x)) (-v) := by
  have hinj : Function.Injective (-v) := fun _ _ e => h.1 (neg_injective e)
  refine ⟨hinj, Finset.image_subset_iff.mpr ?_, ?_, ?_⟩
  · intro i _
    rw [supp_flip, Pi.neg_apply, neg_neg]
    exact h.mem i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · have he : Set.range (-v) = -Set.range v := by
      change Set.range ((fun x => -x) ∘ v) = _
      rw [Set.range_comp, Set.image_neg_eq_neg]
    have hz : (0 : E) ∈ convexHull ℝ (Set.range v) := by simpa using h.2.zero
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, he, convexHull_neg]
    simpa using (Set.neg_mem_neg.mpr hz)

theorem exists_marked (h : Small A) (hz : (0 : E) ∈ convexHull ℝ (A : Set E)) :
    ∃ v, Marked A v := by
  obtain ⟨T, hsub, ht, hzero⟩ := exists_tetra h.unit h.half hz
  let e := (Finset.equivFinOfCardEq ht).symm
  let v := fun i => (e i).val
  have hv : Finset.univ.image v = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
    · intro hx
      exact Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  refine ⟨v, Subtype.val_injective.comp e.injective, ?_⟩
  rw [hv]
  exact ⟨hsub, ht, hzero⟩

/-- The local frame maps of Remark 5.7 give a coindex obstruction as soon as
they are nondegenerate and agree up to a permutation on overlaps. -/
theorem no_coindex_of_charts (hr' : r < Real.arccos (-cutoff))
    (hind : ∀ (x : fiber hr h0) v, Marked (supp hr h0 x) v →
      AffineIndependent ℝ (fun i => part hr h0 (v i) x))
    (hπ : ∀ (x : fiber hr h0) v w, Marked (supp hr h0 x) v → Marked (supp hr h0 x) w →
        ∃ e : Equiv.Perm (Fin 4), ∀ i, part hr h0 (v (e i)) x = part hr h0 (w i) x) :
    ¬ CoindexGE (action (whole 2) hr h0) 7 := by
  have hex (x : fiber hr h0) : ∃ v, Marked (supp hr h0 x) v :=
    exists_marked ⟨supp_unit hr h0 x, supp_dot hr h0 x hr'⟩ (supp_zero hr h0 x)
  choose V hv using hex
  let F := fun (v : Fin 4 → E) (x : fiber hr h0) => frame (fun i => part hr h0 (v i) x)
  let G := fun x => F (V x) x
  have agree (x : fiber hr h0) v (h : Marked (supp hr h0 x) v) : F v x = G x := by
    obtain ⟨e, he⟩ := hπ x v (V x) h (hv x)
    exact (frame_perm _ e).symm.trans (congrArg frame (funext he))
  have cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hf : Continuous (F (V x)) :=
      continuous_frame.comp (continuous_pi fun i => (part hr h0 (V x i)).continuous)
    apply hf.continuousAt.congr
    filter_upwards [(isOpen_subsupp hr h0 (supp hr h0 x)).mem_nhds (Set.mem_ofPred.mpr
      (Finset.Subset.refl _ : supp hr h0 x ⊆ supp hr h0 x))] with y hy
    exact agree y (V x) ((hv x).mono hy)
  refine no_coindex_of_fiber hr h0 ⟨G, cont⟩ ?_
    (fun x => frame_ne_zero _ (hind x _ (hv x)))
  intro x
  refine (agree _ _ (Marked.neg hr h0 (hv x))).symm.trans ?_
  unfold F
  simp only [Pi.neg_apply, part_flip]
  exact frame_neg _

end GHSpheres.Katz
