module

public import GHSpheres.KatzBox
public import GHSpheres.KatzLabel
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Common neighborhoods of compatible tetrahedra

For Remark 5.7 of arXiv:2301.00246, label a compatible family of tetrahedra
by reference to one member. Any common neighbor admits the same labelling
continuously. Replacing its vertices column by column with vertices of the
reference member contracts the whole space of common neighbors.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {q : ℝ}

private theorem box_of_label {α : Type*} [Fintype α] (hb : q < cutoff) (z : Ordered q)
    (f : α → Ordered q) (a₀ : α) (hz : forget (f a₀) = forget z)
    (hc : ∀ a b, Compatible (forget (f a)) (forget (f b)))
    (hl : ∀ a i, Close (z.val i) ((f a).val i)) :
    Box q (fun a => (f a).val) := by
  have hd (a b : α) := (compatible_forget _ _).mp (hc a b)
  let A := univ.image (fun p : α × Fin 4 => (f p.1).val p.2)
  have hm (a : α) (i : Fin 4) : (f a).val i ∈ A :=
    mem_image.mpr ⟨(a, i), mem_univ _, rfl⟩
  have hsub : univ.image z.val ⊆ A := by
    rw [← points_forget, ← hz, points_forget]
    exact image_subset_iff.mpr fun i _ => hm a₀ i
  have hs : Small A := by
    constructor
    · intro v hv
      obtain ⟨p, -, rfl⟩ := mem_image.mp hv
      exact (f p.1).property.1 _
    intro v hv w hw
    obtain ⟨p, -, rfl⟩ := mem_image.mp hv
    obtain ⟨r, -, rfl⟩ := mem_image.mp hw
    exact (neg_lt_neg hb).trans (hd _ _ _ _)
  have hz' := z.property.base hb
  have hT : Base A (univ.image z.val) := ⟨hsub, hz'.card, hz'.zero⟩
  refine ⟨fun a => (f a).property, hd, fun a b i => ?_⟩
  exact close_trans pack hs hT _ _ _ (hm a i) (hsub (mem_image_of_mem _ (mem_univ i)))
    (hm b i) (hl a i).symm (hl b i)

private abbrev Common (S : Finset (Unordered q)) :=
  {x : Unordered q // ∀ y ∈ S, Compatible x y}

private def row {S : Finset (Unordered q)} : Option S → C(Common S, Unordered q)
  | none => ⟨Subtype.val, continuous_subtype_val⟩
  | some y => ContinuousMap.const _ y.val

private theorem rows_compatible {S : Finset (Unordered q)}
    (hc : ∀ x ∈ S, ∀ y ∈ S, Compatible x y) (x : Common S) (a b : Option S) :
    Compatible (row a x) (row b x) := by
  cases a <;> cases b
  · exact compatible_self _
  · exact x.property _ (Subtype.property _)
  · exact (x.property _ (Subtype.property _)).symm
  · exact hc _ (Subtype.property _) _ (Subtype.property _)

/-- The common neighborhood of each nonempty finite compatible family of
tetrahedra is contractible in the unordered configuration space. -/
theorem contractible_common (hq : 1 / 3 < q) (hb : q < cutoff)
    (S : Finset (Unordered q)) (hn : S.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ S, Compatible x y) :
    ContractibleSpace {x : Unordered q // ∀ y ∈ S, Compatible x y} := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨z, rfl⟩ := forget_surjective a
  let j : Option S := some ⟨forget z, ha⟩
  let Z := {y : Unordered q // Compatible y (forget z)}
  let r (i : Option S) : C(Common S, Z) :=
    ⟨fun x => ⟨row i x, rows_compatible hc x i j⟩, (row i).continuous.subtype_mk _⟩
  let f (x : Common S) (i : Option S) := labeling hb z (r i x)
  let v (x : Common S) (i : Option S) := (f x i).val
  have he (x : Common S) (i : Option S) : forget (f x i) = row i x :=
    labeling_forget hb z (r i x)
  have hv (i : Option S) (k : Fin 4) : Continuous fun x => v x i k :=
    (continuous_apply k).comp
      (continuous_subtype_val.comp ((labeling hb z).continuous.comp (r i).continuous))
  have hm (x : Common S) : Box q (v x) := by
    apply box_of_label hb z (f x) j (he x j)
    · intro i k
      rw [he, he]
      exact rows_compatible hc x i k
    exact fun i k => labeling_close hb z (r i x) k
  have : ParacompactSpace (Common S) := by
    let := TopologicalSpace.metrizableSpaceMetric (Unordered q)
    infer_instance
  obtain ⟨H, hH⟩ := Box.homotopy v hv hm hb (by linarith) none j
  let g : C(unitInterval × Common S, Ordered q) :=
    ⟨fun p => ⟨H p, (hH p.1 p.2).1⟩, H.continuous.subtype_mk _⟩
  have hg (p : unitInterval × Common S) (y : Unordered q) (hy : y ∈ S) :
      Compatible (forget (g p)) y := by
    let i : Option S := some ⟨y, hy⟩
    have e : forget (f p.2 i) = y := he p.2 i
    rw [← e, compatible_forget]
    exact fun k l => (hH p.1 p.2).2 k i l
  change ContractibleSpace (Common S)
  rw [contractible_iff_id_nullhomotopic]
  let h : C(unitInterval × Common S, Common S) := ⟨fun p => ⟨forget (g p), hg p⟩,
    (continuous_forget.comp g.continuous).subtype_mk _⟩
  refine ⟨⟨forget z, hc _ ha⟩, ⟨⟨h, ?_, ?_⟩⟩⟩
  · intro x
    have eq : g (0, x) = f x none := Subtype.ext (H.apply_zero x)
    apply Subtype.ext
    change forget (g (0, x)) = x.val
    rw [eq]
    exact he x none
  intro x
  have eq : g (1, x) = f x j := Subtype.ext (H.apply_one x)
  apply Subtype.ext
  change forget (g (1, x)) = forget z
  rw [eq]
  exact he x j

end GHSpheres.Katz
