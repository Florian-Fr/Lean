module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-!
# Trivializing a regular band

A finite family of continuous sections defined on the real line gives a
product on a band if their values above each regular level are distinct
and exhaust that level. The same sections extend to the closed band.
-/

@[expose] public section

noncomputable section

open Set

universe u

namespace TopComb.GraphDiagrams

variable {X : Type u} [TopologicalSpace X] {I : Set ℝ} {f : X → ℝ}

/-- Continuous branches over an interval of regular levels. -/
structure Branches (f : X → ℝ) (I : Set ℝ) where
  /-- Labels of the branches. -/
  Tag : Type u
  finite : Finite Tag
  /-- Each branch extends through both ends of the interval. -/
  curve : Tag → ℝ → X
  continuous : ∀ i, Continuous (curve i)
  right : ∀ i t, t ∈ I → f (curve i t) = t
  unique : ∀ i j t, t ∈ I → curve i t = curve j t → i = j
  cover : ∀ x, f x ∈ I → ∃ i, curve i (f x) = x

namespace Branches

variable (D : Branches f I)

/-- The finite discrete fiber of a regular band. -/
def Fiber := D.Tag

instance : Finite D.Fiber := D.finite
instance : TopologicalSpace D.Fiber := ⊥
instance : DiscreteTopology D.Fiber := ⟨rfl⟩

/-- Extension of the parametrization to all real heights. -/
def extend (p : D.Fiber × ℝ) := D.curve p.1 p.2

theorem continuous_extend : Continuous D.extend :=
  continuous_prod_of_discrete_left.mpr D.continuous

theorem closure_height (hf : Continuous f) (i : D.Fiber) {t : ℝ} (ht : t ∈ closure I) :
    f (D.extend (i,t)) = t :=
  closure_minimal (show I ⊆ {r | f (D.curve i r) = r} from fun r hr => D.right i r hr)
    (isClosed_eq (hf.comp (D.continuous i)) continuous_id) ht

/-- Label of a point in the band. -/
def label (x : ↥(f ⁻¹' I)) : D.Fiber := (D.cover x.val x.property).choose

theorem label_eq (x : ↥(f ⁻¹' I)) (i : D.Fiber) :
    D.label x = i ↔ D.curve i (f x.val) = x.val := by
  have h : D.curve (D.label x) (f x.val) = x.val := (D.cover x.val x.property).choose_spec
  exact ⟨fun he => he ▸ h,fun he => D.unique _ _ _ x.property (h.trans he.symm)⟩

theorem continuous_label [T2Space X] (hf : Continuous f) : Continuous D.label := by
  refine continuous_iff_isClosed.mpr fun s _ => ?_
  have he : D.label ⁻¹' s =
      ⋃ i ∈ s, {x : ↥(f ⁻¹' I) | D.curve i (f x.val) = x.val} := by
    ext x
    simp [← D.label_eq]
  rw [he]
  exact (Set.toFinite s).isClosed_biUnion (fun i _ =>
    isClosed_eq ((D.continuous i).comp (hf.comp continuous_subtype_val)) continuous_subtype_val)

/-- Trivialization of the band, with height as second projection. -/
def product [T2Space X] (hf : Continuous f) : D.Fiber × I ≃ₜ ↥(f ⁻¹' I) where
  toFun p := ⟨D.curve p.1 p.2,show f _ ∈ I from (D.right _ _ p.2.2).symm ▸ p.2.2⟩
  invFun x := ⟨D.label x,⟨f x.val,x.2⟩⟩
  left_inv := by
    rintro ⟨i,⟨t,ht⟩⟩
    refine Prod.ext ((D.label_eq _ i).mpr ?_) (Subtype.ext (D.right i t ht))
    change D.curve i (f (D.curve i t)) = _
    rw [D.right i t ht]
  right_inv x := Subtype.ext ((D.label_eq x (D.label x)).mp rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_prod_of_discrete_left.mpr fun i => (D.continuous i).comp continuous_subtype_val
  continuous_invFun := (D.continuous_label hf).prodMk
    ((hf.comp continuous_subtype_val).subtype_mk _)

theorem product_height [T2Space X] (hf : Continuous f) (i : D.Fiber) (t : I) :
    f (D.product hf (i,t)).val = t.val := D.right _ _ t.2

theorem product_extends [T2Space X] (hf : Continuous f) (i : D.Fiber) (t : I) :
    D.extend (i,t.val) = (D.product hf (i,t)).val := rfl

end TopComb.GraphDiagrams.Branches
