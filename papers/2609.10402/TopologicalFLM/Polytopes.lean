module

public import TopologicalFLM.Extrema
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Module
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev vertices (P : Set X) := P.extremePoints ℝ

theorem finite_hull (P : Set X) (hc : IsCompact P) (hv : Convex ℝ P) (hf : (vertices P).Finite) :
    convexHull ℝ (vertices P) = P := by
  rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints hc hv

def Antipodal (P : Set X) (a b : X) :=
  ∃ f : Dual ℝ X, f b < f a ∧ ∀ x ∈ P, f b ≤ f x ∧ f x ≤ f a

def shift (P : Set X) (v : X) := {x | v+x ∈ P}

theorem shift_vertex {P : Set X} {v : X} (h : v ∈ vertices P) : 0 ∈ vertices (shift P v) := by
  refine mem_extremePoints_iff_left.mpr ⟨by simpa [shift] using extremePoints_subset h, ?_⟩
  intro x hx y hy hz
  have hh := (mem_openSegment_translate ℝ v).mpr hz
  rw [add_zero] at hh
  simpa using (mem_extremePoints_iff_left.mp h).2 _ hx _ hy hh

theorem Antipodal.separate {P : Set X} {a b : X} (h : Antipodal P a b) :
    Disjoint (interior (shift P a)) (interior (shift P b)) := by
  obtain ⟨f,hd,hf⟩ := h
  apply Set.disjoint_left.mpr
  intro x hx hy
  let S := interior (shift P a) ∩ interior (shift P b)
  have hs : affineSpan ℝ S = ⊤ := (isOpen_interior.inter isOpen_interior).affineSpan_eq_top ⟨x,hx,hy⟩
  have he : f.toAffineMap = (0 : Dual ℝ X).toAffineMap := by
    apply AffineMap.ext_on hs
    intro y h
    have h1 := (hf (a+y) (show y ∈ shift P a from interior_subset h.1)).2
    have h2 := (hf (b+y) (show y ∈ shift P b from interior_subset h.2)).1
    rw [map_add] at h1 h2
    change f y = 0
    linarith
  have hz (y : X) : f y = 0 := DFunLike.congr_fun he y
  linarith [hz a,hz b]

variable [FiniteDimensional ℝ X]

/-- Corollary 33. All counts refer to actual extreme points. -/
theorem antipodal_vertices (P : Set X) (hc : IsCompact P) (hv : Convex ℝ P)
    (hf : (vertices P).Finite) (hspan : affineSpan ℝ P = ⊤) (hne : P.Nonempty) :
    ∃ C : Finset (vertices P),
      (finrank ℝ X : ℝ)/(4*Real.log (2*((vertices P).ncard : ℝ))^2) ≤ C.card ∧
      (∀ i ∈ C, 0 ∈ vertices (shift P i.val)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Antipodal P i.val j.val ∧
        Disjoint (interior (shift P i.val)) (interior (shift P j.val))) := by
  classical
  have hh := finite_hull P hc hv hf
  have hs : affineSpan ℝ (vertices P) = ⊤ := by rw [← affineSpan_convexHull,hh,hspan]
  let _ := hf.fintype
  have : Nonempty (vertices P) := by
    by_contra! h
    have he : vertices P = ∅ := Set.eq_empty_of_isEmpty _
    rw [he, convexHull_empty] at hh
    rw [← hh] at hne
    exact Set.not_nonempty_empty hne
  let D := Dual ℝ X × ℝ
  let u (i : vertices P) : D →ₗ[ℝ] ℝ :=
    (Dual.eval ℝ X i.val).comp (LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _
  have hu (y : D) (h : ∀ i, u i y = 0) : y = 0 := by
    have he : y.1.toAffineMap = AffineMap.const ℝ X (-y.2) := by
      apply AffineMap.ext_on hs
      intro x hx
      change y.1 x = -y.2
      have h' : y.1 x + y.2 = 0 := h ⟨x,hx⟩
      linarith
    have h0 (x : X) : y.1 x = -y.2 := DFunLike.congr_fun he x
    have hz : y.2 = 0 := by simpa using (h0 0).symm
    exact Prod.ext (LinearMap.ext fun x => by simp [h0,hz]) hz
  obtain ⟨C,_,hC,h⟩ := extremal_contacts u (d := finrank ℝ X) (by simp [D,Module.finrank_prod]) hu
  refine ⟨C,by simpa [← Nat.card_eq_fintype_card] using hC,fun i _ => shift_vertex i.property,?_⟩
  intro i hi j hj hn
  obtain ⟨y,hy,ha,hb⟩ := (h i hi j hj hn).2
  change y.1 i.val + y.2 = 1 at ha
  change y.1 j.val + y.2 = -1 at hb
  have bound (z : X) (hz : z ∈ vertices P) : y.1 j.val ≤ y.1 z ∧ y.1 z ≤ y.1 i.val := by
    have h' : |y.1 z + y.2| ≤ 1 := hy ⟨z,hz⟩
    rcases abs_le.mp h' with ⟨_,_⟩
    constructor <;> linarith
  have ant : Antipodal P i.val j.val := ⟨y.1,by linarith,fun x hx =>
    ⟨hull_ge _ _ (fun z hz => (bound z hz).1) x (hh.symm ▸ hx),
     hull_le _ _ (fun z hz => (bound z hz).2) x (hh.symm ▸ hx)⟩⟩
  exact ⟨ant,ant.separate⟩

end TopologicalFLM
