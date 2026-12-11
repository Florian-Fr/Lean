module

public import TopologicalFLM.Facets
public import TopologicalFLM.Polytopes
public import TopologicalFLM.Representatives
public import TopologicalFLM.ExchangeTriangulation
public import Mathlib.Analysis.Convex.Gauge

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Radial
open TopComb

open Set Topology Ball Signed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A facet is represented by its vertex set, maximal among supports of normalized
supporting linear functionals. The origin is interior in the application. -/
def Face (P S : Set E) := ∃ f : Module.Dual ℝ E,
  (∀ x ∈ vertices P, f x ≤ 1) ∧ S = {x ∈ vertices P | f x = 1}

def Separated (P : Set E) := ∀ S T : Set E, Maximal (Face P) S → Maximal (Face P) T →
  ∀ x ∈ S, -x ∈ T → Disjoint S T

theorem face_extend {P S : Set E} (hf : (vertices P).Finite) (h : Face P S) :
    ∃ T, S ⊆ T ∧ Maximal (Face P) T := by
  have fin : {T | Face P T}.Finite := hf.powerset.subset (by
    rintro T ⟨f,_,rfl⟩; exact fun x hx => hx.1)
  exact fin.exists_le_maximal h


theorem radial {P : Set E} (hc : IsCompact P) (hv : Convex ℝ P) (ho : 0 ∈ interior P)
    (x : E) (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ P ∧ ∃ f : Module.Dual ℝ E, (∀ y ∈ P, f y ≤ 1) ∧ f (t • x) = 1 := by
  have hnb := mem_interior_iff_mem_nhds.mp ho
  have hg := (gauge_pos (absorbent_nhds_zero hnb) (hc.isVonNBounded ℝ)).mpr hx
  let t := (gauge P x)⁻¹
  have ht : 0 < t := inv_pos.mpr hg
  have hfront : t • x ∈ frontier P := (gauge_eq_one_iff_mem_frontier hv hnb).mp (by
    rw [gauge_smul_of_nonneg ht.le,smul_eq_mul,inv_mul_cancel₀ hg.ne'])
  obtain ⟨f,hf,hb⟩ := geometric_hahn_banach_of_nonempty_interior_point hv hfront.2 ⟨0,ho⟩
  have hpos : 0 < f (t • x) := by
    by_contra! h
    apply hf
    ext y
    have key (z : E) : f z ≤ 0 := by
      have ev : ∀ᶠ a : ℝ in 𝓝[>] 0, a • z ∈ P := by
        have hcont : Continuous (fun a : ℝ => a • z) := by fun_prop
        exact (hcont.continuousAt.eventually (by simpa using hnb)).filter_mono nhdsWithin_le_nhds
      obtain ⟨a,ha,he⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ev).exists
      have he' := (hb _ he).trans h
      rw [map_smul,smul_eq_mul] at he'
      exact nonpos_of_mul_nonpos_right he' ha
    simpa using le_antisymm (key y) (by simpa using key (-y))
  refine ⟨t,ht,hc.isClosed.frontier_subset hfront,(f (t • x))⁻¹ • f.toLinearMap,?_,?_⟩
  · intro y hy; exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hb y hy)
  exact inv_mul_cancel₀ hpos.ne'

theorem expose {P : Set E} (hv : Convex ℝ P) (hf : (vertices P).Finite)
    {x : E} (hx : x ∈ vertices P) (hm : -x ∈ vertices P) (hn : -x ≠ x) :
    ∃ f : Module.Dual ℝ E, f x = 1 ∧ ∀ y ∈ vertices P, y ≠ x → f y < 1 := by
  let S := vertices P \ {x}
  have hs : x ∉ convexHull ℝ S := fun h =>
    (hv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
      (convexHull_mono (Set.sdiff_subset_sdiff_left extremePoints_subset) h)
  obtain ⟨g,u,hu,hg⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    ((hf.sdiff.isCompact_convexHull ℝ).isClosed) hs
  have hh y (hy : y ∈ vertices P) (hne : y ≠ x) : g y < g x :=
    (hu y (subset_convexHull _ _ ⟨hy,hne⟩)).trans hg
  have hpos : 0 < g x := by have he := hh (-x) hm hn; rw [map_neg] at he; linarith
  exact ⟨(g x)⁻¹ • g.toLinearMap,inv_mul_cancel₀ hpos.ne',fun y hy he =>
    (inv_mul_lt_iff₀ hpos).mpr (by simpa using hh y hy he)⟩

/-- Linear data for radial triangulation. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  V : Type
  [fin : Fintype V]
  u : V → E
  reach : ∀ x : E, x ≠ 0 → ∃ t : ℝ, 0 < t ∧ t • x ∈ convexHull ℝ (range (signed u)) ∧
    ∃ f : Module.Dual ℝ E, Good u f ∧ f (t • x) = 1
  expose : ∀ i, ∃ f : Module.Dual ℝ E, Good u f ∧ f (u i) = 1 ∧
    ∀ j, f (signed u j) = 1 → j = .inl i
  incompat : ∀ f g : Module.Dual ℝ E, Good u f → Good u g → ∀ a b,
    f (u a) = 1 → f (u b) = 1 → g (u a) = 1 → g (u b) = -1 → False
attribute [instance] Frame.fin

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

theorem frame {P : Set X} (hc : IsCompact P) (hv : Convex ℝ P) (hf : (vertices P).Finite)
    (ho : 0 ∈ interior P) (sym : ∀ x ∈ P, -x ∈ P) (sep : Separated P) :
    ∃ F : Frame X, 2*Fintype.card F.V = (vertices P).ncard := by
  classical
  have negv : ∀ x ∈ vertices P, -x ∈ vertices P := by
    intro x hx
    have eq : (LinearEquiv.neg ℝ : X ≃ₗ[ℝ] X) '' P = P := by
      exact Set.Subset.antisymm (by rintro _ ⟨y,hy,rfl⟩; exact sym y hy)
        (fun y hy => ⟨-y,sym y hy,neg_neg y⟩)
    change -x ∈ P.extremePoints ℝ
    rw [← eq,← image_extremePoints]
    exact ⟨x,hx,rfl⟩
  have nz : ∀ x ∈ vertices P, -x ≠ x := by
    intro x hx he
    have eq : x = 0 := by
      have : (2 : ℝ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    subst x
    obtain ⟨y,hy⟩ := exists_ne (0 : X)
    obtain ⟨t,ht,hp,_⟩ := radial hc hv ho y hy
    have mid : (0 : X) ∈ openSegment ℝ (t • y) (-(t • y)) := by
      exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp⟩
    exact (smul_ne_zero ht.ne' hy) ((mem_extremePoints_iff_left.mp hx).2 _ hp _ (sym _ hp) mid)
  obtain ⟨S,sub,hr,inj,ct⟩ := representatives hf negv nz
  let u := fun i : ↥S => i.val
  change range (signed u) = _ at hr
  change Function.Injective (signed u) at inj
  have mem i : signed u i ∈ vertices P := hr ▸ mem_range_self i
  have good (f : Module.Dual ℝ X) (h : ∀ x ∈ vertices P, f x ≤ 1) : Good u f := by
    intro i
    have h' := h _ (negv _ (sub i.property))
    rw [map_neg] at h'
    exact abs_le.mpr ⟨neg_le.mp h',h _ (sub i.property)⟩
  have face (f : Module.Dual ℝ X) (h : Good u f) : Face P {x ∈ vertices P | f x = 1} := by
    refine ⟨f,?_,rfl⟩
    rw [← hr]; rintro _ ⟨j,rfl⟩
    exact h.signed_le _ _
  refine ⟨{V := ↥S, u := u, reach := ?_, expose := ?_, incompat := ?_},by simpa using ct⟩
  · intro x hx
    obtain ⟨t,ht,he,f,hg,hf'⟩ := radial hc hv ho x hx
    rw [hr,finite_hull P hc hv hf]
    exact ⟨t,ht,he,f,good f (fun y hy => hg y (extremePoints_subset hy)),hf'⟩
  · intro i
    have hx := sub i.property
    obtain ⟨f,he,hf'⟩ := expose hv hf hx (negv _ hx) (nz _ hx)
    refine ⟨f,good f (fun y hy => ?_),he,fun j hj => inj ?_⟩
    · by_cases hh : y = i.val
      · rw [hh,he]
      exact (hf' y hy hh).le
    by_contra hn
    exact (hf' _ (mem j) hn).ne hj
  intro f g h hg a b ha hb ha' hb'
  obtain ⟨U,hU,hU'⟩ := face_extend hf (face f h)
  obtain ⟨V,hV,hV'⟩ := face_extend hf (face g hg)
  have hd := sep U V hU' hV' (u b) (hU ⟨sub b.property,hb⟩)
    (hV ⟨negv _ (sub b.property),by rw [map_neg,hb',neg_neg]⟩)
  exact Set.disjoint_left.mp hd (hU ⟨sub a.property,ha⟩) (hV ⟨sub a.property,ha'⟩)
end TopologicalFLM.Radial
