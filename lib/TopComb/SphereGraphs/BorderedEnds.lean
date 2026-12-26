module

public import TopComb.Planar.Faces
public import TopComb.Planar.EulerForests
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A region that borders an edge borders it along its whole length

A finite multigraph is drawn in the plane with arbitrary continuous arcs as edges
(`TopComb.GraphDrawing`). An edge borders a region if the closure of the region meets the interior
of the edge.

* `TopComb.GraphDrawing.ncard_borders_le_one`: an edge with an end of degree one borders at most
  one region.
* `TopComb.GraphDrawing.borders_of_borders`: if a vertex `p` is an end of exactly two edges, then
  both border the same regions.
* `TopComb.GraphDrawing.subdivide`: the drawing in which an edge is divided by a new vertex.
* `TopComb.GraphDrawing.closure_inter_arc_nonempty`: if an edge borders a region, then the closure
  of the region meets the edge near both ends.

The proofs use Euler's formula; no arc is moved, and the Jordan curve theorem is not used.
-/

@[expose] public section

open Set Topology unitInterval

noncomputable section

namespace TopComb

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

namespace GraphDrawing

section General

variable {X : Type w} [TopologicalSpace X] {D : GraphDrawing ends X} {S : Set E}

/-- The point of an end of an edge is in the closure of the interior of the edge. -/
theorem point_mem_closure_interior {e : E} {p : V} (hp : p ∈ ends e) :
    D.point p ∈ closure (D.interior e) := by
  obtain ⟨t, ht⟩ := point_mem_range_arc (D := D) hp
  have h1 : closure (Ioo (0 : I) 1) = univ := by
    rw [closure_Ioo zero_ne_one, ← univ_eq_Icc]
  rw [← ht]
  exact image_closure_subset_closure_image (D.arc e).continuous (mem_image_of_mem _ (h1 ▸ mem_univ
t))

variable [Finite V]

/-- Removal of an edge that borders `j` regions leaves at most `f + 1 - j` of the `f` regions. -/
theorem ncard_regions_sdiff_add_le (h : X ≃ₜ ℂ) (hS : S.Finite) {e : E} (he : e ∈ S) :
    (D.regions (S \ {e})).ncard + {F ∈ D.regions S | D.Borders e F}.ncard ≤
      (D.regions S).ncard + 1 := by
  have := h.symm.t2Space
  have := locallyConnectedSpace_of_homeomorph h
  have hS' : (S \ {e}).Finite := hS.subset sdiff_subset
  have hU : IsOpen (D.support (S \ {e}))ᶜ := (D.isCompact_support hS').isClosed.isOpen_compl
  have hsub : (D.support S)ᶜ ⊆ (D.support (S \ {e}))ᶜ :=
    compl_subset_compl.2 (D.support_mono sdiff_subset)
  have hS_eq : D.support S = D.support (S \ {e}) ∪ D.interior e := by
    rw [← support_insert, insert_sdiff_singleton, insert_eq_of_mem he]
  obtain ⟨W, hW, heW⟩ := exists_components_superset (interior_nonempty (D := D) e)
    (isPreconnected_interior e) (subset_compl_iff_disjoint_right.2
      (disjoint_interior_support (S := S \ {e}) fun h => h.2 rfl))
  have hW' : W ∈ D.regions (S \ {e}) := hW
  have hWo : IsOpen W := ((mem_components_iff hU).1 hW).2.2.2.1
  have hB : ∀ F ∈ D.regions S, D.Borders e F → F ⊆ W := by
    rintro F hF ⟨x, hx, hxF⟩
    obtain ⟨y, hy, hyF⟩ := mem_closure_iff.1 hxF W hWo (heW hx)
    exact subset_of_mem_components_of_nonempty hW (isPreconnected_of_mem_components hF)
      ((subset_of_mem_components hF).trans hsub) ⟨y, hy, hyF⟩
  have hA : D.regions (S \ {e}) \ {W} ⊆ D.regions S \ {F ∈ D.regions S | D.Borders e F} := by
    rintro F ⟨hF, hFW⟩
    have hd : Disjoint F W := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      exact fun hne => hFW (eq_of_mem_components hF hW hne)
    refine ⟨mem_components_of_forall (nonempty_of_mem_components hF) ?_
      (isPreconnected_of_mem_components hF) fun C hC hCU hne =>
        subset_of_mem_components_of_nonempty hF hC (hCU.trans hsub) hne, fun hb => ?_⟩
    · rw [hS_eq, compl_union]
      exact subset_inter (subset_of_mem_components hF)
        (subset_compl_iff_disjoint_right.2 (hd.mono_right heW))
    · obtain ⟨x, hx⟩ := nonempty_of_mem_components hF
      exact disjoint_left.1 hd hx (hB F hb.1 hb.2 hx)
  have hfin := (D.ncard_regions h hS).1
  have h₁ := ncard_le_ncard hA (hfin.subset sdiff_subset)
  rw [ncard_sdiff_singleton_of_mem hW'] at h₁
  have h₂ := ncard_sdiff_add_ncard_of_subset
    (sep_subset (D.regions S) fun F => D.Borders e F) hfin
  lia

/-- **An edge with an end of degree one borders at most one region.** -/
theorem ncard_borders_le_one (h : X ≃ₜ ℂ) (hS : S.Finite) {e : E} (he : e ∈ S) {p q : V}
    (hpq : ends e = s(p, q)) (hne : p ≠ q) (hp : ∀ e' ∈ S, p ∈ ends e' → e' = e) :
    {F ∈ D.regions S | D.Borders e F}.ncard ≤ 1 := by
  have h1 := ncard_regions_sdiff_add_le (D := D) h hS he
  have h2 := (D.ncard_regions h hS).2
  have h3 := (D.ncard_regions h (S := S \ {e}) (hS.subset sdiff_subset)).2
  have h4 := ncard_sdiff_singleton_add_one he hS
  have h5 := card_components_insert_lt (ends := ends) (S := S \ {e}) (e := e) (x := p) (y := q)
    (by simp [hpq]) (by simp [hpq]) fun h6 => by
      have h7 := rel_of_reachable (Setoid.ker (· = p)) (fun e' he' x hx y hy => ?_) h6
      · exact hne ((h7 : (p = p) = (q = p)).mp rfl).symm
      · have h8 : ∀ z ∈ ends e', z ≠ p := fun z hz hzp => he'.2 (hp e' he'.1 (hzp ▸ hz))
        exact propext ⟨fun h => absurd h (h8 x hx), fun h => absurd h (h8 y hy)⟩
  rw [insert_sdiff_singleton, insert_eq_of_mem he] at h5
  simp only [numComponents] at h5
  lia

end General

/-- A punctured disc is connected. -/
theorem isPreconnected_punctured_disc (z : ℂ) (r : ℝ) :
    IsPreconnected {x : ℂ | 0 < ‖x - z‖ ∧ ‖x - z‖ < r} := by
  have h : {x : ℂ | 0 < ‖x - z‖ ∧ ‖x - z‖ < r} =
      (fun q : ℝ × ℝ => z + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      exact ⟨(‖x - z‖, (x - z).arg), ⟨hx, mem_univ _⟩, by
        simp [Complex.norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos ha.1, ha.1.ne'] using ha.2
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

variable [Finite V] [Finite E] {D : GraphDrawing ends ℂ}

/-- **Two edges at a vertex of degree two border the same regions.** -/
theorem borders_of_borders {e₁ e₂ : E} {p q : V} (h₁ : ends e₁ = s(p, q)) (hpq : p ≠ q)
    (h₂ : p ∈ ends e₂) (hne : e₁ ≠ e₂) (hp : ∀ e, p ∈ ends e → e = e₁ ∨ e = e₂) {F : Set ℂ}
    (hF : F ∈ D.regions univ) (hb : D.Borders e₁ F) : D.Borders e₂ F := by
  by_contra hb₂
  have hfin : ∀ S : Set E, S.Finite := fun S => toFinite S
  let S₂ : Set E := {e₂}ᶜ
  have hF₂ : F ∈ D.regions S₂ := mem_regions_of_borders (hfin _) (subset_univ _) hF
    fun e _ he h => hb₂ (h ▸ he)
  -- the region of the smaller drawing that contains the interior of the second edge
  obtain ⟨W, hW, heW⟩ := exists_components_superset (interior_nonempty (D := D) e₂)
    (isPreconnected_interior e₂) (subset_compl_iff_disjoint_right.2
      (disjoint_interior_support (S := S₂) fun h => h rfl))
  have hW₂ : W ∈ D.regions S₂ := hW
  have hWF : W ≠ F := by
    rintro rfl
    obtain ⟨x, hx⟩ := interior_nonempty (D := D) e₂
    refine subset_of_mem_components hF (heW hx) ?_
    rw [support_eq]
    exact Or.inr (mem_biUnion (mem_univ e₂) hx)
  have hone : {F ∈ D.regions S₂ | D.Borders e₁ F}.ncard ≤ 1 :=
    ncard_borders_le_one (Homeomorph.refl ℂ) (hfin _) hne h₁ hpq fun e he he' =>
      (hp e he').resolve_right he
  have hWb : ¬D.Borders e₁ W := fun hb' => hWF ((ncard_le_one
    ((D.ncard_regions (Homeomorph.refl ℂ) (hfin S₂)).1.subset (sep_subset _ _))).1 hone W
      ⟨hW₂, hb'⟩ F ⟨hF₂, hb⟩)
  obtain ⟨-, hWd, -, hWo, -⟩ := (mem_regions_iff (hfin _)).1 hW₂
  -- near `p` there is only the first edge
  let K : Set ℂ := D.point '' {p}ᶜ ∪ ⋃ e ∈ ({e₁, e₂}ᶜ : Set E), range (D.arc e)
  have hK : IsClosed K := (((toFinite _).image _).isClosed).union
    ((hfin _).isClosed_biUnion fun e _ => (isCompact_range (D.arc e).continuous).isClosed)
  have hpK : D.point p ∉ K := by
    rintro (⟨v, hv, h⟩ | h)
    · exact hv (D.point_injective h)
    · obtain ⟨e, he, t, ht⟩ := mem_iUnion₂.1 h
      exact he (hp e (mem_ends_of_arc_eq ht))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hpK
  let U : Set ℂ := {x : ℂ | 0 < ‖x - D.point p‖ ∧ ‖x - D.point p‖ < r}
  have hUK : ∀ x ∈ U, x ∉ K := fun x hx => hball (by rw [mem_ball_iff_norm]; exact hx.2)
  have hUp : ∀ x ∈ U, x ≠ D.point p := fun x hx h => by simp [U, h] at hx
  let S₃ : Set E := {e₁, e₂}ᶜ
  have hW₃ : W ∈ D.regions S₃ := mem_regions_of_borders (hfin _)
    (compl_subset_compl.2 (by simp)) hW₂ fun e he hb' h => h.elim (fun h => hWb (h ▸ hb')) he
  have hU₃ : U ⊆ (D.support S₃)ᶜ := by
    rintro x hx (⟨v, rfl⟩ | h)
    · exact hUK _ hx (Or.inl ⟨v, fun h => hUp _ hx (by rw [h]), rfl⟩)
    · exact hUK _ hx (Or.inr h)
  have hmeet : ∀ e, p ∈ ends e → (D.interior e ∩ U).Nonempty := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := mem_closure_iff.1 (point_mem_closure_interior (D := D) he) _
      Metric.isOpen_ball (Metric.mem_ball_self hr)
    refine ⟨x, hxe, ?_, by rwa [mem_ball_iff_norm] at hx⟩
    rw [norm_pos_iff, sub_ne_zero]
    obtain ⟨t, ht, rfl⟩ := hxe
    exact D.arc_ne_point e t ht p
  have hUW : U ⊆ W := by
    obtain ⟨x, hx, hxU⟩ := hmeet e₂ h₂
    exact subset_of_mem_components_of_nonempty hW₃ (isPreconnected_punctured_disc _ _) hU₃
      ⟨x, heW hx, hxU⟩
  obtain ⟨x, hx, hxU⟩ := hmeet e₁ (by simp [h₁])
  refine hWb ⟨x, hx, subset_closure (hUW hxU)⟩

/-! ### Subdivision of an edge -/

section Subdivide

omit [Finite V] [Finite E]

open Classical in
/-- The ends of the edges after an edge `e₀` with the ends `a` and `b` is divided by a new vertex
`none`: the edge `some e₀` joins `a` to the new vertex, the edge `none` the new vertex to `b`. -/
def subdivideEnds (ends : E → Sym2 V) (e₀ : E) (a b : V) : Option E → Sym2 (Option V)
  | none => s(none, some b)
  | some e => if e = e₀ then s(some a, none) else (ends e).map some

/-- The first part of the interval, `t ↦ τ t`. -/
def firstPart (τ : I) : C(I, I) := ⟨fun t => τ * t, by fun_prop⟩

/-- The last part of the interval, `t ↦ 1 - (1 - τ) (1 - t)`. -/
def lastPart (τ : I) : C(I, I) := ⟨fun t => σ (σ τ * σ t), by fun_prop⟩

open Classical in
/-- The original edge of an edge of the subdivision. -/
def subdivideBase (e₀ : E) : Option E → E := fun x => x.getD e₀

open Classical in
/-- The part of the original edge that forms an edge of the subdivision. -/
def subdividePart (e₀ : E) (τ : I) : Option E → C(I, I)
  | none => lastPart τ
  | some e => if e = e₀ then firstPart τ else ContinuousMap.id I

theorem firstPart_mem {τ t : I} (hτ : τ ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1) :
    firstPart τ t ∈ Ioo 0 τ := by
  have h1 : (0 : ℝ) < τ := hτ.1
  have h2 : (0 : ℝ) < t := ht.1
  have h3 : (t : ℝ) < 1 := ht.2
  constructor
  · change (0 : ℝ) < τ * t
    positivity
  · change (τ : ℝ) * t < τ
    nlinarith

theorem lastPart_mem {τ t : I} (hτ : τ ∈ Ioo (0 : I) 1) (ht : t ∈ Ioo (0 : I) 1) :
    lastPart τ t ∈ Ioo τ 1 := by
  have h1 : (τ : ℝ) < 1 := hτ.2
  have h2 : (0 : ℝ) < t := ht.1
  have h3 : (t : ℝ) < 1 := ht.2
  constructor
  · change (τ : ℝ) < 1 - (1 - τ) * (1 - t)
    nlinarith
  · change 1 - (1 - (τ : ℝ)) * (1 - t) < 1
    nlinarith

theorem firstPart_injective {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) :
    Function.Injective (firstPart τ) := fun s t h => by
  have h1 : (0 : ℝ) < τ := hτ.1
  have h2 : (τ : ℝ) * s = τ * t := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ h1.ne' h2)

theorem lastPart_injective {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) :
    Function.Injective (lastPart τ) := fun s t h => by
  have h1 : (τ : ℝ) < 1 := hτ.2
  have h2 : 1 - (1 - (τ : ℝ)) * (1 - s) = 1 - (1 - τ) * (1 - t) := congrArg Subtype.val h
  have h3 := mul_left_cancel₀ (sub_pos.2 h1).ne' (sub_right_injective h2)
  exact Subtype.ext (sub_right_injective h3)

theorem subdividePart_injective {e₀ : E} {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) (x : Option E) :
    Function.Injective (subdividePart e₀ τ x) := by
  classical
  cases x with
  | none => exact lastPart_injective hτ
  | some e =>
    by_cases h : e = e₀
    · simpa [subdividePart, h] using firstPart_injective hτ
    · simpa [subdividePart, h] using Function.injective_id

theorem subdividePart_mem {e₀ : E} {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) (x : Option E) {t : I}
    (ht : t ∈ Ioo (0 : I) 1) : subdividePart e₀ τ x t ∈ Ioo 0 1 ∧
      (subdivideBase e₀ x = e₀ → subdividePart e₀ τ x t ≠ τ) := by
  classical
  cases x with
  | none =>
    have h := lastPart_mem hτ ht
    exact ⟨⟨hτ.1.trans h.1, h.2⟩, fun _ => h.1.ne'⟩
  | some e =>
    by_cases h : e = e₀
    · have h1 := firstPart_mem hτ ht
      simpa [subdividePart, h] using ⟨⟨h1.1, h1.2.trans hτ.2⟩, fun _ => h1.2.ne⟩
    · refine ⟨by simpa [subdividePart, h] using ht, fun h' => absurd h' h⟩

theorem subdividePart_ne {e₀ : E} {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) {x y : Option E} (hxy : x ≠ y)
    (h : subdivideBase e₀ x = subdivideBase e₀ y) {s t : I} (hs : s ∈ Ioo (0 : I) 1)
    (ht : t ∈ Ioo (0 : I) 1) : subdividePart e₀ τ x s ≠ subdividePart e₀ τ y t := by
  classical
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some e =>
      obtain rfl : e₀ = e := h
      simpa [subdividePart] using
        ((firstPart_mem hτ ht).2.trans (lastPart_mem hτ hs).1).ne'
  | some e =>
    cases y with
    | none =>
      obtain rfl : e = e₀ := h
      simpa [subdividePart] using
        ((firstPart_mem hτ hs).2.trans (lastPart_mem hτ ht).1).ne
    | some e' => exact absurd (congrArg some (h : e = e')) hxy

/-- **Subdivision of an edge**: the drawing in which the edge `e₀` is divided by a new vertex at its
interior point with the parameter `τ`. -/
def subdivide (D : GraphDrawing ends ℂ) (e₀ : E) {a b : V} (ha : D.arc e₀ 0 = D.point a)
    (hb : D.arc e₀ 1 = D.point b) {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) :
    GraphDrawing (subdivideEnds ends e₀ a b) ℂ where
  point v := v.elim (D.arc e₀ τ) D.point
  arc x := (D.arc (subdivideBase e₀ x)).comp (subdividePart e₀ τ x)
  point_injective v w h := by
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some w => exact absurd h (D.arc_ne_point e₀ τ hτ w)
    | some v =>
      cases w with
      | none => exact absurd h.symm (D.arc_ne_point e₀ τ hτ v)
      | some w => exact congrArg some (D.point_injective h)
  arc_ends x := by
    classical
    cases x with
    | none =>
      have h0 : lastPart τ 0 = τ := by ext; simp [lastPart]
      have h1 : lastPart τ 1 = 1 := by ext; simp [lastPart]
      simp [subdivideEnds, subdividePart, subdivideBase, h0, h1, hb]
    | some e =>
      by_cases h : e = e₀
      · have h0 : firstPart τ 0 = 0 := by ext; simp [firstPart]
        have h1 : firstPart τ 1 = τ := by ext; simp [firstPart]
        simp [subdivideEnds, subdividePart, subdivideBase, h0, h1, h, ha]
      · simp only [subdivideEnds, subdividePart, subdivideBase, h, ite_false, Option.getD_some,
          ContinuousMap.comp_id, Sym2.map_map]
        exact D.arc_ends e
  arc_injOn x s hs t ht h := subdividePart_injective hτ x
    (D.arc_injOn _ (subdividePart_mem hτ x hs).1 (subdividePart_mem hτ x ht).1 h)
  arc_ne_point x t ht v h := by
    have h1 := subdividePart_mem (e₀ := e₀) hτ x ht
    cases v with
    | some v => exact D.arc_ne_point _ _ h1.1 v h
    | none =>
      by_cases h2 : subdivideBase e₀ x = e₀
      · refine h1.2 h2 (D.arc_injOn e₀ h1.1 hτ ?_)
        refine Eq.trans ?_ h
        change D.arc e₀ _ = D.arc (subdivideBase e₀ x) _
        rw [h2]
      · exact D.arc_ne_arc _ _ h2 _ h1.1 _ hτ h
  arc_ne_arc x y hxy s hs t ht h := by
    have h1 := (subdividePart_mem (e₀ := e₀) hτ x hs).1
    have h2 := (subdividePart_mem (e₀ := e₀) hτ y ht).1
    by_cases h3 : subdivideBase e₀ x = subdivideBase e₀ y
    · refine subdividePart_ne hτ hxy h3 hs ht (D.arc_injOn (subdivideBase e₀ x) h1 h2 ?_)
      refine Eq.trans h ?_
      change D.arc (subdivideBase e₀ y) _ = _
      rw [h3]
    · exact D.arc_ne_arc _ _ h3 _ h1 _ h2 h

theorem exists_firstPart_eq {τ t : I} (ht : t ∈ Ioo 0 τ) :
    ∃ s ∈ Ioo (0 : I) 1, firstPart τ s = t := by
  have h0 : firstPart τ 0 = 0 := by ext; simp [firstPart]
  have h1 : firstPart τ 1 = τ := by ext; simp [firstPart]
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (firstPart τ).continuous
    ⟨0, h0.trans_le ht.1.le⟩ ⟨1, h1.symm ▸ ht.2.le⟩
  refine ⟨s, (mem_Ioo_or s).resolve_right ?_, hs⟩
  rintro (rfl | rfl)
  · exact ht.1.ne (h0.symm.trans hs)
  · exact ht.2.ne (hs.symm.trans h1)

theorem exists_lastPart_eq {τ t : I} (ht : t ∈ Ioo τ 1) :
    ∃ s ∈ Ioo (0 : I) 1, lastPart τ s = t := by
  have h0 : lastPart τ 0 = τ := by ext; simp [lastPart]
  have h1 : lastPart τ 1 = 1 := by ext; simp [lastPart]
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (lastPart τ).continuous
    ⟨0, h0.trans_le ht.1.le⟩ ⟨1, h1.symm ▸ ht.2.le⟩
  refine ⟨s, (mem_Ioo_or s).resolve_right ?_, hs⟩
  rintro (rfl | rfl)
  · exact ht.1.ne (h0.symm.trans hs)
  · exact ht.2.ne (hs.symm.trans h1)

/-- Subdivision does not change the drawing as a subset of the plane. -/
theorem support_subdivide (D : GraphDrawing ends ℂ) (e₀ : E) {a b : V}
    (ha : D.arc e₀ 0 = D.point a) (hb : D.arc e₀ 1 = D.point b) {τ : I}
    (hτ : τ ∈ Ioo (0 : I) 1) : (D.subdivide e₀ ha hb hτ).support univ = D.support univ := by
  classical
  rw [support_eq, support_eq]
  apply Subset.antisymm
  · rintro x (⟨v, rfl⟩ | h)
    · cases v with
      | none => exact Or.inr (mem_biUnion (mem_univ e₀) ⟨τ, hτ, rfl⟩)
      | some v => exact Or.inl ⟨v, rfl⟩
    · obtain ⟨e, -, t, ht, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_biUnion (mem_univ (subdivideBase e₀ e))
        ⟨_, (subdividePart_mem hτ e ht).1, rfl⟩)
  · rintro x (⟨v, rfl⟩ | h)
    · exact Or.inl ⟨some v, rfl⟩
    · obtain ⟨e, -, t, ht, rfl⟩ := mem_iUnion₂.1 h
      by_cases he : e = e₀
      · subst he
        rcases lt_trichotomy t τ with h | rfl | h
        · obtain ⟨s, hs, rfl⟩ := exists_firstPart_eq ⟨ht.1, h⟩
          exact Or.inr (mem_biUnion (mem_univ (some e)) ⟨s, hs, by
            simp [subdivide, subdividePart, subdivideBase]⟩)
        · exact Or.inl ⟨none, rfl⟩
        · obtain ⟨s, hs, rfl⟩ := exists_lastPart_eq ⟨h, ht.2⟩
          exact Or.inr (mem_biUnion (mem_univ none) ⟨s, hs, rfl⟩)
      · exact Or.inr (mem_biUnion (mem_univ (some e)) ⟨t, ht, by
          simp [subdivide, subdividePart, subdivideBase, he]⟩)

/-- The interiors of the two parts of a subdivided edge. -/
theorem interior_subdivide (D : GraphDrawing ends ℂ) (e₀ : E) {a b : V}
    (ha : D.arc e₀ 0 = D.point a) (hb : D.arc e₀ 1 = D.point b) {τ : I}
    (hτ : τ ∈ Ioo (0 : I) 1) : (D.subdivide e₀ ha hb hτ).interior (some e₀) = D.arc e₀ '' Ioo 0 τ ∧
      (D.subdivide e₀ ha hb hτ).interior none = D.arc e₀ '' Ioo τ 1 := by
  classical
  constructor
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, firstPart_mem hτ ht, by simp [subdivide, subdividePart, subdivideBase]⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := exists_firstPart_eq ht
      exact ⟨s, hs, by simp [subdivide, subdividePart, subdivideBase]⟩
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, lastPart_mem hτ ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := exists_lastPart_eq ht
      exact ⟨s, hs, rfl⟩

end Subdivide

/-- For an interior point of an edge, a region whose closure meets one of the two parts of the edge
also meets the other part. -/
private theorem parts_iff {e₀ : E} {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) {F : Set ℂ}
    (hF : F ∈ D.regions univ) :
    (D.arc e₀ '' Ioo 0 τ ∩ closure F).Nonempty ↔ (D.arc e₀ '' Ioo τ 1 ∩ closure F).Nonempty := by
  classical
  obtain ⟨a, -, ha⟩ := D.exists_mem_ends e₀ (Or.inl rfl)
  obtain ⟨b, -, hb⟩ := D.exists_mem_ends e₀ (Or.inr rfl)
  let D' := D.subdivide e₀ ha.symm hb.symm hτ
  have hF' : F ∈ D'.regions univ := by
    rw [regions, support_subdivide]
    exact hF
  obtain ⟨h1, h2⟩ := D.interior_subdivide e₀ ha.symm hb.symm hτ
  have hp : ∀ x, none ∈ subdivideEnds ends e₀ a b x → x = some e₀ ∨ x = none := by
    intro x hx
    cases x with
    | none => exact Or.inr rfl
    | some e =>
      by_cases h : e = e₀
      · exact Or.inl (congrArg some h)
      · simp [subdivideEnds, h] at hx
  have h3 : subdivideEnds ends e₀ a b (some e₀) = s(none, some a) := by
    simp [subdivideEnds, Sym2.eq_swap]
  have h4 : subdivideEnds ends e₀ a b none = s(none, some b) := rfl
  rw [← h1, ← h2]
  exact ⟨borders_of_borders (D := D') h3 (by simp) (by simp [h4]) (by simp) hp hF',
    borders_of_borders (D := D') h4 (by simp) (by simp [h3]) (by simp)
      (fun x hx => (hp x hx).symm) hF'⟩

/-- **A region that borders an edge borders it near both ends**: the closure of the region meets the
part of the edge before and the part after any interior point. -/
theorem closure_inter_arc_nonempty {e : E} {F : Set ℂ} (hF : F ∈ D.regions univ)
    (hb : D.Borders e F) {τ : I} (hτ : τ ∈ Ioo (0 : I) 1) :
    (D.arc e '' Ioo 0 τ ∩ closure F).Nonempty ∧ (D.arc e '' Ioo τ 1 ∩ closure F).Nonempty := by
  obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ := hb
  rcases lt_trichotomy t τ with h | rfl | h
  · have h1 : (D.arc e '' Ioo 0 τ ∩ closure F).Nonempty := ⟨_, ⟨t, ⟨ht.1, h⟩, rfl⟩, hx⟩
    exact ⟨h1, (parts_iff hτ hF).1 h1⟩
  · obtain ⟨s, hs0, hst⟩ := exists_between ht.1
    obtain ⟨u, htu, hu1⟩ := exists_between ht.2
    have h1 := (parts_iff ⟨hs0, hst.trans ht.2⟩ hF).2 ⟨_, ⟨t, ⟨hst, ht.2⟩, rfl⟩, hx⟩
    have h2 := (parts_iff ⟨ht.1.trans htu, hu1⟩ hF).1 ⟨_, ⟨t, ⟨ht.1, htu⟩, rfl⟩, hx⟩
    exact ⟨h1.mono (inter_subset_inter_left _ (image_mono (Ioo_subset_Ioo_right hst.le))),
      h2.mono (inter_subset_inter_left _ (image_mono (Ioo_subset_Ioo_left htu.le)))⟩
  · have h1 : (D.arc e '' Ioo τ 1 ∩ closure F).Nonempty := ⟨_, ⟨t, ⟨h, ht.2⟩, rfl⟩, hx⟩
    exact ⟨(parts_iff hτ hF).2 h1, h1⟩

end GraphDrawing

end TopComb
