module

public import TopComb.Planar.FiveColorPlane
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Examples of drawings

* `TopComb.GraphDrawing.ofSegments`: a simple graph drawn with straight edges.
* `TopComb.IsPlanarGraph.completeGraph_four`: `K₄` is planar, and with it the graphs with at most
  four vertices, for example the triangle (`TopComb.IsPlanarGraph.of_card_le_four`).
* `TopComb.isPlanarGraph_star`: the star with infinitely many leaves is planar.
* `TopComb.loopDrawing`: the graph with one vertex and one loop, drawn as the unit circle. It has
  two regions (`TopComb.ncard_regions_loopDrawing`), the Jordan curve theorem for this circle.
* `TopComb.GraphDrawing.ncard_regions_isTree`: every drawing of a finite tree has one region.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-- A multigraph with a drawing in `ℂ` is planar. -/
theorem GraphDrawing.isPlanar (D : GraphDrawing ends ℂ) : IsPlanar ends :=
  ⟨D.map (euclideanPlaneHomeomorph.symm : C(ℂ, EuclideanSpace ℝ (Fin 2)))
    euclideanPlaneHomeomorph.symm.injective⟩

/-- **Drawings with straight edges.** Let the vertices of the simple graph `G` be different points
of a real topological vector space such that no vertex lies in the interior of the segment of an
edge, and the interiors of the segments of different edges are disjoint. -/
def GraphDrawing.ofSegments {X : Type w} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] (G : SimpleGraph V) (p : V → X)
    (hp : Function.Injective p)
    (h₁ : ∀ a b v, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b))
    (h₂ : ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))) :
    GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) X where
  point := p
  arc e := ⟨fun t : I => AffineMap.lineMap (p (Quot.out e.1).1) (p (Quot.out e.1).2) (t : ℝ), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩
  point_injective := hp
  arc_ends e := by
    simp only [ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one]
    conv_rhs => rw [← Quot.out_eq e.1]
    rfl
  arc_injOn e := by
    intro s _ t _ hst
    have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      exact (congrArg (· ∈ G.edgeSet) (Quot.out_eq e.1)).mpr e.2
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (hp.ne hadj.ne) hst)
  arc_ne_point e t ht v h := by
    have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      exact (congrArg (· ∈ G.edgeSet) (Quot.out_eq e.1)).mpr e.2
    refine h₁ _ _ v hadj ?_
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ht, h⟩
  arc_ne_arc e e' he t ht t' ht' h := by
    have hadj (e : G.edgeSet) : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      exact (congrArg (· ∈ G.edgeSet) (Quot.out_eq e.1)).mpr e.2
    have h₃ := h₂ _ _ _ _ (hadj e) (hadj e') fun h =>
      he (Subtype.ext ((Quot.out_eq e.1).symm.trans (Eq.trans h (Quot.out_eq e'.1))))
    rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap] at h₃
    exact disjoint_left.1 h₃ ⟨t, ht, rfl⟩ ⟨t', ht', h.symm⟩

/-- The vertices of a drawing of `K₄`. -/
def pointsFour : Fin 4 → ℂ := ![0, 1, Complex.I, -1 - Complex.I]

/-- **`K₄` is planar**: a triangle and an interior point. -/
theorem IsPlanarGraph.completeGraph_four : IsPlanarGraph (⊤ : SimpleGraph (Fin 4)) := by
  have hseg (a b : Fin 4) (z : ℂ) (hz : z ∈ openSegment ℝ (pointsFour a) (pointsFour b)) :
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z.re = (1 - t) * (pointsFour a).re + t * (pointsFour b).re ∧
        z.im = (1 - t) * (pointsFour a).im + t * (pointsFour b).im := by
    rw [openSegment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht.1, ht.2, by simp, by simp⟩
  refine (GraphDrawing.ofSegments (X := ℂ) ⊤ pointsFour ?_ ?_ ?_).isPlanar
  · intro a b h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | (exfalso; norm_num [pointsFour] at h₁; done)
      | (exfalso; norm_num [pointsFour] at h₂)
  · intro a b v hab hv
    obtain ⟨t, h₀, h₁, h₂, h₃⟩ := hseg a b _ hv
    fin_cases a <;> fin_cases b <;>
      first
      | exact hab rfl
      | (fin_cases v <;>
          first
          | (norm_num [pointsFour] at h₂; done)
          | (norm_num [pointsFour] at h₃; done)
          | (norm_num [pointsFour] at h₂; linarith)
          | (norm_num [pointsFour] at h₃; linarith))
  · intro a b c d hab hcd hne
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨t, h₀, h₁, h₂, h₃⟩ := hseg a b _ hz
    obtain ⟨s, h₀', h₁', h₂', h₃'⟩ := hseg c d _ hz'
    rw [h₂] at h₂'
    rw [h₃] at h₃'
    clear hz hz' h₂ h₃
    fin_cases a <;> fin_cases b <;>
      first
      | exact hab rfl
      | (fin_cases c <;> fin_cases d <;>
          first
          | exact hcd rfl
          | exact hne rfl
          | exact hne (Sym2.eq_swap (a := _) (b := _))
          | (norm_num [pointsFour] at h₂'; done)
          | (norm_num [pointsFour] at h₃'; done)
          | (norm_num [pointsFour] at h₂'; linarith)
          | (norm_num [pointsFour] at h₃'; linarith)
          | (norm_num [pointsFour] at h₂' h₃'; linarith))

/-- **Simple graphs with at most four vertices are planar**, for example the triangle. -/
theorem IsPlanarGraph.of_card_le_four [Finite V] (hV : Nat.card V ≤ 4) (G : SimpleGraph V) :
    IsPlanarGraph G := by
  let e : V ↪ Fin 4 := (Finite.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  exact completeGraph_four.of_hom (G' := G) ⟨e, fun h => e.injective.ne h.ne⟩ e.injective

/-- **The star with infinitely many leaves is planar**: the centre is `0`, and the leaf `k` is
`1 + k i`. -/
theorem isPlanarGraph_star : IsPlanarGraph
    (SimpleGraph.fromRel fun a (_ : Option ℕ) => a = none) := by
  let p : Option ℕ → ℂ := fun a => a.elim 0 fun k => 1 + k * Complex.I
  have hseg (a b : Option ℕ) (hab : (SimpleGraph.fromRel fun a (_ : Option ℕ) => a = none).Adj a b)
      (z : ℂ) (hz : z ∈ openSegment ℝ (p a) (p b)) :
      ∃ (k : ℕ) (t : ℝ), s(a, b) = s(none, some k) ∧ 0 < t ∧ t < 1 ∧ z.re = t ∧ z.im = t * k := by
    obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    have key (k : ℕ) (hz : z ∈ openSegment ℝ (p none) (p (some k))) :
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z.re = t ∧ z.im = t * k := by
      rw [openSegment_eq_image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact ⟨t, ht.1, ht.2, by simp [p], by simp [p]⟩
    rcases h with rfl | rfl
    · rcases b with _ | k
      · exact (hne rfl).elim
      · obtain ⟨t, ht⟩ := key k hz
        exact ⟨k, t, rfl, ht⟩
    · rcases a with _ | k
      · exact (hne rfl).elim
      · obtain ⟨t, ht⟩ := key k (openSegment_symm ℝ (p none) _ ▸ hz)
        exact ⟨k, t, Sym2.eq_swap, ht⟩
  refine (GraphDrawing.ofSegments (X := ℂ) _ p ?_ ?_ ?_).isPlanar
  · rintro (_ | k) (_ | l) h
    · rfl
    · simpa [p] using congrArg Complex.re h
    · simpa [p] using congrArg Complex.re h
    · have := congrArg Complex.im h
      simp only [p, Option.elim_some, Complex.add_im, Complex.one_im, Complex.mul_im,
        Complex.natCast_re, Complex.I_im, mul_one, Complex.natCast_im, Complex.I_re, mul_zero,
        add_zero, zero_add, Nat.cast_inj] at this
      rw [this]
  · rintro a b (_ | l) hab hv <;> obtain ⟨k, t, -, h₀, h₁, h₂, -⟩ := hseg a b hab _ hv
    · exact h₀.ne (by simpa [p] using h₂)
    · exact h₁.ne' (by simpa [p] using h₂)
  · intro a b c d hab hcd hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨k, t, h, h₀, -, h₂, h₃⟩ := hseg a b hab _ hz
    obtain ⟨l, s, h', -, -, h₂', h₃'⟩ := hseg c d hcd _ hz'
    obtain rfl : t = s := h₂.symm.trans h₂'
    have : (k : ℝ) = l := mul_left_cancel₀ h₀.ne' (h₃.symm.trans h₃')
    rw [h, h', Nat.cast_injective this]

/-! ### One vertex with a loop -/

/-- **The graph with one vertex and one loop**, drawn as the unit circle. -/
def loopDrawing : GraphDrawing (fun _ : Unit => s((), ())) ℂ where
  point _ := 1
  arc _ := ⟨fun t : I => Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), by fun_prop⟩
  point_injective _ _ _ := rfl
  arc_ends _ := by simp
  arc_injOn _ := by
    intro s hs t ht hst
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
    have h₁ : ((s : ℝ) : ℂ) = (t : ℝ) + n :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    have h₁ : (s : ℝ) = t + n := by exact_mod_cast h₁
    have hs₀ : (0 : ℝ) < s := hs.1
    have hs₁ : (s : ℝ) < 1 := hs.2
    have ht₀ : (0 : ℝ) < t := ht.1
    have ht₁ : (t : ℝ) < 1 := ht.2
    have h₂ : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have h₃ : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    obtain rfl : n = 0 := by lia
    exact Subtype.ext (by simpa using h₁)
  arc_ne_point _ t ht _ h := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have h₁ : ((t : ℝ) : ℂ) = n :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    have h₁ : (t : ℝ) = n := by exact_mod_cast h₁
    have ht₀ : (0 : ℝ) < t := ht.1
    have ht₁ : (t : ℝ) < 1 := ht.2
    have h₂ : 0 < n := by exact_mod_cast h₁ ▸ ht₀
    have h₃ : n < 1 := by exact_mod_cast h₁ ▸ ht₁
    lia
  arc_ne_arc _ _ h := (h rfl).elim

/-- The unit circle divides the plane into two regions. -/
theorem ncard_regions_loopDrawing : (loopDrawing.regions univ).ncard = 2 := by
  have h := (loopDrawing.ncard_regions_of_connected (.refl ℂ) ?_).2
  · simp at h
    lia
  · exact ⟨fun _ _ => .refl _⟩

/-- **Every drawing of a finite tree has one region.** -/
theorem GraphDrawing.ncard_regions_isTree {X : Type w} [TopologicalSpace X] [Finite V]
    (h : X ≃ₜ ℂ) {G : SimpleGraph V} (hG : G.IsTree)
    (D : GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) X) : (D.regions univ).ncard = 1 := by
  classical
  have := Fintype.ofFinite V
  have h₁ := (D.ncard_regions_of_connected h (by
    rw [edgeGraph_val_univ]
    exact hG.connected)).2
  have h₂ := hG.card_edgeFinset
  rw [← ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card] at h₂
  rw [Nat.card_coe_set_eq] at h₁
  lia

end TopComb
