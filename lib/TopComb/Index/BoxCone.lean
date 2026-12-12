module

public import TopComb.Index.Use
public import TopComb.Basic.Continuity

@[expose] public section

/-!
# The box complex of a cone over a graph

The cone `CG` over a graph `G` has one vertex more, adjacent to every vertex of `G`
(`TopComb.coneGraph`, on the vertex type `Option V` with `none` the apex). Its box complex
`B₀(CG)` is the suspension of `B₀(G)`, so `coind B₀(CG) ≥ coind B₀(G) + 1`
(`TopComb.BoxComplex.coindexGE_cone`). The map: a point `x = (y, s)` of `S^{n+1}` with
`y ∈ ℝ^{n+1}` goes to the point of `B₀(CG)` with mass proportional to `‖y‖ f(y/‖y‖)` on the
vertices of `B₀(G)`, to `s⁺` on the apex and to `s⁻` on its antipode (`suspensionPoint`).

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): Lemma 5.4.
-/

noncomputable section
open Set Topology Metric

namespace TopComb

/-- The cone `CG` over a graph `G`: the vertex `none` is adjacent to every vertex `some v`, and
`some v`, `some w` are adjacent when `v`, `w` are adjacent in `G`. -/
def coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some v, some w => G.Adj v w
  symm := ⟨by
    rintro (_ | v) (_ | w) h
    · exact h
    · exact trivial
    · exact trivial
    · exact SimpleGraph.Adj.symm (G := G) h⟩
  loopless := ⟨by
    rintro (_ | v) h
    · exact h
    · exact SimpleGraph.Adj.ne (G := G) h rfl⟩

section Cone

variable {V : Type*} (G : SimpleGraph V)

@[simp] theorem coneGraph_adj_none_some (v : V) : (coneGraph G).Adj none (some v) := trivial

@[simp] theorem coneGraph_adj_some_none (v : V) : (coneGraph G).Adj (some v) none := trivial

@[simp] theorem coneGraph_adj_some_some {v w : V} :
    (coneGraph G).Adj (some v) (some w) ↔ G.Adj v w := Iff.rfl

@[simp] theorem not_coneGraph_adj_none_none : ¬ (coneGraph G).Adj none none := id

end Cone

namespace BoxComplex
open Signed Examples

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The first `n + 1` coordinates of a point of `ℝ^{n+2}`. -/
def headPart {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => x i.castSucc

theorem continuous_headPart {n : ℕ} : Continuous (headPart (n := n)) := by
  unfold headPart
  fun_prop

theorem headPart_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 2))) :
    headPart (-x) = -headPart x := rfl

theorem norm_smul_inv_norm {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} (h : 0 < ‖y‖) :
    ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne'])

/-- `f(y/‖y‖)` for `y ≠ 0`, and `0` at the origin. -/
def radialDir {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Label V → ℝ :=
  if h : 0 < ‖y‖ then (f ⟨‖y‖⁻¹ • y, norm_smul_inv_norm h⟩).val else 0

/-- `‖y‖ f(y/‖y‖)`, and `0` at the origin. -/
def radialPart {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Label V → ℝ :=
  if 0 < ‖y‖ then ‖y‖ • radialDir f y else 0

theorem radialPart_of_pos {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (h : 0 < ‖y‖) :
    radialPart f y = ‖y‖ • (f ⟨‖y‖⁻¹ • y, norm_smul_inv_norm h⟩).val := by
  simp only [radialPart, radialDir, h, ite_true, dite_true]

theorem radialPart_of_not_pos {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (h : ¬ 0 < ‖y‖) : radialPart f y = 0 := by
  simp only [radialPart, h, ite_false]

theorem continuous_radialPart {n : ℕ} {f : Sphere n → FlagComplex.points (graph G)}
    (hf : Continuous f) : Continuous (radialPart f) := by
  rw [← continuousOn_univ]
  refine continuousOn_ite_pos_smul (C := 1) continuous_norm.continuousOn
    (fun _ _ => norm_nonneg _) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have hpos (y : {y : EuclideanSpace ℝ (Fin (n + 1)) | y ∈ univ ∧ 0 < ‖y‖}) : 0 < ‖y.val‖ :=
      y.2.2
    have hN : Continuous fun y : {y : EuclideanSpace ℝ (Fin (n + 1)) | y ∈ univ ∧ 0 < ‖y‖} =>
        (⟨‖y.val‖⁻¹ • y.val, norm_smul_inv_norm (hpos y)⟩ : Sphere n) :=
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun y => (hpos y).ne').smul
        continuous_subtype_val).subtype_mk _
    refine (continuous_subtype_val.comp (hf.comp hN)).congr fun y => ?_
    simp only [Function.comp_apply, domRestrict_apply, radialDir, hpos y, dite_true]
  · intro y _ h
    rw [radialDir, dite_eq_left h]
    set p := f ⟨‖y‖⁻¹ • y, norm_smul_inv_norm h⟩
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    rw [Real.norm_of_nonneg (p.property.1.1 l)]
    exact coord_le_one p.property.1 l

theorem radialPart_nonneg {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) (l : Label V) : 0 ≤ radialPart f y l := by
  by_cases h : 0 < ‖y‖
  · rw [radialPart_of_pos f h]
    exact mul_nonneg (norm_nonneg _) ((f _).property.1.1 l)
  · rw [radialPart_of_not_pos f h]
    exact le_rfl

theorem sum_radialPart {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ∑ l, radialPart f y l = ‖y‖ := by
  by_cases h : 0 < ‖y‖
  · rw [radialPart_of_pos f h]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (f _).property.1.2, mul_one]
  · rw [radialPart_of_not_pos f h]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact (le_antisymm (not_lt.mp h) (norm_nonneg _)).symm

theorem radialPart_compatible {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) {l m : Label V} (hl : radialPart f y l ≠ 0)
    (hm : radialPart f y m ≠ 0) : compatible G l m := by
  by_cases h : 0 < ‖y‖
  · rw [radialPart_of_pos f h] at hl hm
    exact (f _).property.2 l m (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hm)
  · rw [radialPart_of_not_pos f h] at hl
    exact (hl rfl).elim

theorem radialPart_neg {n : ℕ} {f : Sphere n → FlagComplex.points (graph G)}
    (hodd : ∀ x, f (-x) = involution G (f x)) (y : EuclideanSpace ℝ (Fin (n + 1))) (l : Label V) :
    radialPart f (-y) l = radialPart f y (Signed.flip V l) := by
  by_cases h : 0 < ‖y‖
  · have h' : 0 < ‖-y‖ := by rwa [norm_neg]
    rw [radialPart_of_pos f h, radialPart_of_pos f h']
    have e : (⟨‖-y‖⁻¹ • -y, norm_smul_inv_norm h'⟩ : Sphere n) =
        -⟨‖y‖⁻¹ • y, norm_smul_inv_norm h⟩ := by
      ext1
      simp only [norm_neg, smul_neg, coe_neg_sphere]
    rw [e, hodd]
    simp only [norm_neg, Pi.smul_apply, smul_eq_mul]
    rfl
  · have h' : ¬ 0 < ‖-y‖ := by rwa [norm_neg]
    rw [radialPart_of_not_pos f h, radialPart_of_not_pos f h']
    rfl

/-- The unnormalized point of `B₀(CG)` over `(y, s)`: `‖y‖ f(y/‖y‖)` on the vertices of `B₀(G)`,
`s⁺` on the apex and `s⁻` on its antipode. -/
def coneMass {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) : Label (Option V) → ℝ :=
  Sum.elim (fun o => o.elim (max s 0) fun v => radialPart f y (.inl v))
    (fun o => o.elim (max (-s) 0) fun v => radialPart f y (.inr v))

theorem head_last_ne_zero {n : ℕ} (x : Sphere (n + 1)) :
    0 < ‖headPart x.val‖ + |x.val (Fin.last _)| := by
  rcases (add_nonneg (norm_nonneg (headPart x.val)) (abs_nonneg (x.val (Fin.last _)))).lt_or_eq
    with h | h
  · exact h
  · exfalso
    have hn : ‖headPart x.val‖ = 0 :=
      le_antisymm (by linarith [abs_nonneg (x.val (Fin.last _))]) (norm_nonneg _)
    have h1 : headPart x.val = 0 := norm_eq_zero.mp hn
    have h2 : x.val (Fin.last _) = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (headPart x.val)]) (abs_nonneg _))
    have hx : x.val = 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using h2
      · have := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z j) h1
        simpa [headPart] using this
    have := x.property
    rw [hx, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this

theorem max_pos_neg_contra {s : ℝ} (h₁ : max s 0 ≠ 0) (h₂ : max (-s) 0 ≠ 0) : False := by
  rcases le_total s 0 with h | h
  · exact h₁ (max_eq_right h)
  · exact h₂ (max_eq_right (neg_nonpos.mpr h))

/-- The suspension of a map `S^n → B₀(G)` as a map `S^{n+1} → B₀(CG)`. -/
def suspensionPoint {n : ℕ} (f : Sphere n → FlagComplex.points (graph G)) (x : Sphere (n + 1)) :
    Label (Option V) → ℝ :=
  fun l => coneMass f (headPart x.val) (x.val (Fin.last _)) l /
    (‖headPart x.val‖ + |x.val (Fin.last _)|)

theorem suspensionPoint_mem {n : ℕ} (f : Sphere n → FlagComplex.points (graph G))
    (x : Sphere (n + 1)) : suspensionPoint f x ∈ FlagComplex.points (graph (coneGraph G)) := by
  have hD := head_last_ne_zero x
  set y := headPart x.val
  set s := x.val (Fin.last _)
  refine ⟨⟨fun l => ?_, ?_⟩, fun l m hl hm => ?_⟩
  · refine div_nonneg ?_ hD.le
    rcases l with (_ | v) | (_ | v)
    · exact le_max_right _ _
    · exact radialPart_nonneg f y _
    · exact le_max_right _ _
    · exact radialPart_nonneg f y _
  · simp only [suspensionPoint, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hD.ne', Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp only [coneMass, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
    have e := sum_radialPart f y
    rw [Fintype.sum_sum_type] at e
    rw [← max_zero_add_max_neg_zero_eq_abs_self s, ← e]
    ring
  · have hl' := (div_ne_zero_iff.mp hl).1
    have hm' := (div_ne_zero_iff.mp hm).1
    rcases l with (_ | v) | (_ | v) <;> rcases m with (_ | w) | (_ | w) <;>
      simp only [coneMass, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
        Option.elim_some] at hl' hm' <;>
      first
      | exact trivial
      | exact radialPart_compatible f y hl' hm'
      | exact (max_pos_neg_contra hl' hm').elim
      | exact (max_pos_neg_contra hm' hl').elim

/-- **Lemma 5.4 of arXiv:2106.14677**: `coind B₀(CG) ≥ coind B₀(G) + 1`. -/
theorem coindexGE_cone {n : ℕ} (h : CoindexGE (involution G) n) :
    CoindexGE (involution (coneGraph G)) (n + 1) := by
  obtain ⟨f, hodd⟩ := h
  have hcont : Continuous fun x : Sphere (n + 1) => suspensionPoint (⇑f) x := by
    refine continuous_pi fun l => ?_
    have hy : Continuous fun x : Sphere (n + 1) => headPart x.val :=
      continuous_headPart.comp continuous_subtype_val
    have hs : Continuous fun x : Sphere (n + 1) => x.val (Fin.last _) := by fun_prop
    have hR := continuous_radialPart f.continuous
    refine Continuous.div ?_ (by fun_prop) fun x => (head_last_ne_zero x).ne'
    rcases l with (_ | v) | (_ | v)
    · exact hs.max continuous_const
    · exact (continuous_apply (Sum.inl v : Label V)).comp (hR.comp hy)
    · exact hs.neg.max continuous_const
    · exact (continuous_apply (Sum.inr v : Label V)).comp (hR.comp hy)
  refine ⟨⟨fun x => ⟨suspensionPoint f x, suspensionPoint_mem f x⟩, hcont.subtype_mk _⟩,
    fun x => Subtype.ext (funext fun l => ?_)⟩
  change suspensionPoint f (-x) l = suspensionPoint f x (Signed.flip _ l)
  have hy : headPart (-x).val = -headPart x.val := by
    rw [coe_neg_sphere, headPart_neg]
  have hs : (-x).val (Fin.last _) = -x.val (Fin.last _) := by
    rw [coe_neg_sphere]; rfl
  simp only [suspensionPoint, hy, hs, norm_neg, abs_neg]
  congr 1
  rcases l with (_ | v) | (_ | v)
  · simp [coneMass, Signed.flip]
  · simp only [coneMass, Sum.elim_inl, Option.elim_some, radialPart_neg hodd]
    rfl
  · simp [coneMass, Signed.flip]
  · simp only [coneMass, Sum.elim_inr, Option.elim_some, radialPart_neg hodd]
    rfl

end BoxComplex

end TopComb
