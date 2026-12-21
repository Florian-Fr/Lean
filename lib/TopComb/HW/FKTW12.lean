module

public import TopComb.HW.FKTConeNbhd
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# Step B of Weber's theorem: the neighbourhood of a common face and its join form (W1, W2)

Weber's proof of Prop. 7 ([We67, §6])
uses a ball `N` around the image of the common face `σ^r` (a derived neighbourhood of `f σ^r` mod
`f ∂σ^r`) with `∂N ≅ f(∂σ^r) * S^{m-r-1}`, whose preimage in `σ^p` is the cone from the
barycentre, and the join form `f(st σ^r) ∩ ∂N = f(lk σ^r) * f(∂σ^r)`, for which Weber used
Lickorish's cone unknotting. Here the common face is a simplex `γ` of a triangulation `L` on which
`f` is affine (so that Lickorish's theorem is not needed), and `N` is explicit: the free sum of
the shrunken image simplex `Δ_λ = c + λ (f γ - c)` (`c = f b`, `b` the barycentre of `γ`) and a
small cube in a complementary plane.

* `IsGaugeAt c G`, `FarCond`: a gauge about `c`; the faces of `L` not containing `b` are mapped
  outside `{G ≤ 1}`.
* `exists_cone_of_gauge` (W1, the pull-back): the part of `X` mapped into `{G ≤ 1}` is the cone
  from `b` over the part mapped to `{G = 1}`, and `f` is radial on it.
* `TubeFrame a m`, `exists_tubeFrame`: barycentric coordinates `μ` of the plane of the simplex
  with vertices `a i`, and `m` transversal coordinates `ω`, `m + #ι = d + 1`.
* `TubeFrame.gauge λ δ`: the gauge of `N`; `TubeFrame.isGaugeAt`; `TubeFrame.gauge_eq_one_iff`:
  `∂N` is the join of `∂Δ_λ` (`TubeFrame.base`) and the cube sphere `TubeFrame.link`
  (`TubeFrame.bijOn_link`: `ω` maps it onto the sphere of radius `δ` in `ℝ^m`).
* `exists_tube_nbhd` (W1): for `δ` small, the far condition holds and the part of `X` mapped into
  `N` is a cone from `b`; `gauge_le_one_iff_mem_homothety`, `gauge_eq_one_iff_mem_homothety`:
  `N ∩ f(γ) = f(γ_λ)` and `∂N ∩ f(γ) = f(∂γ_λ)`. `exists_tube_nbhd_of_weber`: in the situation of
  Prop. 7. `slice_cone`: Weber's slice `b * conv (s ∖ γ)` is a cone from `b` as well.
* `join_form` (W2): for a simplex `s ⊇ γ`, the points of `s` mapped to `∂N` form the join of those
  of `γ` (`f(∂γ_λ)`) and the link part (the points of `s` mapped to the cube sphere);
  `join_form_of_mem`: every point of `X` mapped to `∂N` lies in such a join; `bijOn_linkMap`: the
  link part of `s` is the radial lift of the link `conv (s ∖ γ)` of `γ` in `s`.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {d : ℕ}

/-! ### Weights on a simplex -/

section Weights

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- **The first zero along a segment of weights.** Let `β ≥ 0` on `s` and `ζ e < β e` for some
`e ∈ s`. At `t₀ = min {β e / (β e - ζ e) | ζ e < β e}` all weights `β + t₀ (ζ - β)` are
nonnegative on `s`, and the one at the minimizing `e₀` vanishes. -/
theorem exists_first_zero {s : Finset E} {β ζ : E → ℝ} (hβ : ∀ e ∈ s, 0 ≤ β e)
    (hD : ∃ e ∈ s, ζ e < β e) :
    ∃ e₀ ∈ s, ζ e₀ < β e₀ ∧
      (∀ e ∈ s, ∀ e' ∈ s, ζ e' < β e' → β e₀ / (β e₀ - ζ e₀) ≤ β e' / (β e' - ζ e')) ∧
      (∀ e ∈ s, 0 ≤ β e + β e₀ / (β e₀ - ζ e₀) * (ζ e - β e)) ∧
      β e₀ + β e₀ / (β e₀ - ζ e₀) * (ζ e₀ - β e₀) = 0 := by
  classical
  set D := s.filter fun e => ζ e < β e
  have hDne : D.Nonempty := by
    obtain ⟨e, he, h⟩ := hD
    exact ⟨e, Finset.mem_filter.2 ⟨he, h⟩⟩
  obtain ⟨e₀, he₀D, hmin⟩ := Finset.exists_min_image D (fun e => β e / (β e - ζ e)) hDne
  obtain ⟨he₀, hlt₀⟩ := Finset.mem_filter.1 he₀D
  have hpos₀ : 0 < β e₀ - ζ e₀ := by linarith
  have hX0 : 0 ≤ β e₀ / (β e₀ - ζ e₀) := div_nonneg (hβ e₀ he₀) hpos₀.le
  refine ⟨e₀, he₀, hlt₀, fun _ _ e' he' hlt => hmin e' (Finset.mem_filter.2 ⟨he', hlt⟩),
    fun e he => ?_, ?_⟩
  · by_cases hlt : ζ e < β e
    · have h1 := hmin e (Finset.mem_filter.2 ⟨he, hlt⟩)
      have hpos : 0 < β e - ζ e := by linarith
      rw [le_div_iff₀ hpos] at h1
      nlinarith
    · have : 0 ≤ β e₀ / (β e₀ - ζ e₀) * (ζ e - β e) := mul_nonneg hX0 (by linarith)
      linarith [hβ e he]
  · rw [show ζ e₀ - β e₀ = -(β e₀ - ζ e₀) by ring, mul_neg, div_mul_cancel₀ _ hpos₀.ne']
    ring

/-- A sum of weights against a point, as a sum over the coefficients of a linear combination. -/
theorem lineMap_sum (s : Finset E) (β α : E → ℝ) (l : ℝ) :
    AffineMap.lineMap (∑ e ∈ s, β e • e) (∑ e ∈ s, α e • e) l =
      ∑ e ∈ s, (β e + l * (α e - β e)) • e := by
  rw [AffineMap.lineMap_apply_module', ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sub_smul, smul_smul, ← add_smul, add_comm]

/-- A point of `conv s` with a weight vector supported in `s.erase e₀`. -/
theorem mem_convexHull_erase [DecidableEq E] {s : Finset E} {c : E → ℝ} {e₀ : E}
    (hc0 : ∀ e ∈ s, 0 ≤ c e) (hc1 : ∑ e ∈ s, c e = 1) (hce : c e₀ = 0) :
    ∑ e ∈ s, c e • e ∈ convexHull ℝ ((s.erase e₀ : Finset E) : Set E) := by
  classical
  rw [Finset.mem_convexHull']
  refine ⟨c, fun e he => hc0 e (Finset.mem_of_mem_erase he), ?_, ?_⟩
  · rw [Finset.sum_erase s hce, hc1]
  · rw [Finset.sum_erase s (by rw [hce, zero_smul])]

/-- If `b` has weight `β e₀ > 0` on the vertex `e₀` of an affinely independent `s`, then `b` is not
in the opposite face. -/
theorem not_mem_convexHull_erase [DecidableEq E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {β : E → ℝ} (hβ1 : ∑ e ∈ s, β e = 1) {e₀ : E}
    (he₀ : e₀ ∈ s) (hβe₀ : 0 < β e₀) :
    ∑ e ∈ s, β e • e ∉ convexHull ℝ ((s.erase e₀ : Finset E) : Set E) := by
  classical
  intro hmem
  obtain ⟨β', -, hβ's, hβ'1, hβ'b⟩ := exists_weights hmem
  have h0 : β' e₀ = 0 := hβ's e₀ (Finset.notMem_erase e₀ s)
  have hsum : ∑ e ∈ s, β' e = ∑ e ∈ s, β e := by rw [← Finset.sum_erase s h0, hβ'1, hβ1]
  have hcomb : ∑ e ∈ s, β' e • e = ∑ e ∈ s, β e • e := by
    rw [← Finset.sum_erase s (by rw [h0, zero_smul]), hβ'b]
  have := hs.eq_of_sum_eq_sum_subtype hsum hcomb e₀ he₀
  linarith

/-- **The exit face.** For `b, x` in a simplex `conv s`, `x ≠ b`, the ray from `b` through `x`
leaves `conv s` at some `lineMap b x l`, `l ≥ 1`, in a face `conv (s.erase e)` not containing
`b`. -/
theorem exists_exit_face [DecidableEq E] {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {b x : E} (hb : b ∈ convexHull ℝ (s : Set E)) (hx : x ∈ convexHull ℝ (s : Set E))
    (hxb : x ≠ b) :
    ∃ l : ℝ, 1 ≤ l ∧ ∃ e ∈ s,
      AffineMap.lineMap b x l ∈ convexHull ℝ ((s.erase e : Finset E) : Set E) ∧
        b ∉ convexHull ℝ ((s.erase e : Finset E) : Set E) := by
  obtain ⟨β, hβ0, -, hβ1, rfl⟩ := exists_weights hb
  obtain ⟨α, hα0, -, hα1, rfl⟩ := exists_weights hx
  have hD : ∃ e ∈ s, α e < β e := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have h0 : ∀ e ∈ s, α e - β e = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun e he => sub_nonneg.2 (h e he)).1 ?_
      rw [Finset.sum_sub_distrib, hα1, hβ1, sub_self]
    exact hxb (Finset.sum_congr rfl fun e he => by rw [sub_eq_zero.1 (h0 e he)])
  obtain ⟨e₀, he₀, hlt, -, hnn, hzero⟩ := exists_first_zero (fun e _ => hβ0 e) hD
  have hpos : 0 < β e₀ - α e₀ := by linarith
  refine ⟨β e₀ / (β e₀ - α e₀), ?_, e₀, he₀, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]; linarith [hα0 e₀]
  · rw [lineMap_sum]
    refine mem_convexHull_erase hnn ?_ hzero
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hα1, hβ1]
    ring
  · exact not_mem_convexHull_erase hs hβ1 he₀ (by linarith [hα0 e₀])

end Weights

/-! ### Gauges and cones -/

/-- `G` is a gauge about `c`: continuous, nonnegative, vanishing only at `c`, and positively
homogeneous along the rays from `c`. -/
structure IsGaugeAt (c : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) : Prop where
  continuous : Continuous G
  nonneg : ∀ y, 0 ≤ G y
  eq_of_eq_zero : ∀ y, G y = 0 → y = c
  lineMap : ∀ y, ∀ t : ℝ, 0 ≤ t → G (AffineMap.lineMap c y t) = t * G y

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The far condition**: the points of `X` in the simplices of `L` not containing `b` are mapped
outside `{G ≤ 1}`. -/
def FarCond (L : SimplicialComplex ℝ E) (f : E → Fin d → ℝ) (X : Set E) (b : E)
    (G : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ s ∈ L.faces, b ∉ convexHull ℝ (s : Set E) → ∀ y ∈ convexHull ℝ (s : Set E), y ∈ X →
    1 < G (f y)

/-- An affine map on `conv s` is radial on the segments from `b ∈ conv s`. -/
theorem radial_of_affOn {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {s : Finset E} (hs : s ∈ L.faces) {b x : E} (hb : b ∈ convexHull ℝ (s : Set E))
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t := by
  intro t ht
  obtain ⟨A, hA⟩ := hf s hs
  rw [hA ((convex_convexHull ℝ _).lineMap_mem hb hx ht), AffineMap.apply_lineMap, ← hA hb,
    ← hA hx]

/-- **The boundary point on a ray.** If `f` is affine on `conv s ∋ b`, `conv s ⊆ X` and the far
condition holds, then every `x ∈ conv s`, `x ≠ b`, with `G (f x) ≤ 1` lies on the segment from `b`
to a point `y ∈ conv s` with `G (f y) = 1`. -/
theorem exists_gauge_boundary_point {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) {X : Set E} {b : E} {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt (f b) G)
    (hinj : ∀ x ∈ X, f x = f b → x = b) (hfar : FarCond L f X b G) {s : Finset E}
    (hs : s ∈ L.faces) (hbs : b ∈ convexHull ℝ (s : Set E))
    (hsX : convexHull ℝ (s : Set E) ⊆ X) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxG : G (f x) ≤ 1) (hxb : x ≠ b) :
    ∃ y ∈ convexHull ℝ (s : Set E), G (f y) = 1 ∧
      ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y t := by
  classical
  obtain ⟨l, hl1, e₀, -, hy₁, hb₁⟩ := exists_exit_face (L.indep hs) hbs hx hxb
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl1
  set y₁ := AffineMap.lineMap b x l with hy₁def
  have hy₁s : y₁ ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset e₀ s)) hy₁
  have herase : s.erase e₀ ∈ L.faces := by
    refine L.down_closed hs (Finset.erase_subset e₀ s) ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hy₁
    exact hy₁
  have hfar₁ : 1 < G (f y₁) := hfar _ herase hb₁ y₁ hy₁ (hsX hy₁s)
  obtain ⟨A, hA⟩ := hf s hs
  -- along the ray inside `conv s`, `G ∘ f` is linear
  have hlin : ∀ t, 0 ≤ t → t ≤ l → AffineMap.lineMap b x t ∈ convexHull ℝ (s : Set E) ∧
      G (f (AffineMap.lineMap b x t)) = t * G (f x) := by
    intro t ht0 htl
    have heq : AffineMap.lineMap b x t = AffineMap.lineMap b y₁ (t / l) := by
      rw [hy₁def, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hl0.ne']
    have hmem : AffineMap.lineMap b x t ∈ convexHull ℝ (s : Set E) := by
      rw [heq]
      exact (convex_convexHull ℝ _).lineMap_mem hbs hy₁s
        ⟨div_nonneg ht0 hl0.le, (div_le_one hl0).2 htl⟩
    refine ⟨hmem, ?_⟩
    rw [hA hmem, AffineMap.apply_lineMap, ← hA hbs, ← hA hx]
    exact hG.lineMap _ t ht0
  have hfx : f x ≠ f b := fun h => hxb (hinj x (hsX hx) h)
  have hGpos : 0 < G (f x) :=
    lt_of_le_of_ne (hG.nonneg _) fun h => hfx (hG.eq_of_eq_zero _ h.symm)
  have hfar' := hfar₁
  rw [(hlin l hl0.le le_rfl).2] at hfar'
  set t₀ := 1 / G (f x) with ht₀
  have ht₀1 : 1 ≤ t₀ := by rw [ht₀, le_div_iff₀ hGpos, one_mul]; exact hxG
  have ht₀l : t₀ ≤ l := by rw [ht₀, div_le_iff₀ hGpos]; exact hfar'.le
  obtain ⟨hy₀s, hy₀G⟩ := hlin t₀ (by linarith) ht₀l
  refine ⟨AffineMap.lineMap b x t₀, hy₀s, by rw [hy₀G, ht₀, one_div, inv_mul_cancel₀ hGpos.ne'],
    G (f x), ⟨hGpos, hxG⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right, ht₀, mul_one_div_cancel hGpos.ne',
    AffineMap.lineMap_apply_one]

/-- **W1, the pull-back as a cone.** Let `f` be affine on the simplices of `L`, `X ⊆ |L|` a union
of closed simplices, `G` a gauge about `f b`, `b` the only point of `X` mapped to `f b`, and let
the far condition hold. Then every `x ∈ X` with `G (f x) ≤ 1` lies in a simplex `conv s ⊆ X`
containing `b`, `f` is radial on `[b, x]`, and `x` lies on a segment from `b` to a point of
`conv s` mapped to `{G = 1}`. -/
theorem exists_cone_of_gauge {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {X : Set E} (hX : PLGen.IsSubOf L X) (hXL : X ⊆ L.space) {b : E} {G : (Fin d → ℝ) → ℝ}
    (hG : IsGaugeAt (f b) G) (hinj : ∀ x ∈ X, f x = f b → x = b) (hfar : FarCond L f X b G) :
    ∀ x ∈ X, G (f x) ≤ 1 →
      ∃ s ∈ L.faces, b ∈ convexHull ℝ (s : Set E) ∧ x ∈ convexHull ℝ (s : Set E) ∧
        convexHull ℝ (s : Set E) ⊆ X ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t) ∧
        (x ≠ b → ∃ y ∈ convexHull ℝ (s : Set E), G (f y) = 1 ∧
          ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y t) := by
  intro x hxX hxG
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hXL hxX)
  have hxs' := intrinsicInterior_subset hxs
  have hbs : b ∈ convexHull ℝ (s : Set E) := by
    by_contra hbs
    exact absurd hxG (not_le.2 (hfar s hs hbs x hxs' hxX))
  have hsX : convexHull ℝ (s : Set E) ⊆ X := hX s hs ⟨x, hxs, hxX⟩
  exact ⟨s, hs, hbs, hxs', hsX, radial_of_affOn hf hs hbs hxs', fun hxb =>
    exists_gauge_boundary_point hf hG hinj hfar hs hbs hsX hxs' hxG hxb⟩

end Cone

/-! ### Frames -/

section Frame

/-- An affine map on a combination with weights of sum `1`. -/
theorem affineMap_sum_smul {P V : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup V]
    [Module ℝ V] (A : P →ᵃ[ℝ] V) {κ : Type*} (t : Finset κ) (w : κ → ℝ) (p : κ → P)
    (hw : ∑ i ∈ t, w i = 1) : A (∑ i ∈ t, w i • p i) = ∑ i ∈ t, w i • A (p i) := by
  have h1 := Finset.affineCombination_eq_linear_combination t p w hw
  have h2 := Finset.affineCombination_eq_linear_combination t (A ∘ p) w hw
  simp only [Function.comp_apply] at h2
  rw [← h1, ← h2, Finset.map_affineCombination _ _ _ hw]

/-- **A frame for Weber's neighbourhood** of the simplex with vertices `a i` in `ℝ^d`: affine
functions `μ i` (the barycentric coordinates of the projection to the plane of the simplex) and
`m` transversal coordinates `ω`, which together determine a point; `m + #ι = d + 1`. -/
structure TubeFrame {ι : Type*} [Fintype ι] (a : ι → Fin d → ℝ) (m : ℕ) where
  /-- barycentric coordinates of the projection to the plane of the simplex -/
  μ : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ
  /-- transversal coordinates -/
  ω : (Fin d → ℝ) →ᵃ[ℝ] (Fin m → ℝ)
  sum_μ : ∀ y, ∑ i, μ i y = 1
  μ_self : ∀ i, μ i (a i) = 1
  μ_ne : ∀ i j, i ≠ j → μ i (a j) = 0
  ω_vertex : ∀ i, ω (a i) = 0
  eq_of_coords : ∀ y y', (∀ i, μ i y = μ i y') → ω y = ω y' → y = y'
  exists_of : ∀ w, ∃ y, (∀ i, μ i y = (Fintype.card ι : ℝ)⁻¹) ∧ ω y = w
  card_eq : m + Fintype.card ι = d + 1

/-- **Frames exist** for affinely independent vertices (extend them to an affine basis). -/
theorem exists_tubeFrame {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}
    (ha : AffineIndependent ℝ a) : ∃ m, Nonempty (TubeFrame a m) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top ha.range
  have : Finite t := (finiteDimensional_iff_finite ℝ hti).mp inferInstance
  let _ : Fintype t := Fintype.ofFinite t
  let B : AffineBasis t ℝ (Fin d → ℝ) :=
    ⟨((↑) : t → Fin d → ℝ), hti, by rw [Subtype.range_coe]; exact htop⟩
  have hB : ∀ u, B u = u.1 := fun u => rfl
  let j : ι → t := fun i => ⟨a i, hst (Set.mem_range_self i)⟩
  have hj : Function.Injective j := fun i i' h => ha.injective (congrArg Subtype.val h)
  let T' := {u : t // u.1 ∉ Set.range a}
  let eT := Fintype.equivFin T'
  set m := Fintype.card T' with hm
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hjbij : Function.Bijective
      (fun i => (⟨j i, Set.mem_range_self i⟩ : {u : t // u.1 ∈ Set.range a})) := by
    refine ⟨fun i i' h => hj (congrArg Subtype.val h), ?_⟩
    rintro ⟨u, i, hi⟩
    exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
  -- a sum over `t` splits into the vertices and the transversal points
  have hsplit : ∀ g : t → ℝ, ∑ u, g u = ∑ i, g (j i) + ∑ k : Fin m, g (eT.symm k).1 := by
    intro g
    rw [← Fintype.sum_subtype_add_sum_subtype (fun u : t => u.1 ∈ Set.range a) g]
    congr 1
    · exact (Fintype.sum_bijective _ hjbij _ _ fun i => rfl).symm
    · exact (Equiv.sum_comp eT.symm (fun u : T' => g u.1)).symm
  have hcj : ∀ i i', B.coord (j i) (a i') = if i = i' then 1 else 0 := by
    intro i i'
    have := B.coord_apply (j i) (j i')
    rw [hB] at this
    simpa [hj.eq_iff] using this
  have hcT : ∀ (k : Fin m) i, B.coord (eT.symm k).1 (a i) = 0 := by
    intro k i
    have hne : (eT.symm k).1 ≠ j i := fun h =>
      (eT.symm k).2 (by rw [h]; exact Set.mem_range_self i)
    have := B.coord_apply_ne hne
    rwa [hB] at this
  let ω : (Fin d → ℝ) →ᵃ[ℝ] (Fin m → ℝ) := AffineMap.pi fun k => B.coord (eT.symm k).1
  let sumL : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ k, w k
      map_add' := fun w w' => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum] }
  let S : (Fin d → ℝ) →ᵃ[ℝ] ℝ := sumL.toAffineMap.comp ω
  have hS : ∀ y, S y = ∑ k, B.coord (eT.symm k).1 y := fun y => rfl
  let μ : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i => B.coord (j i) + n⁻¹ • S
  have hμ : ∀ i y, μ i y = B.coord (j i) y + n⁻¹ * ∑ k, B.coord (eT.symm k).1 y := fun i y => by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hS]
  have hSa : ∀ i, ∑ k, B.coord (eT.symm k).1 (a i) = 0 := fun i =>
    Finset.sum_eq_zero fun k _ => hcT k i
  refine ⟨m, ⟨⟨μ, ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro y
    simp only [hμ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn, mul_inv_cancel_left₀ hn0, ← hsplit (fun u => B.coord u y), B.sum_coord_apply_eq_one]
  · intro i
    rw [hμ, hcj, hSa]
    simp
  · intro i i' hii'
    rw [hμ, hcj, hSa]
    simp [hii']
  · intro i
    funext k
    exact hcT k i
  · intro y y' hμy hωy
    have hωk : ∀ k, B.coord (eT.symm k).1 y = B.coord (eT.symm k).1 y' := fun k =>
      congrFun hωy k
    have hsum : ∑ k, B.coord (eT.symm k).1 y = ∑ k, B.coord (eT.symm k).1 y' :=
      Finset.sum_congr rfl fun k _ => hωk k
    refine B.ext_elem fun u => ?_
    by_cases hu : u.1 ∈ Set.range a
    · obtain ⟨i, hi⟩ := hu
      have hu' : u = j i := Subtype.ext hi.symm
      have := hμy i
      rw [hμ, hμ, hsum] at this
      rw [hu']
      linarith
    · have := hωk (eT ⟨u, hu⟩)
      simpa using this
  · intro w
    let wt : t → ℝ := fun u =>
      if h : u.1 ∈ Set.range a then (1 - ∑ k, w k) / n else w (eT ⟨u, h⟩)
    have hwt_j : ∀ i, wt (j i) = (1 - ∑ k, w k) / n := fun i => by
      simp [wt, j]
    have hwt_T : ∀ k, wt (eT.symm k).1 = w k := fun k => by
      have h := (eT.symm k).2
      simp only [wt]
      rw [dite_eq_right_of_eq_false (eq_false h)]
      simp
    have hwt1 : ∑ u, wt u = 1 := by
      rw [hsplit]
      simp only [hwt_j, hwt_T, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hn]
      field_simp
      ring
    refine ⟨Finset.univ.affineCombination ℝ B wt, fun i => ?_, ?_⟩
    · rw [hμ, B.coord_apply_combination_of_mem (Finset.mem_univ _) hwt1]
      simp only [B.coord_apply_combination_of_mem (Finset.mem_univ _) hwt1, hwt_j, hwt_T]
      field_simp
      ring
    · funext k
      simp only [ω, AffineMap.pi_apply, B.coord_apply_combination_of_mem (Finset.mem_univ _) hwt1,
        hwt_T]
  · have hcard : Fintype.card t = d + 1 := by
      rw [B.card_eq_finrank_add_one, Module.finrank_fin_fun]
    have hsub : Fintype.card {u : t // u.1 ∈ Set.range a} = Fintype.card ι :=
      (Fintype.card_of_bijective hjbij).symm
    rw [hm, Fintype.card_subtype_compl, hsub, ← hcard]
    have : Fintype.card ι ≤ Fintype.card t := by
      rw [← hsub]; exact Fintype.card_subtype_le _
    omega

end Frame

/-! ### The gauge of Weber's neighbourhood -/

/-- The join of two sets in a vector space, with the convention `A * ∅ = A`: the points of `A`,
of `B`, and of the segments from `A` to `B`. -/
def joinSet {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : Set V) : Set V :=
  A ∪ B ∪ ⋃ x ∈ A, ⋃ z ∈ B, segment ℝ x z

/-- The barycentre of the points `a i`. -/
def vcentre {ι : Type*} [Fintype ι] (a : ι → Fin d → ℝ) : Fin d → ℝ :=
  ∑ i, (Fintype.card ι : ℝ)⁻¹ • a i

/-- An affine map on `p + (y - q)`. -/
theorem affineMap_add_sub {P V : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup V]
    [Module ℝ V] (A : P →ᵃ[ℝ] V) (p y q : P) : A (p + (y - q)) = A p + (A y - A q) := by
  have h := A.map_vadd p (y - q)
  rw [vadd_eq_add, ← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, vadd_eq_add] at h
  rw [add_comm p, h, add_comm, vsub_eq_sub]

/-- A finite `sup'` commutes with multiplication by a nonnegative constant. -/
theorem sup'_mul_left {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : s.sup' hs (fun i => t * g i) = t * s.sup' hs g := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi =>
    mul_le_mul_of_nonneg_left (Finset.le_sup' g hi) ht) ?_
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_sup' hs g
  rw [hgi]
  exact Finset.le_sup' (fun i => t * g i) hi

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

/-- The projection to the plane of the simplex along the transversal coordinates. -/
def proj (y : Fin d → ℝ) : Fin d → ℝ := ∑ i, Φ.μ i y • a i

/-- The simplex part of the gauge: `Δ_λ = {gaugeP λ ≤ 1}` in the plane of the simplex. -/
def gaugeP (lam : ℝ) (y : Fin d → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i => 1 - (Fintype.card ι : ℝ) * Φ.μ i y) / lam

/-- **The gauge of Weber's neighbourhood** `N = {gauge λ δ ≤ 1}`: the free sum of the simplex
shrunk by `λ` about its barycentre and the cube of radius `δ` in the transversal coordinates. -/
def gauge (lam δ : ℝ) (y : Fin d → ℝ) : ℝ := Φ.gaugeP lam y + ‖Φ.ω y‖ / δ

/-- The shrunken boundary `∂Δ_λ` of the simplex (the base of the join `∂N`). -/
def base (lam : ℝ) : Set (Fin d → ℝ) := {y | Φ.ω y = 0 ∧ Φ.gaugeP lam y = 1}

/-- The sphere `S^{m-1}` of the join `∂N`: the boundary of the cube of radius `δ` in the
transversal plane through the barycentre. -/
def link (δ : ℝ) : Set (Fin d → ℝ) :=
  {z | (∀ i, Φ.μ i z = (Fintype.card ι : ℝ)⁻¹) ∧ ‖Φ.ω z‖ = δ}

theorem card_ne_zero : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

omit [Nonempty ι] in
theorem μ_sum_smul (w : ι → ℝ) (hw : ∑ i, w i = 1) (i : ι) :
    Φ.μ i (∑ j, w j • a j) = w i := by
  classical
  rw [affineMap_sum_smul _ _ _ _ hw, Finset.sum_eq_single i]
  · rw [Φ.μ_self, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [Φ.μ_ne i j (Ne.symm hji), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Nonempty ι] in
theorem ω_sum_smul (w : ι → ℝ) (hw : ∑ i, w i = 1) : Φ.ω (∑ j, w j • a j) = 0 := by
  rw [affineMap_sum_smul _ _ _ _ hw]
  exact Finset.sum_eq_zero fun j _ => by rw [Φ.ω_vertex, smul_zero]

theorem sum_inv_card : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ card_ne_zero]

theorem μ_centre (i : ι) : Φ.μ i (vcentre a) = (Fintype.card ι : ℝ)⁻¹ :=
  Φ.μ_sum_smul _ sum_inv_card i

theorem ω_centre : Φ.ω (vcentre a) = 0 := Φ.ω_sum_smul _ sum_inv_card

omit [Nonempty ι] in
theorem μ_proj (y : Fin d → ℝ) (i : ι) : Φ.μ i (Φ.proj y) = Φ.μ i y :=
  Φ.μ_sum_smul _ (Φ.sum_μ y) i

omit [Nonempty ι] in
theorem ω_proj (y : Fin d → ℝ) : Φ.ω (Φ.proj y) = 0 := Φ.ω_sum_smul _ (Φ.sum_μ y)

omit [Nonempty ι] in
theorem eq_proj_of_ω_eq_zero {y : Fin d → ℝ} (h : Φ.ω y = 0) : y = Φ.proj y :=
  Φ.eq_of_coords _ _ (fun i => (Φ.μ_proj y i).symm) (by rw [h, Φ.ω_proj])

theorem μ_lineMap (y : Fin d → ℝ) (t : ℝ) (i : ι) :
    Φ.μ i (AffineMap.lineMap (vcentre a) y t) =
      (Fintype.card ι : ℝ)⁻¹ + t * (Φ.μ i y - (Fintype.card ι : ℝ)⁻¹) := by
  rw [AffineMap.apply_lineMap, Φ.μ_centre, AffineMap.lineMap_apply_module', smul_eq_mul,
    add_comm]

theorem ω_lineMap (y : Fin d → ℝ) (t : ℝ) :
    Φ.ω (AffineMap.lineMap (vcentre a) y t) = t • Φ.ω y := by
  rw [AffineMap.apply_lineMap, Φ.ω_centre, AffineMap.lineMap_apply_module', sub_zero, add_zero]

theorem gaugeP_congr (lam : ℝ) {y y' : Fin d → ℝ} (h : ∀ i, Φ.μ i y = Φ.μ i y') :
    Φ.gaugeP lam y = Φ.gaugeP lam y' := by
  simp only [gaugeP, h]

theorem gaugeP_le_iff {lam : ℝ} (hlam : 0 < lam) (y : Fin d → ℝ) (r : ℝ) :
    Φ.gaugeP lam y ≤ r ↔ ∀ i, 1 - (Fintype.card ι : ℝ) * Φ.μ i y ≤ lam * r := by
  rw [gaugeP, div_le_iff₀ hlam, mul_comm r, Finset.sup'_le_iff]
  simp

theorem le_gaugeP {lam : ℝ} (hlam : 0 < lam) (y : Fin d → ℝ) (i : ι) :
    (1 - (Fintype.card ι : ℝ) * Φ.μ i y) / lam ≤ Φ.gaugeP lam y :=
  div_le_div_of_nonneg_right (Finset.le_sup' (fun i => 1 - (Fintype.card ι : ℝ) * Φ.μ i y)
    (Finset.mem_univ i)) hlam.le

theorem gaugeP_lineMap (lam : ℝ) (y : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Φ.gaugeP lam (AffineMap.lineMap (vcentre a) y t) = t * Φ.gaugeP lam y := by
  have hn := (card_ne_zero (ι := ι))
  have h : ∀ i, 1 - (Fintype.card ι : ℝ) * Φ.μ i (AffineMap.lineMap (vcentre a) y t) =
      t * (1 - (Fintype.card ι : ℝ) * Φ.μ i y) := by
    intro i
    rw [Φ.μ_lineMap]
    field_simp
    ring
  simp only [gaugeP, h]
  rw [sup'_mul_left _ _ ht, mul_div_assoc]

omit [Nonempty ι] in
theorem sum_one_sub (y : Fin d → ℝ) : ∑ i, (1 - (Fintype.card ι : ℝ) * Φ.μ i y) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Φ.sum_μ, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]

theorem gaugeP_nonneg {lam : ℝ} (hlam : 0 < lam) (y : Fin d → ℝ) : 0 ≤ Φ.gaugeP lam y := by
  by_contra h
  have hall : ∀ i, 1 - (Fintype.card ι : ℝ) * Φ.μ i y < 0 := by
    intro i
    have := Φ.le_gaugeP hlam y i
    have h' : (1 - (Fintype.card ι : ℝ) * Φ.μ i y) / lam < 0 := lt_of_le_of_lt this (not_le.1 h)
    exact (div_neg_iff.1 h').elim (fun h => absurd h.2 (not_lt.2 hlam.le)) (fun h => h.1)
  have hsum := Φ.sum_one_sub y
  have : ∑ i, (1 - (Fintype.card ι : ℝ) * Φ.μ i y) < 0 :=
    Finset.sum_neg (fun i _ => hall i) Finset.univ_nonempty
  linarith

theorem μ_eq_of_gaugeP_nonpos {lam : ℝ} (hlam : 0 < lam) {y : Fin d → ℝ}
    (h : Φ.gaugeP lam y ≤ 0) (i : ι) : Φ.μ i y = (Fintype.card ι : ℝ)⁻¹ := by
  have hle := (Φ.gaugeP_le_iff hlam y 0).1 h
  rw [mul_zero] at hle
  have h0 : ∀ j ∈ Finset.univ, 1 - (Fintype.card ι : ℝ) * Φ.μ j y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hle j).1 (Φ.sum_one_sub y)
  have := h0 i (Finset.mem_univ i)
  have hn := (card_ne_zero (ι := ι))
  field_simp
  linarith

theorem gaugeP_eq_zero_of_μ {lam : ℝ} {y : Fin d → ℝ}
    (h : ∀ i, Φ.μ i y = (Fintype.card ι : ℝ)⁻¹) : Φ.gaugeP lam y = 0 := by
  have hn := (card_ne_zero (ι := ι))
  simp only [gaugeP, h, mul_inv_cancel₀ hn, sub_self, Finset.sup'_const, zero_div]

theorem continuous_gaugeP (lam : ℝ) : Continuous (Φ.gaugeP lam) := by
  refine Continuous.div_const ?_ lam
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.sub (continuous_const.mul (Φ.μ i).continuous_of_finiteDimensional)

theorem continuous_gauge (lam δ : ℝ) : Continuous (Φ.gauge lam δ) :=
  (Φ.continuous_gaugeP lam).add
    ((Φ.ω.continuous_of_finiteDimensional.norm).div_const δ)

/-- **`N` is a ball with centre `c`**: the gauge is a gauge about the barycentre. -/
theorem isGaugeAt {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    IsGaugeAt (vcentre a) (Φ.gauge lam δ) where
  continuous := Φ.continuous_gauge lam δ
  nonneg y := add_nonneg (Φ.gaugeP_nonneg hlam y) (div_nonneg (norm_nonneg _) hδ.le)
  eq_of_eq_zero y h := by
    have h1 := Φ.gaugeP_nonneg hlam y
    have h2 : 0 ≤ ‖Φ.ω y‖ / δ := div_nonneg (norm_nonneg _) hδ.le
    have hP : Φ.gaugeP lam y = 0 := by unfold gauge at h; linarith
    have hW : ‖Φ.ω y‖ / δ = 0 := by unfold gauge at h; linarith
    have hω : Φ.ω y = 0 := by
      rw [div_eq_zero_iff] at hW
      exact norm_eq_zero.1 (hW.resolve_right hδ.ne')
    exact Φ.eq_of_coords _ _ (fun i => by
      rw [Φ.μ_eq_of_gaugeP_nonpos hlam hP.le, Φ.μ_centre]) (by rw [hω, Φ.ω_centre])
  lineMap y t ht := by
    simp only [gauge, Φ.gaugeP_lineMap lam y ht, Φ.ω_lineMap, norm_smul,
      Real.norm_of_nonneg ht]
    ring

/-! #### `∂N` as a join -/

theorem gauge_of_mem_link {lam δ : ℝ} (hδ : 0 < δ) {z : Fin d → ℝ} (hz : z ∈ Φ.link δ) :
    Φ.gauge lam δ z = 1 := by
  rw [gauge, Φ.gaugeP_eq_zero_of_μ hz.1, hz.2, zero_add, div_self hδ.ne']

omit [Nonempty ι] in
/-- **`ω` identifies the link with a sphere**: it maps `Φ.link δ` bijectively onto the sphere of
radius `δ` in `ℝ^m` (the boundary of a cube), `m + #ι = d + 1`. -/
theorem bijOn_link (δ : ℝ) : Set.BijOn Φ.ω (Φ.link δ) (Metric.sphere 0 δ) := by
  refine ⟨fun z hz => by rw [mem_sphere_zero_iff_norm]; exact hz.2, fun z hz z' hz' h =>
    Φ.eq_of_coords _ _ (fun i => by rw [hz.1, hz'.1]) h, fun w hw => ?_⟩
  obtain ⟨y, hyμ, hyω⟩ := Φ.exists_of w
  exact ⟨y, ⟨hyμ, by rw [hyω]; exact mem_sphere_zero_iff_norm.1 hw⟩, hyω⟩

/-- The base point of `y ∈ ∂N` in the join `∂Δ_λ * S`. -/
def basePt (δ : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  AffineMap.lineMap (vcentre a) (Φ.proj y) (1 - ‖Φ.ω y‖ / δ)⁻¹

/-- The link point of `y ∈ ∂N` in the join `∂Δ_λ * S`. -/
def linkPt (δ : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  AffineMap.lineMap (vcentre a) (vcentre a + (y - Φ.proj y)) (‖Φ.ω y‖ / δ)⁻¹

theorem μ_shift (y : Fin d → ℝ) (i : ι) :
    Φ.μ i (vcentre a + (y - Φ.proj y)) = (Fintype.card ι : ℝ)⁻¹ := by
  rw [affineMap_add_sub, Φ.μ_proj, sub_self, add_zero, Φ.μ_centre]

theorem ω_shift (y : Fin d → ℝ) : Φ.ω (vcentre a + (y - Φ.proj y)) = Φ.ω y := by
  rw [affineMap_add_sub, Φ.ω_proj, sub_zero, Φ.ω_centre, zero_add]

theorem mem_link_linkPt {δ : ℝ} (hδ : 0 < δ) {y : Fin d → ℝ} (hy : Φ.ω y ≠ 0) :
    Φ.linkPt δ y ∈ Φ.link δ := by
  have hθ : 0 < ‖Φ.ω y‖ / δ := div_pos (norm_pos_iff.2 hy) hδ
  refine ⟨fun i => ?_, ?_⟩
  · rw [linkPt, Φ.μ_lineMap, Φ.μ_shift, sub_self, mul_zero, add_zero]
  · rw [linkPt, Φ.ω_lineMap, Φ.ω_shift, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le),
      inv_div, div_mul_cancel₀ _ (norm_pos_iff.2 hy).ne']

theorem mem_base_basePt {lam δ : ℝ} {y : Fin d → ℝ}
    (hy : Φ.gauge lam δ y = 1) (hθ : ‖Φ.ω y‖ / δ < 1) : Φ.basePt δ y ∈ Φ.base lam := by
  have h1 : 0 < 1 - ‖Φ.ω y‖ / δ := by linarith
  refine ⟨?_, ?_⟩
  · rw [basePt, Φ.ω_lineMap, Φ.ω_proj, smul_zero]
  · rw [basePt, Φ.gaugeP_lineMap lam _ (inv_nonneg.2 h1.le),
      Φ.gaugeP_congr lam (Φ.μ_proj y), show Φ.gaugeP lam y = 1 - ‖Φ.ω y‖ / δ by
        unfold gauge at hy; linarith, inv_mul_cancel₀ h1.ne']

omit [Nonempty ι] in
theorem eq_combo_basePt_linkPt (δ : ℝ) (y : Fin d → ℝ) {θ : ℝ} (hθ : θ = ‖Φ.ω y‖ / δ)
    (hθ0 : θ ≠ 0) (hθ1 : 1 - θ ≠ 0) :
    (1 - θ) • Φ.basePt δ y + θ • Φ.linkPt δ y = y := by
  rw [basePt, linkPt, ← hθ, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    smul_add, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hθ1, mul_inv_cancel₀ hθ0, one_smul,
    one_smul]
  module

/-- **`∂N ≅ f(∂σ^r) * S^{m-1}`**: the boundary of Weber's neighbourhood is the join of the
shrunken boundary of the simplex (`Φ.base λ`) and the cube sphere `Φ.link δ`. -/
theorem gauge_eq_one_iff {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (y : Fin d → ℝ) :
    Φ.gauge lam δ y = 1 ↔ y ∈ joinSet (Φ.base lam) (Φ.link δ) := by
  constructor
  · intro hy
    set θ := ‖Φ.ω y‖ / δ with hθ
    have hP : Φ.gaugeP lam y = 1 - θ := by unfold gauge at hy; linarith
    have hθ1 : θ ≤ 1 := by linarith [Φ.gaugeP_nonneg hlam y]
    have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg _) hδ.le
    rcases hθ0.eq_or_lt with h0 | h0
    · -- `θ = 0`: a point of the base
      refine Or.inl (Or.inl ⟨?_, by rw [hP, ← h0, sub_zero]⟩)
      have : ‖Φ.ω y‖ = 0 := by
        rw [hθ, eq_comm, div_eq_zero_iff] at h0
        exact h0.resolve_right hδ.ne'
      exact norm_eq_zero.1 this
    rcases hθ1.eq_or_lt with h1 | h1
    · -- `θ = 1`: a point of the link
      refine Or.inl (Or.inr ⟨fun i => Φ.μ_eq_of_gaugeP_nonpos hlam (by rw [hP, h1, sub_self]) i,
        ?_⟩)
      rw [hθ, div_eq_one_iff_eq hδ.ne'] at h1
      exact h1
    · have hω : Φ.ω y ≠ 0 := fun h => by
        rw [hθ, h, norm_zero, zero_div] at h0; exact lt_irrefl _ h0
      refine Or.inr (mem_iUnion₂.2 ⟨Φ.basePt δ y, Φ.mem_base_basePt hy h1,
        mem_iUnion₂.2 ⟨Φ.linkPt δ y, Φ.mem_link_linkPt hδ hω, ?_⟩⟩)
      exact ⟨1 - θ, θ, by linarith, h0.le, by ring,
        Φ.eq_combo_basePt_linkPt δ y hθ h0.ne' (by linarith)⟩
  · rintro ((⟨hω, hP⟩ | hz) | hseg)
    · rw [gauge, hP, hω, norm_zero, zero_div, add_zero]
    · exact Φ.gauge_of_mem_link hδ hz
    · obtain ⟨x, ⟨hxω, hxP⟩, hseg⟩ := mem_iUnion₂.1 hseg
      obtain ⟨z, ⟨hzμ, hzω⟩, ⟨s, t, hs, ht, hst, rfl⟩⟩ := mem_iUnion₂.1 hseg
      have hμ : ∀ i, Φ.μ i (s • x + t • z) = Φ.μ i (AffineMap.lineMap (vcentre a) x s) := by
        intro i
        rw [Convex.combo_affine_apply hst, Φ.μ_lineMap, hzμ, smul_eq_mul, smul_eq_mul,
          show t = 1 - s by linarith]
        ring
      rw [gauge, Φ.gaugeP_congr lam hμ, Φ.gaugeP_lineMap lam x hs, hxP,
        Convex.combo_affine_apply hst, hxω, smul_zero, zero_add, norm_smul,
        Real.norm_of_nonneg ht, hzω, mul_div_assoc, div_self hδ.ne']
      linarith

/-- **The choice of `δ`.** If the points of a compact set `K` in the plane of the simplex lie
outside `Δ_λ`, then for small `δ` all of `K` lies outside `N`. -/
theorem exists_delta {lam : ℝ} (hlam : 0 < lam) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKP : ∀ y ∈ K, Φ.ω y = 0 → 1 < Φ.gaugeP lam y) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y ∈ K, 1 < Φ.gauge lam δ y := by
  set K₁ := K ∩ {y | Φ.gaugeP lam y ≤ 1}
  have hK₁ : IsCompact K₁ :=
    hK.inter_right (isClosed_le (Φ.continuous_gaugeP lam) continuous_const)
  have hgP : ∀ δ, 0 < δ → ∀ y, Φ.gaugeP lam y ≤ Φ.gauge lam δ y := fun δ hδ y =>
    le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hδ.le)
  rcases K₁.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun δ hδ _ y hy => lt_of_lt_of_le ?_ (hgP δ hδ y)⟩
    by_contra hle
    have : y ∈ K₁ := ⟨hy, not_lt.1 hle⟩
    rw [h] at this
    exact this
  · obtain ⟨y₀, hy₀, hmin⟩ := hK₁.exists_isMinOn h
      (Φ.ω.continuous_of_finiteDimensional.norm.continuousOn)
    have hpos : 0 < ‖Φ.ω y₀‖ := by
      refine norm_pos_iff.2 fun h0 => ?_
      exact absurd hy₀.2 (not_le.2 (hKP y₀ hy₀.1 h0))
    refine ⟨‖Φ.ω y₀‖ / 2, by positivity, fun δ hδ hδ₀ y hy => ?_⟩
    by_cases hyP : Φ.gaugeP lam y ≤ 1
    · have hmy : ‖Φ.ω y₀‖ ≤ ‖Φ.ω y‖ := hmin ⟨hy, hyP⟩
      have h2 : 2 ≤ ‖Φ.ω y‖ / δ := by
        rw [le_div_iff₀ hδ]; linarith
      have := Φ.gaugeP_nonneg hlam y
      unfold gauge
      linarith
    · exact lt_of_lt_of_le (not_le.1 hyP) (hgP δ hδ y)

end TubeFrame

/-! ### W1: the neighbourhood of a common face -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentre of a finite set of points. -/
def bary (γ : Finset E) : E := ∑ e ∈ γ, (#γ : ℝ)⁻¹ • e

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_inv_card_finset {γ : Finset E} (hγ : γ.Nonempty) : ∑ _e ∈ γ, (#γ : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hγ).ne')]

theorem bary_mem {γ : Finset E} (hγ : γ.Nonempty) : bary γ ∈ convexHull ℝ (γ : Set E) :=
  Finset.mem_convexHull'.2 ⟨fun _ => (#γ : ℝ)⁻¹, fun _ _ => by positivity,
    sum_inv_card_finset hγ, rfl⟩

/-- The weights of the barycentre of `γ`, as a point of a simplex `s ⊇ γ`. -/
theorem bary_eq_sum [DecidableEq E] {γ s : Finset E} (hγs : γ ⊆ s) :
    bary γ = ∑ v ∈ s, (if v ∈ γ then (#γ : ℝ)⁻¹ else 0) • v := by
  rw [bary, ← Finset.sum_subset hγs fun v _ hv => by simp [hv]]
  exact Finset.sum_congr rfl fun v hv => by simp [hv]

/-- In a simplex on which `f` is affine, the frame coordinates of `f x` are the barycentric
weights of `x`. -/
theorem frame_coords {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {γ : Finset E} (hγ : γ ∈ L.faces) {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m)
    {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e ∈ γ, w e = 1) :
    (∀ e : γ, Φ.μ e (f (∑ e ∈ γ, w e • e)) = w e.1) ∧ Φ.ω (f (∑ e ∈ γ, w e • e)) = 0 := by
  have hfx : f (∑ e ∈ γ, w e • e) = ∑ e : γ, w e.1 • f e.1 := by
    rw [eq_sum_of_affOn hf hγ hw0 hw1]
    exact (Finset.sum_coe_sort γ fun e => w e • f e).symm
  have hw1' : ∑ e : γ, w e.1 = 1 := by rw [Finset.sum_coe_sort γ w]; exact hw1
  rw [hfx]
  exact ⟨fun e => Φ.μ_sum_smul _ hw1' e, Φ.ω_sum_smul _ hw1'⟩

/-- `f` maps the barycentre of `γ` to the barycentre of its image. -/
theorem f_bary {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {γ : Finset E} (hγ : γ ∈ L.faces) : f (bary γ) = vcentre (fun e : γ => f e.1) := by
  have hne := L.nonempty_of_mem_faces hγ
  rw [bary, eq_sum_of_affOn hf hγ (fun _ => by positivity) (sum_inv_card_finset hne), vcentre,
    Fintype.card_coe]
  exact (Finset.sum_coe_sort γ fun e => (#γ : ℝ)⁻¹ • f e).symm

/-- A point of `conv γ` with positive weights on all of `γ` lies in a simplex `conv s` of `L` only
if `γ ⊆ s`. -/
theorem subset_of_pos_weights {L : SimplicialComplex ℝ E} {γ s : Finset E} (hγ : γ ∈ L.faces)
    (hs : s ∈ L.faces) {w : E → ℝ} (hw : ∀ e ∈ γ, 0 < w e) (hw1 : ∑ e ∈ γ, w e = 1)
    (hx : ∑ e ∈ γ, w e • e ∈ convexHull ℝ (s : Set E)) : γ ⊆ s := by
  classical
  have hxγ : ∑ e ∈ γ, w e • e ∈ convexHull ℝ (γ : Set E) :=
    Finset.mem_convexHull'.2 ⟨w, fun e he => (hw e he).le, hw1, rfl⟩
  have hint := L.inter_subset_convexHull hs hγ ⟨hx, hxγ⟩
  rw [← Finset.coe_inter] at hint
  obtain ⟨w', -, hw's, hw'1, hw'x⟩ := exists_weights hint
  have hsub : s ∩ γ ⊆ γ := Finset.inter_subset_right
  have hz : ∀ e ∈ γ, e ∉ s ∩ γ → w' e = 0 := fun e _ he => hw's e he
  have hsum : ∑ e ∈ γ, w' e = ∑ e ∈ γ, w e := by
    rw [← Finset.sum_subset hsub hz, hw'1, hw1]
  have hcomb : ∑ e ∈ γ, w' e • e = ∑ e ∈ γ, w e • e := by
    rw [← Finset.sum_subset hsub fun e he he' => by rw [hz e he he', zero_smul], hw'x]
  intro e he
  have heq := (L.indep hγ).eq_of_sum_eq_sum_subtype hsum hcomb e he
  by_contra hes
  have := hw's e fun h => hes (Finset.mem_inter.1 h).1
  linarith [hw e he]

theorem subset_of_bary_mem {L : SimplicialComplex ℝ E} {γ s : Finset E} (hγ : γ ∈ L.faces)
    (hs : s ∈ L.faces) (hb : bary γ ∈ convexHull ℝ (s : Set E)) : γ ⊆ s := by
  have hne := L.nonempty_of_mem_faces hγ
  exact subset_of_pos_weights hγ hs (w := fun _ => (#γ : ℝ)⁻¹)
    (fun _ _ => by have := (Finset.card_pos.2 hne); positivity) (sum_inv_card_finset hne) hb

variable {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} {γ : Finset E} {m : ℕ}

/-- The frame coordinates of `f y` on `γ`, as weights on `E`. -/
def frameWeights [DecidableEq E] (Φ : TubeFrame (fun e : γ => f e.1) m) (y : Fin d → ℝ) :
    E → ℝ := fun e => if h : e ∈ γ then Φ.μ ⟨e, h⟩ y else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_frameWeights [DecidableEq E] (Φ : TubeFrame (fun e : γ => f e.1) m)
    (y : Fin d → ℝ) : ∑ e ∈ γ, frameWeights Φ y e = 1 := by
  rw [← Φ.sum_μ y, ← Finset.sum_coe_sort γ]
  exact Finset.sum_congr rfl fun e _ => by simp [frameWeights]

/-- `Φ.proj y` is the image of the point of `aff γ` with the frame weights. -/
theorem affine_frameWeights [DecidableEq E] (Φ : TubeFrame (fun e : γ => f e.1) m)
    (A : E →ᵃ[ℝ] (Fin d → ℝ)) (hA : ∀ e ∈ γ, A e = f e) (y : Fin d → ℝ) :
    A (∑ e ∈ γ, frameWeights Φ y e • e) = Φ.proj y := by
  rw [affineMap_sum_smul _ _ _ _ (sum_frameWeights Φ y), TubeFrame.proj,
    ← Finset.sum_coe_sort γ]
  exact Finset.sum_congr rfl fun e _ => by simp [frameWeights, hA e.1 e.2]

/-- **The far condition from injectivity.** Let `f` be affine on `L` and `x = y` whenever
`f x = f y`, `x ∈ X`, `y ∈ γ`. Then a point of `X` in a simplex not containing the barycentre of
`γ` and mapped to the plane of `f(γ)` lies outside `Δ_λ`. -/
theorem one_lt_gaugeP_of_far (hf : AffOn L f) (hγ : γ ∈ L.faces)
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {X : Set E}
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : Finset E} (hs : s ∈ L.faces)
    (hbs : bary γ ∉ convexHull ℝ (s : Set E)) {y : E} (hys : y ∈ convexHull ℝ (s : Set E))
    (hyX : y ∈ X) (hω : Φ.ω (f y) = 0) : 1 < Φ.gaugeP lam (f y) := by
  classical
  have hne := L.nonempty_of_mem_faces hγ
  by_contra hle
  have hle' := (Φ.gaugeP_le_iff hlam0 (f y) 1).1 (not_lt.1 hle)
  have hcard : (Fintype.card γ : ℝ) = #γ := by rw [Fintype.card_coe]
  have hpos : ∀ e ∈ γ, 0 < frameWeights Φ (f y) e := by
    intro e he
    have h1 := hle' ⟨e, he⟩
    have hcpos : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
    simp only [frameWeights, he, dite_true]
    by_contra h0
    nlinarith
  set x' := ∑ e ∈ γ, frameWeights Φ (f y) e • e
  have hx'γ : x' ∈ convexHull ℝ (γ : Set E) :=
    Finset.mem_convexHull'.2 ⟨_, fun e he => (hpos e he).le, sum_frameWeights Φ (f y), rfl⟩
  obtain ⟨A, hA⟩ := hf γ hγ
  have hfx' : f x' = f y := by
    rw [hA hx'γ, affine_frameWeights Φ A (fun e he => (hA (subset_convexHull ℝ _ he)).symm),
      ← Φ.eq_proj_of_ω_eq_zero hω]
  have hyx' : y = x' := hinj y hyX x' hx'γ hfx'.symm
  apply hbs
  have hx's : x' ∈ convexHull ℝ (s : Set E) := hyx' ▸ hys
  have hγs : γ ⊆ s := subset_of_pos_weights hγ hs hpos (sum_frameWeights Φ (f y)) hx's
  exact convexHull_mono (Finset.coe_subset.2 hγs) (bary_mem hne)

/-- **W1: the choice of `δ`.** For `f` affine on a finite `L`, `X ⊆ |L|` a closed union of
simplices, `γ` a simplex with `f x = f y → x = y` for `x ∈ X`, `y ∈ γ`, and `0 < λ < 1`: for all
small `δ`, the simplices not containing the barycentre of `γ` are mapped outside Weber's
neighbourhood `N = {gauge λ δ ≤ 1}`. -/
theorem exists_tube_far [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hf : AffOn L f)
    {X : Set E} (hXL : X ⊆ L.space) (hXc : IsClosed X) (hγ : γ ∈ L.faces)
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ]
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → FarCond L f X (bary γ) (Φ.gauge lam δ) := by
  set Far : Set E := X ∩ ⋃ s ∈ {s | s ∈ L.faces ∧ bary γ ∉ convexHull ℝ (s : Set E)},
    convexHull ℝ (s : Set E)
  have hFarc : IsCompact Far := by
    refine IsCompact.inter_left ?_ hXc
    exact (hL.subset fun s (hs : s ∈ {s | s ∈ L.faces ∧ bary γ ∉ convexHull ℝ (s : Set E)}) =>
      hs.1).isCompact_biUnion fun s _ => Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.finite_toSet
  have hK : IsCompact (f '' Far) :=
    hFarc.image_of_continuousOn ((hf.continuousOn hL).mono fun x hx => hXL hx.1)
  obtain ⟨δ₀, hδ₀, hδ⟩ := Φ.exists_delta hlam0 hK (by
    rintro _ ⟨y, ⟨hyX, hy⟩, rfl⟩ hω
    obtain ⟨s, ⟨hs, hbs⟩, hys⟩ := mem_iUnion₂.1 hy
    exact one_lt_gaugeP_of_far hf hγ Φ hinj hlam0 hlam1 hs hbs hys hyX hω)
  exact ⟨δ₀, hδ₀, fun δ hδ0 hδδ₀ s hs hbs y hys hyX =>
    hδ δ hδ0 hδδ₀ (f y) ⟨y, ⟨hyX, mem_iUnion₂.2 ⟨s, ⟨hs, hbs⟩, hys⟩⟩, rfl⟩⟩

/-- **W1 (the neighbourhood `N` of `f γ` and its pull-back).** Let `f` be affine on a finite `L`,
`X ⊆ |L|` a closed union of simplices, `γ` a simplex such that `f x = f y` with `x ∈ X`, `y ∈ γ`
forces `x = y`, `Φ` a frame of `f(γ)` and `0 < λ < 1`. Then for all small `δ` (with
`N = {Φ.gauge λ δ ≤ 1}`, a ball about `f b`, `b` the barycentre of `γ`): the far condition holds,
and every `x ∈ X` with `f x ∈ N` lies in a simplex `s ⊇ γ` with `conv s ⊆ X`, `f` is radial on
`[b, x]`, and `x` lies on a segment from `b` to a point of `conv s` mapped to `∂N`. So
`f⁻¹ N ∩ X` is the cone from `b` over `f⁻¹ ∂N ∩ X`. -/
theorem exists_tube_nbhd [FiniteDimensional ℝ E] (hL : L.faces.Finite) (hf : AffOn L f)
    {X : Set E} (hX : PLGen.IsSubOf L X) (hXL : X ⊆ L.space) (hXc : IsClosed X)
    (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ]
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → FarCond L f X (bary γ) (Φ.gauge lam δ) ∧
      ∀ x ∈ X, Φ.gauge lam δ (f x) ≤ 1 →
        ∃ s ∈ L.faces, γ ⊆ s ∧ x ∈ convexHull ℝ (s : Set E) ∧ convexHull ℝ (s : Set E) ⊆ X ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            f (AffineMap.lineMap (bary γ) x t) = AffineMap.lineMap (f (bary γ)) (f x) t) ∧
          (x ≠ bary γ → ∃ y ∈ convexHull ℝ (s : Set E), Φ.gauge lam δ (f y) = 1 ∧
            ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap (bary γ) y t) := by
  have hne := L.nonempty_of_mem_faces hγ
  obtain ⟨δ₀, hδ₀, hfar⟩ := exists_tube_far hL hf hXL hXc hγ Φ hinj hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ => ⟨hfar δ hδ hδδ₀, fun x hxX hxG => ?_⟩⟩
  have hG : IsGaugeAt (f (bary γ)) (Φ.gauge lam δ) := by
    rw [f_bary hf hγ]; exact Φ.isGaugeAt hlam0 hδ
  obtain ⟨s, hs, hbs, hxs, hsX, hrad, hbd⟩ := exists_cone_of_gauge hf hX hXL hG
    (fun x hx h => hinj x hx _ (bary_mem hne) h) (hfar δ hδ hδδ₀) x hxX hxG
  exact ⟨s, hs, subset_of_bary_mem hγ hs hbs, hxs, hsX, hrad, hbd⟩

/-- **Frames in the situation of W1.** If `f` is affine and injective on the simplex `γ`, the
images of its vertices are affinely independent. -/
theorem affineIndependent_image (hf : AffOn L f) (hγ : γ ∈ L.faces)
    (hinj : InjOn f (convexHull ℝ (γ : Set E))) : AffineIndependent ℝ (fun e : γ => f e.1) := by
  classical
  obtain ⟨A, hA⟩ := hf γ hγ
  have hne := L.nonempty_of_mem_faces hγ
  have hAe : ∀ e : γ, f e.1 = A e.1 := fun e => hA (subset_convexHull ℝ _ e.2)
  set n : ℝ := (#γ : ℝ)⁻¹ with hn
  have hn0 : 0 < n := by have := Finset.card_pos.2 hne; positivity
  have hsumn : ∑ _i : γ, n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hn,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')]
  have hmem : ∀ v : γ → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      ∑ i, v i • (i : E) ∈ convexHull ℝ (γ : Set E) := fun v hv0 hv1 =>
    (convex_convexHull ℝ _).sum_mem (fun i _ => hv0 i) hv1 fun i _ => subset_convexHull ℝ _ i.2
  rw [affineIndependent_iff]
  intro t w hw0 hw
  set W : γ → ℝ := fun i => if i ∈ t then w i else 0
  have hW0 : ∑ i, W i = 0 := by
    rw [← hw0, ← Finset.sum_subset (Finset.subset_univ t) fun i _ hi => by simp [W, hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [W, hi]
  have hW : ∑ i, W i • f i.1 = 0 := by
    rw [← hw, ← Finset.sum_subset (Finset.subset_univ t) fun i _ hi => by simp [W, hi]]
    exact Finset.sum_congr rfl fun i hi => by simp [W, hi]
  set M := 1 + ∑ i, |W i|
  have hM : 0 < M := by positivity
  set ε := n / M
  have hε : 0 < ε := div_pos hn0 hM
  have hsum1 : ∑ i, (n + ε * W i) = 1 := by
    rw [Finset.sum_add_distrib, hsumn, ← Finset.mul_sum, hW0, mul_zero, add_zero]
  have hnn : ∀ i, 0 ≤ n + ε * W i := by
    intro i
    have h1 : |W i| ≤ ∑ j, |W j| :=
      Finset.single_le_sum (f := fun j => |W j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ε * |W i| ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      nlinarith [abs_nonneg (W i)]
    have h3 : -(ε * |W i|) ≤ ε * W i := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  have hp1 := hmem _ hnn hsum1
  have hp0 := hmem (fun _ => n) (fun _ => hn0.le) hsumn
  have hfeq : f (∑ i, (n + ε * W i) • (i : E)) = f (∑ i : γ, n • (i : E)) := by
    rw [hA hp1, hA hp0, affineMap_sum_smul A _ _ _ hsum1, affineMap_sum_smul A _ _ _ hsumn]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← hAe, hW,
      smul_zero, add_zero]
  have heq := hinj hp1 hp0 hfeq
  have hcoef := (L.indep hγ).eq_of_sum_eq_sum (s := Finset.univ) (by rw [hsum1, hsumn]) heq
  intro i hi
  have := hcoef i (Finset.mem_univ i)
  have hWi : W i = 0 := by
    have : ε * W i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hε.ne'
  simpa [W, hi] using hWi

/-- A frame of `f(γ)` exists when `f` is affine and injective on `γ`. -/
theorem exists_tubeFrame_of_injOn (hf : AffOn L f) (hγ : γ ∈ L.faces) [Nonempty γ]
    (hinj : InjOn f (convexHull ℝ (γ : Set E))) :
    ∃ m, Nonempty (TubeFrame (fun e : γ => f e.1) m) :=
  exists_tubeFrame (affineIndependent_image hf hγ hinj)

/-- The weights of `lineMap (bary γ) z t` for `z = ∑ ζ e • e`. -/
theorem lineMap_bary_sum (γ : Finset E) (ζ : E → ℝ) (t : ℝ) :
    AffineMap.lineMap (bary γ) (∑ e ∈ γ, ζ e • e) t =
      ∑ e ∈ γ, ((#γ : ℝ)⁻¹ + t * (ζ e - (#γ : ℝ)⁻¹)) • e :=
  lineMap_sum γ (fun _ => (#γ : ℝ)⁻¹) ζ t

/-- **`N ∩ f(γ) = f(γ_λ)`.** A point `x` of `γ` is mapped into Weber's neighbourhood iff it lies
in the copy of `γ` shrunk by `λ` about its barycentre. -/
theorem gauge_le_one_iff_mem_homothety (hf : AffOn L f) (hγ : γ ∈ L.faces)
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hlam0 : 0 < lam)
    {x : E} (hx : x ∈ convexHull ℝ (γ : Set E)) :
    Φ.gauge lam δ (f x) ≤ 1 ↔
      x ∈ AffineMap.homothety (bary γ) lam '' convexHull ℝ (γ : Set E) := by
  classical
  obtain ⟨w, hw0, -, hw1, rfl⟩ := exists_weights hx
  obtain ⟨hμ, hω⟩ := frame_coords hf hγ Φ hw0 hw1
  have hcard : (Fintype.card γ : ℝ) = #γ := by rw [Fintype.card_coe]
  have hn0 : (0 : ℝ) < #γ := Nat.cast_pos.2 (Finset.card_pos.2 (L.nonempty_of_mem_faces hγ))
  rw [TubeFrame.gauge, hω, norm_zero, zero_div, add_zero, Φ.gaugeP_le_iff hlam0, mul_one]
  simp only [hμ, hcard]
  constructor
  · intro hle
    refine ⟨AffineMap.lineMap (bary γ) (∑ e ∈ γ, w e • e) lam⁻¹, ?_, ?_⟩
    · rw [lineMap_bary_sum]
      refine Finset.mem_convexHull'.2 ⟨_, fun e he => ?_, ?_, rfl⟩
      · have h1 := hle ⟨e, he⟩
        simp only at h1
        have : 0 ≤ (#γ : ℝ)⁻¹ * lam⁻¹ * (lam - 1 + #γ * w e) :=
          mul_nonneg (by positivity) (by linarith)
        have heq : (#γ : ℝ)⁻¹ + lam⁻¹ * (w e - (#γ : ℝ)⁻¹) =
            (#γ : ℝ)⁻¹ * lam⁻¹ * (lam - 1 + #γ * w e) := by field_simp; ring
        rw [heq]; exact this
      · rw [Finset.sum_add_distrib, sum_inv_card_finset (L.nonempty_of_mem_faces hγ),
          ← Finset.mul_sum, Finset.sum_sub_distrib, hw1,
          sum_inv_card_finset (L.nonempty_of_mem_faces hγ), sub_self, mul_zero, add_zero]
    · rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_lineMap_right,
        mul_inv_cancel₀ hlam0.ne', AffineMap.lineMap_apply_one]
  · rintro ⟨z, hz, hzx⟩ e
    obtain ⟨ζ, hζ0, -, hζ1, rfl⟩ := exists_weights hz
    rw [AffineMap.homothety_eq_lineMap, lineMap_bary_sum] at hzx
    have hs : ∑ e ∈ γ, ((#γ : ℝ)⁻¹ + lam * (ζ e - (#γ : ℝ)⁻¹)) = ∑ e ∈ γ, w e := by
      rw [Finset.sum_add_distrib, sum_inv_card_finset (L.nonempty_of_mem_faces hγ),
        ← Finset.mul_sum, Finset.sum_sub_distrib, hζ1,
        sum_inv_card_finset (L.nonempty_of_mem_faces hγ), sub_self, mul_zero, add_zero, hw1]
    have := (L.indep hγ).eq_of_sum_eq_sum_subtype hs hzx e.1 e.2
    rw [← this]
    have h0 := hζ0 e.1
    have : (1 : ℝ) - #γ * ((#γ : ℝ)⁻¹ + lam * (ζ e.1 - (#γ : ℝ)⁻¹)) =
        lam * (1 - #γ * ζ e.1) := by field_simp; ring
    rw [this]
    nlinarith [mul_nonneg hlam0.le (mul_nonneg hn0.le h0)]

/-- **`∂N ∩ f(γ) = f(∂γ_λ)`.** A point of `γ` is mapped to the boundary of Weber's neighbourhood
iff it lies in the shrunken copy of a proper face `conv (γ.erase e)`. For a vertex (`r = 0`) this
set is empty. -/
theorem gauge_eq_one_iff_mem_homothety (hf : AffOn L f) (hγ : γ ∈ L.faces)
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hlam0 : 0 < lam)
    {x : E} (hx : x ∈ convexHull ℝ (γ : Set E)) [DecidableEq E] :
    Φ.gauge lam δ (f x) = 1 ↔ x ∈ AffineMap.homothety (bary γ) lam ''
      ⋃ e ∈ γ, convexHull ℝ ((γ.erase e : Finset E) : Set E) := by
  have hne := L.nonempty_of_mem_faces hγ
  have hle := gauge_le_one_iff_mem_homothety hf hγ Φ (δ := δ) hlam0 hx
  obtain ⟨w, hw0, -, hw1, rfl⟩ := exists_weights hx
  obtain ⟨hμ, hω⟩ := frame_coords hf hγ Φ hw0 hw1
  have hcard : (Fintype.card γ : ℝ) = #γ := by rw [Fintype.card_coe]
  have hn0 : (0 : ℝ) < #γ := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  have hG : Φ.gauge lam δ (f (∑ e ∈ γ, w e • e)) = Φ.gaugeP lam (f (∑ e ∈ γ, w e • e)) := by
    rw [TubeFrame.gauge, hω, norm_zero, zero_div, add_zero]
  constructor
  · intro h1
    obtain ⟨z, hz, hzx⟩ := hle.1 h1.le
    -- the face where the maximum is attained
    obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : γ => 1 - (Fintype.card γ : ℝ) * Φ.μ i (f (∑ e ∈ γ, w e • e)))
    have hsup : (1 - (Fintype.card γ : ℝ) * Φ.μ e (f (∑ e ∈ γ, w e • e))) / lam = 1 := by
      rw [← he]; rw [hG] at h1; exact h1
    rw [hμ, hcard, div_eq_one_iff_eq hlam0.ne'] at hsup
    refine ⟨z, mem_iUnion₂.2 ⟨e.1, e.2, ?_⟩, hzx⟩
    obtain ⟨ζ, hζ0, -, hζ1, rfl⟩ := exists_weights hz
    rw [AffineMap.homothety_eq_lineMap, lineMap_bary_sum] at hzx
    have hs : ∑ e ∈ γ, ((#γ : ℝ)⁻¹ + lam * (ζ e - (#γ : ℝ)⁻¹)) = ∑ e ∈ γ, w e := by
      rw [Finset.sum_add_distrib, sum_inv_card_finset hne, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hζ1, sum_inv_card_finset hne, sub_self, mul_zero, add_zero, hw1]
    have hwe := (L.indep hγ).eq_of_sum_eq_sum_subtype hs hzx e.1 e.2
    have hζe : ζ e.1 = 0 := by
      rw [← hwe] at hsup
      have : (1 : ℝ) - #γ * ((#γ : ℝ)⁻¹ + lam * (ζ e.1 - (#γ : ℝ)⁻¹)) =
          lam * (1 - #γ * ζ e.1) := by field_simp; ring
      rw [this] at hsup
      have h2 : 1 - #γ * ζ e.1 = 1 := by
        have := mul_left_cancel₀ hlam0.ne' (hsup.trans (mul_one lam).symm)
        exact this
      have : (#γ : ℝ) * ζ e.1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hn0.ne'
    exact mem_convexHull_erase (fun v _ => hζ0 v) hζ1 hζe
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    have hzγ : z ∈ convexHull ℝ (γ : Set E) :=
      convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset e γ)) hze
    have h1 := hle.2 ⟨z, hzγ, hzx⟩
    refine le_antisymm h1 ?_
    obtain ⟨ζ, hζ0, hζs, hζ1, rfl⟩ := exists_weights hze
    have hζe : ζ e = 0 := hζs e (Finset.notMem_erase e γ)
    have hζ1' : ∑ v ∈ γ, ζ v = 1 := by rw [← Finset.sum_erase γ hζe, hζ1]
    have hcomb : ∑ v ∈ γ.erase e, ζ v • v = ∑ v ∈ γ, ζ v • v :=
      Finset.sum_erase γ (by rw [hζe, zero_smul])
    rw [hcomb, AffineMap.homothety_eq_lineMap, lineMap_bary_sum] at hzx
    have hs : ∑ e ∈ γ, ((#γ : ℝ)⁻¹ + lam * (ζ e - (#γ : ℝ)⁻¹)) = ∑ e ∈ γ, w e := by
      rw [Finset.sum_add_distrib, sum_inv_card_finset hne, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hζ1', sum_inv_card_finset hne, sub_self, mul_zero, add_zero, hw1]
    have hwe := (L.indep hγ).eq_of_sum_eq_sum_subtype hs hzx e he
    rw [hG]
    refine le_trans ?_ (Φ.le_gaugeP hlam0 _ ⟨e, he⟩)
    rw [hμ, hcard, ← hwe, hζe, le_div_iff₀ hlam0, one_mul]
    have : (1 : ℝ) - #γ * ((#γ : ℝ)⁻¹ + lam * (0 - (#γ : ℝ)⁻¹)) = lam := by field_simp; ring
    rw [this]

/-- **Weber's slice** `b * conv (s ∖ γ)` of a simplex `s ⊇ γ` (the slice `τ^{q-r}` of `σ^q`) is a
cone from the barycentre `b` of `γ` as well: a point of the slice mapped into `{G ≤ 1}`, other
than `b`, lies on a segment from `b` to a point of the slice mapped to `{G = 1}`. -/
theorem slice_cone (hf : AffOn L f) {X : Set E} {G : (Fin d → ℝ) → ℝ}
    (hG : IsGaugeAt (f (bary γ)) G) (hinj : ∀ x ∈ X, f x = f (bary γ) → x = bary γ)
    (hfar : FarCond L f X (bary γ) G) (hγ : γ ∈ L.faces) {s : Finset E} (hs : s ∈ L.faces)
    (hγs : γ ⊆ s) (hsX : convexHull ℝ (s : Set E) ⊆ X) [DecidableEq E] {x : E}
    (hx : x ∈ convexHull ℝ (insert (bary γ) ((s \ γ : Finset E) : Set E)))
    (hxG : G (f x) ≤ 1) (hxb : x ≠ bary γ) :
    ∃ y ∈ convexHull ℝ (insert (bary γ) ((s \ γ : Finset E) : Set E)), G (f y) = 1 ∧
      ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap (bary γ) y t := by
  classical
  have hne := L.nonempty_of_mem_faces hγ
  set b := bary γ
  have hbs : b ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hγs) (bary_mem hne)
  have hsl : convexHull ℝ (insert b ((s \ γ : Finset E) : Set E)) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_min (Set.insert_subset hbs ((Finset.coe_subset.2 Finset.sdiff_subset).trans
      (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
  -- the slice is `{b}` if `s = γ`
  rcases (s \ γ).eq_empty_or_nonempty with h0 | hsγ
  · rw [h0, Finset.coe_empty, insert_empty_eq, convexHull_singleton] at hx
    exact absurd hx hxb
  obtain ⟨y, hys, hyG, t, ht, rfl⟩ :=
    exists_gauge_boundary_point hf hG hinj hfar hs hbs hsX (hsl hx) hxG hxb
  refine ⟨y, ?_, hyG, t, ht, rfl⟩
  -- `x ∈ [b, w]` with `w ∈ conv (s ∖ γ)`, and `y` is on the ray from `b` through `w`
  rw [convexHull_insert (Finset.coe_nonempty.2 hsγ)] at hx ⊢
  obtain ⟨b', hb', w, hw, hxw⟩ := mem_convexJoin.1 hx
  rw [Set.mem_singleton_iff] at hb'
  subst hb'
  rw [segment_eq_image_lineMap] at hxw
  obtain ⟨κ, hκ, hκx⟩ := hxw
  -- `lineMap b y t = lineMap b w κ`, so `y = lineMap b w (κ / t)`
  have hyw : y = AffineMap.lineMap b w (κ / t) := by
    have h1 : AffineMap.lineMap b (AffineMap.lineMap b y t) t⁻¹ = y := by
      rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.1.ne', AffineMap.lineMap_apply_one]
    rw [← h1, ← hκx, AffineMap.lineMap_lineMap_right, div_eq_inv_mul]
  -- the weight of `y` on a vertex of `γ` is `(1 - κ / t) / #γ ≥ 0`
  obtain ⟨ω, hω0, hωs, hω1, rfl⟩ := exists_weights hw
  obtain ⟨η, hη0, -, hη1, hηy⟩ := exists_weights hys
  have hβ : b = ∑ v ∈ s, (if v ∈ γ then (#γ : ℝ)⁻¹ else 0) • v := bary_eq_sum hγs
  have hω' : ∑ v ∈ s \ γ, ω v • v = ∑ v ∈ s, ω v • v :=
    Finset.sum_subset Finset.sdiff_subset fun v _ hv => by rw [hωs v hv, zero_smul]
  have hω1' : ∑ v ∈ s, ω v = 1 := by
    rw [← hω1]; exact (Finset.sum_subset Finset.sdiff_subset fun v _ hv => hωs v hv).symm
  have hyw' := hyw
  rw [hω', hβ, lineMap_sum] at hyw'
  have hsum : ∑ v ∈ s, η v = ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) +
      κ / t * (ω v - (if v ∈ γ then (#γ : ℝ)⁻¹ else 0))) := by
    rw [hη1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hω1',
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hγs, sum_inv_card_finset hne, sub_self,
      mul_zero, add_zero]
  obtain ⟨e, he⟩ := hne
  have hcoef := (L.indep hs).eq_of_sum_eq_sum_subtype hsum (hηy.trans hyw') e (hγs he)
  have hωe : ω e = 0 := hωs e fun h => (Finset.mem_sdiff.1 h).2 he
  simp only [he, hωe, ↓reduceIte] at hcoef
  have hκt : κ / t ≤ 1 := by
    have h1 := hη0 e
    rw [hcoef] at h1
    have hn : (0 : ℝ) < (#γ : ℝ)⁻¹ := by
      have := Finset.card_pos.2 ⟨e, he⟩; positivity
    nlinarith
  rw [hyw]
  exact mem_convexJoin.2 ⟨b, Set.mem_singleton b, _, hw, by
    rw [segment_eq_image_lineMap]
    exact ⟨κ / t, ⟨div_nonneg hκ.1 ht.1.le, hκt⟩, rfl⟩⟩

/-! ### W2: the join form of the star of `γ` on `∂N` -/

theorem ω_f_of_mem (hf : AffOn L f) (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m)
    {x : E} (hx : x ∈ convexHull ℝ (γ : Set E)) : Φ.ω (f x) = 0 := by
  obtain ⟨w, hw0, -, hw1, rfl⟩ := exists_weights hx
  exact (frame_coords hf hγ Φ hw0 hw1).2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_bary_weights [DecidableEq E] {γ s : Finset E} (hγs : γ ⊆ s) (hne : γ.Nonempty) :
    ∑ v ∈ s, (if v ∈ γ then (#γ : ℝ)⁻¹ else 0) = 1 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hγs, sum_inv_card_finset hne]

/-- **Link points lie in the simplex.** Let `s ⊇ γ`, `x ∈ conv s`, `q` the point of `aff γ` with
the frame weights of `f x`, and `t ≥ 0`. If the affine extension `A` of `f|s` maps
`lineMap b (b + (x - q)) t` (`b` the barycentre of `γ`) to the cube sphere `Φ.link δ`, then that
point lies in `conv s`: its weights off `γ` are `t` times those of `x`, and a negative weight on
`γ` would give, by the first zero along the segment from `b`, a point of a face not containing `b`
inside `N`, against the far condition. -/
theorem mem_convexHull_of_link (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m)
    [Nonempty γ] [DecidableEq E] (hf : AffOn L f) {X : Set E} {lam δ : ℝ} (hlam0 : 0 < lam)
    (hδ : 0 < δ) (hfar : FarCond L f X (bary γ) (Φ.gauge lam δ)) {s : Finset E}
    (hs : s ∈ L.faces) (hγs : γ ⊆ s) (hsX : convexHull ℝ (s : Set E) ⊆ X) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {t : ℝ} (ht : 0 ≤ t) (A : E →ᵃ[ℝ] (Fin d → ℝ))
    (hA : EqOn f A (convexHull ℝ (s : Set E)))
    (hlink : A (AffineMap.lineMap (bary γ)
      (bary γ + (x - ∑ e ∈ γ, frameWeights Φ (f x) e • e)) t) ∈ Φ.link δ) :
    AffineMap.lineMap (bary γ) (bary γ + (x - ∑ e ∈ γ, frameWeights Φ (f x) e • e)) t ∈
      convexHull ℝ (s : Set E) := by
  have hne := L.nonempty_of_mem_faces hγ
  set b := bary γ with hbdef
  set q := ∑ e ∈ γ, frameWeights Φ (f x) e • e with hqdef
  obtain ⟨ξ, hξ0, -, hξ1, hξx⟩ := exists_weights hx
  set β : E → ℝ := fun v => if v ∈ γ then (#γ : ℝ)⁻¹ else 0 with hβdef
  set wq := frameWeights Φ (f x) with hwqdef
  have hβ0 : ∀ v, 0 ≤ β v := fun v => by simp only [β]; split_ifs <;> positivity
  have hβ1 : ∑ v ∈ s, β v = 1 := sum_bary_weights hγs hne
  have hb : b = ∑ v ∈ s, β v • v := bary_eq_sum hγs
  have hwq0 : ∀ v ∉ γ, wq v = 0 := fun v hv => by simp [wq, frameWeights, hv]
  have hq : q = ∑ v ∈ s, wq v • v :=
    Finset.sum_subset hγs fun v _ hv => by simp [frameWeights, hv]
  have hwq1 : ∑ v ∈ s, wq v = 1 := by
    rw [← Finset.sum_subset hγs fun v _ hv => hwq0 v hv]; exact sum_frameWeights Φ (f x)
  set α : E → ℝ := fun v => β v + ξ v - wq v
  have hbxq : b + (x - q) = ∑ v ∈ s, α v • v := by
    rw [hb, hq, ← hξx]
    simp only [α, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  set ζ : E → ℝ := fun v => β v + t * (α v - β v)
  have hz : AffineMap.lineMap b (b + (x - q)) t = ∑ v ∈ s, ζ v • v := by
    rw [hbxq, hb, lineMap_sum]
  have hζ1 : ∑ v ∈ s, ζ v = 1 := by
    simp only [ζ, α, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hβ1, hξ1,
      hwq1]
    ring
  have hζoff : ∀ v ∉ γ, ζ v = t * ξ v := fun v hv => by
    simp only [ζ, α, β, hwq0 v hv, hv, ↓reduceIte]; ring
  -- the image of the link point
  have hbs : b ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hγs) (bary_mem hne)
  have hAb : A b = vcentre (fun e : γ => f e.1) := by rw [← hA hbs, hbdef, f_bary hf hγ]
  have hG := Φ.isGaugeAt hlam0 hδ
  have hGz : Φ.gauge lam δ (A (AffineMap.lineMap b (b + (x - q)) t)) = 1 :=
    Φ.gauge_of_mem_link hδ hlink
  have hζ0 : ∀ v ∈ s, 0 ≤ ζ v := by
    by_contra hneg
    simp only [not_forall, not_le] at hneg
    obtain ⟨v₀, hv₀, hv₀neg⟩ := hneg
    obtain ⟨e₀, he₀, hlt, hmin, hnn, hzero⟩ :=
      exists_first_zero (β := β) (ζ := ζ) (fun v _ => hβ0 v) ⟨v₀, hv₀, by linarith [hβ0 v₀]⟩
    have hden₀ : 0 < β e₀ - ζ e₀ := by linarith
    have ht₀0 : 0 ≤ β e₀ / (β e₀ - ζ e₀) := div_nonneg (hβ0 e₀) hden₀.le
    have ht₀1 : β e₀ / (β e₀ - ζ e₀) < 1 := by
      have h1 := hmin e₀ he₀ v₀ hv₀ (by linarith [hβ0 v₀])
      have hden : 0 < β v₀ - ζ v₀ := by linarith [hβ0 v₀]
      exact lt_of_le_of_lt h1 ((div_lt_one hden).2 (by linarith))
    have he₀γ : e₀ ∈ γ := by
      by_contra hn
      have h1 : β e₀ = 0 := by simp [β, hn]
      rw [hζoff e₀ hn, h1] at hlt
      linarith [mul_nonneg ht (hξ0 e₀)]
    have hβe₀ : 0 < β e₀ := by
      simp only [β, he₀γ, ↓reduceIte]
      have := Finset.card_pos.2 hne; positivity
    have hP := mem_convexHull_erase hnn (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hβ1, hζ1]
      ring) hzero
    have hbnot : b ∉ convexHull ℝ ((s.erase e₀ : Finset E) : Set E) := by
      rw [hb]; exact not_mem_convexHull_erase (L.indep hs) hβ1 he₀ hβe₀
    have herase : s.erase e₀ ∈ L.faces := by
      refine L.down_closed hs (Finset.erase_subset e₀ s) ?_
      by_contra hne'
      rw [Finset.not_nonempty_iff_eq_empty] at hne'
      rw [hne', Finset.coe_empty, convexHull_empty] at hP
      exact hP
    have hPs := convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset e₀ s)) hP
    have hfarP := hfar _ herase hbnot _ hP (hsX hPs)
    have hPline : ∑ v ∈ s, (β v + β e₀ / (β e₀ - ζ e₀) * (ζ v - β v)) • v =
        AffineMap.lineMap b (AffineMap.lineMap b (b + (x - q)) t) (β e₀ / (β e₀ - ζ e₀)) := by
      rw [hz, hb, lineMap_sum]
    have hval : Φ.gauge lam δ (f (∑ v ∈ s, (β v + β e₀ / (β e₀ - ζ e₀) * (ζ v - β v)) • v)) =
        β e₀ / (β e₀ - ζ e₀) := by
      rw [hA hPs, hPline, AffineMap.apply_lineMap, hAb, hG.lineMap _ _ ht₀0, hGz, mul_one]
    rw [hval] at hfarP
    linarith
  rw [hz]
  exact Finset.mem_convexHull'.2 ⟨ζ, hζ0, hζ1, rfl⟩

/-- **W2: the join form** (Weber's `f(st σ^r) ∩ ∂N = f(lk σ^r) * f(∂σ^r)`, without Lickorish's
cone unknotting). Let `f` be affine on `L`, `γ` a simplex of `L` with `f x = f y → x = y` for
`x ∈ X`, `y ∈ γ`, `0 < λ ≤ 1`, `δ > 0` with the far condition, and `s ⊇ γ` a simplex of `L` with
`conv s ⊆ X`. Then the points of `conv s` mapped to `∂N` form the join of those of `γ`
(`f(∂γ_λ)`, `gauge_eq_one_iff_mem_homothety`) and the link part: the points of `conv s` mapped to
the cube sphere `Φ.link δ`. -/
theorem join_form (hf : AffOn L f) (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m)
    [Nonempty γ] {X : Set E}
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hδ : 0 < δ)
    (hfar : FarCond L f X (bary γ) (Φ.gauge lam δ)) {s : Finset E} (hs : s ∈ L.faces)
    (hγs : γ ⊆ s) (hsX : convexHull ℝ (s : Set E) ⊆ X) :
    {x | x ∈ convexHull ℝ (s : Set E) ∧ Φ.gauge lam δ (f x) = 1} =
      joinSet {x | x ∈ convexHull ℝ (γ : Set E) ∧ Φ.gauge lam δ (f x) = 1}
        {z | z ∈ convexHull ℝ (s : Set E) ∧ f z ∈ Φ.link δ} := by
  classical
  have hne := L.nonempty_of_mem_faces hγ
  obtain ⟨A, hA⟩ := hf s hs
  have hγsc : convexHull ℝ (γ : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hγs)
  have hAγ : ∀ e ∈ γ, A e = f e := fun e he => (hA (hγsc (subset_convexHull ℝ _ he))).symm
  have hbs : bary γ ∈ convexHull ℝ (s : Set E) := hγsc (bary_mem hne)
  have hAb : A (bary γ) = vcentre (fun e : γ => f e.1) := by rw [← hA hbs, f_bary hf hγ]
  have hcard : (Fintype.card γ : ℝ) = #γ := by rw [Fintype.card_coe]
  have hn0 : (0 : ℝ) < #γ := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  ext x
  constructor
  · rintro ⟨hxs, hxG⟩
    set y := f x with hy
    set q := ∑ e ∈ γ, frameWeights Φ y e • e with hq
    have hAx : A x = y := (hA hxs).symm
    have hAq : A q = Φ.proj y := affine_frameWeights Φ A hAγ y
    set θ := ‖Φ.ω y‖ / δ with hθ
    have hP : Φ.gaugeP lam y = 1 - θ := by unfold TubeFrame.gauge at hxG; linarith
    have hθ1 : θ ≤ 1 := by linarith [Φ.gaugeP_nonneg hlam0 y]
    have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg _) hδ.le
    -- lower bound for the frame weights
    have hwq : ∀ e ∈ γ, (1 - lam * (1 - θ)) / #γ ≤ frameWeights Φ y e := by
      intro e he
      have h1 := (Φ.gaugeP_le_iff hlam0 y (1 - θ)).1 hP.le ⟨e, he⟩
      rw [hcard] at h1
      simp only [frameWeights, he, dite_true]
      rw [div_le_iff₀ hn0]
      linarith
    rcases hθ0.eq_or_lt with h0 | h0
    · -- `θ = 0`: `x` lies in `γ`
      have hω : Φ.ω y = 0 := by
        have : ‖Φ.ω y‖ = 0 := by
          rw [hθ, eq_comm, div_eq_zero_iff] at h0; exact h0.resolve_right hδ.ne'
        exact norm_eq_zero.1 this
      have hqγ : q ∈ convexHull ℝ (γ : Set E) := by
        refine Finset.mem_convexHull'.2 ⟨_, fun e he => le_trans ?_ (hwq e he),
          sum_frameWeights Φ y, rfl⟩
        rw [← h0, sub_zero, mul_one]
        exact div_nonneg (by linarith) hn0.le
      have hfq : f q = y := by
        rw [hA (hγsc hqγ), hAq, ← Φ.eq_proj_of_ω_eq_zero hω]
      have hxq : x = q := hinj x (hsX hxs) q hqγ hfq.symm
      refine Or.inl (Or.inl ⟨?_, hxG⟩)
      rw [hxq]; exact hqγ
    · have hω : Φ.ω y ≠ 0 := fun h => by
        rw [hθ, h, norm_zero, zero_div] at h0; exact lt_irrefl _ h0
      set z := AffineMap.lineMap (bary γ) (bary γ + (x - q)) θ⁻¹ with hz
      have hAz : A z = Φ.linkPt δ y := by
        rw [hz, AffineMap.apply_lineMap, affineMap_add_sub, hAb, hAx, hAq]
        rfl
      have hAzl : A z ∈ Φ.link δ := hAz ▸ Φ.mem_link_linkPt hδ hω
      have hzs : z ∈ convexHull ℝ (s : Set E) :=
        mem_convexHull_of_link hγ Φ hf hlam0 hδ hfar hs hγs hsX hxs (inv_nonneg.2 h0.le) A hA
          hAzl
      have hfz : f z ∈ Φ.link δ := by rw [hA hzs]; exact hAzl
      rcases hθ1.eq_or_lt with h1 | h1
      · -- `θ = 1`: `x` is a link point
        have hwq1 : ∀ e ∈ γ, frameWeights Φ y e = (#γ : ℝ)⁻¹ := by
          intro e he
          have := Φ.μ_eq_of_gaugeP_nonpos hlam0 (by rw [hP, h1, sub_self]) ⟨e, he⟩
          simp only [frameWeights, he, dite_true, this, hcard]
        have hqb : q = bary γ := Finset.sum_congr rfl fun e he => by rw [hwq1 e he]
        have hxz : x = z := by
          rw [hz, h1, inv_one, AffineMap.lineMap_apply_one, hqb]; abel
        refine Or.inl (Or.inr ⟨?_, ?_⟩) <;> rw [hxz]
        · exact hzs
        · exact hfz
      · -- `0 < θ < 1`: `x` is on the segment from a base point to a link point
        set a' := AffineMap.lineMap (bary γ) q (1 - θ)⁻¹ with ha'
        have h1θ : 0 < 1 - θ := by linarith
        have ha'γ : a' ∈ convexHull ℝ (γ : Set E) := by
          rw [ha', hq, lineMap_bary_sum]
          refine Finset.mem_convexHull'.2 ⟨_, fun e he => ?_, ?_, rfl⟩
          · have h2 := hwq e he
            rw [div_le_iff₀ hn0] at h2
            have heq : (#γ : ℝ)⁻¹ + (1 - θ)⁻¹ * (frameWeights Φ y e - (#γ : ℝ)⁻¹) =
                (#γ : ℝ)⁻¹ * (1 - θ)⁻¹ * ((1 - θ) - 1 + frameWeights Φ y e * #γ) := by
              field_simp; ring
            rw [heq]
            refine mul_nonneg (by positivity) ?_
            nlinarith
          · rw [Finset.sum_add_distrib, sum_inv_card_finset hne, ← Finset.mul_sum,
              Finset.sum_sub_distrib, sum_frameWeights Φ y, sum_inv_card_finset hne, sub_self,
              mul_zero, add_zero]
        have hAa' : A a' = Φ.basePt δ y := by
          rw [ha', AffineMap.apply_lineMap, hAb, hAq]
          rfl
        have hfa' : Φ.gauge lam δ (f a') = 1 := by
          have hb' := Φ.mem_base_basePt hxG h1
          rw [hA (hγsc ha'γ), hAa', TubeFrame.gauge, hb'.1, hb'.2, norm_zero, zero_div,
            add_zero]
        refine Or.inr (mem_iUnion₂.2 ⟨a', ⟨ha'γ, hfa'⟩, mem_iUnion₂.2 ⟨z, ⟨hzs, hfz⟩,
          ⟨1 - θ, θ, h1θ.le, h0.le, by ring, ?_⟩⟩⟩)
        rw [ha', hz, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', smul_add,
          smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1θ.ne', mul_inv_cancel₀ h0.ne',
          one_smul, one_smul]
        module
  · rintro ((⟨hxγ, hxG⟩ | ⟨hxs, hxl⟩) | hseg)
    · exact ⟨hγsc hxγ, hxG⟩
    · exact ⟨hxs, Φ.gauge_of_mem_link hδ hxl⟩
    · obtain ⟨a', ⟨ha'γ, ha'G⟩, hseg⟩ := mem_iUnion₂.1 hseg
      obtain ⟨z, ⟨hzs, hzl⟩, hxseg⟩ := mem_iUnion₂.1 hseg
      have hxs : x ∈ convexHull ℝ (s : Set E) :=
        (convex_convexHull ℝ _).segment_subset (hγsc ha'γ) hzs hxseg
      refine ⟨hxs, ?_⟩
      have hω' := ω_f_of_mem hf hγ Φ ha'γ
      have hbase : f a' ∈ Φ.base lam := ⟨hω', by
        rw [TubeFrame.gauge, hω', norm_zero, zero_div, add_zero] at ha'G; exact ha'G⟩
      rw [Φ.gauge_eq_one_iff hlam0 hδ]
      refine Or.inr (mem_iUnion₂.2 ⟨f a', hbase, mem_iUnion₂.2 ⟨f z, hzl, ?_⟩⟩)
      obtain ⟨s₁, t₁, hs₁, ht₁, hst, rfl⟩ := hxseg
      rw [hA hxs, Convex.combo_affine_apply hst, ← hA (hγsc ha'γ), ← hA hzs]
      exact ⟨s₁, t₁, hs₁, ht₁, hst, rfl⟩

/-- **W2 for the whole star.** Every point of `X` mapped to `∂N` lies in a simplex `s ⊇ γ` with
`conv s ⊆ X`, in the join of the points of `γ` mapped to `∂N` and the link part of `s`. -/
theorem join_form_of_mem (hf : AffOn L f) {X : Set E} (hX : PLGen.IsSubOf L X)
    (hXL : X ⊆ L.space) (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ]
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hδ : 0 < δ)
    (hfar : FarCond L f X (bary γ) (Φ.gauge lam δ)) {x : E} (hxX : x ∈ X)
    (hxG : Φ.gauge lam δ (f x) = 1) :
    ∃ s ∈ L.faces, γ ⊆ s ∧ convexHull ℝ (s : Set E) ⊆ X ∧
      x ∈ joinSet {x | x ∈ convexHull ℝ (γ : Set E) ∧ Φ.gauge lam δ (f x) = 1}
        {z | z ∈ convexHull ℝ (s : Set E) ∧ f z ∈ Φ.link δ} := by
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hXL hxX)
  have hxs' := intrinsicInterior_subset hxs
  have hbs : bary γ ∈ convexHull ℝ (s : Set E) := by
    by_contra hbs
    have := hfar s hs hbs x hxs' hxX
    linarith
  have hγs := subset_of_bary_mem hγ hs hbs
  have hsX : convexHull ℝ (s : Set E) ⊆ X := hX s hs ⟨x, hxs, hxX⟩
  refine ⟨s, hs, hγs, hsX, ?_⟩
  rw [← join_form hf hγ Φ hinj hlam0 hlam1 hδ hfar hs hγs hsX]
  exact ⟨hxs', hxG⟩

/-- The weights of the point `lineMap b (b + (x - q)) t` on a simplex `s ⊇ γ`, for
`x = ∑ ξ v • v` (`q` the point of `aff γ` with the frame weights of `f x`). -/
theorem lineMap_link_weights [DecidableEq E] (Φ : TubeFrame (fun e : γ => f e.1) m)
    {s : Finset E} (hγs : γ ⊆ s) {x : E} {ξ : E → ℝ} (hξx : ∑ v ∈ s, ξ v • v = x) (t : ℝ) :
    AffineMap.lineMap (bary γ) (bary γ + (x - ∑ e ∈ γ, frameWeights Φ (f x) e • e)) t =
      ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) + t * (ξ v - frameWeights Φ (f x) v)) • v := by
  have hq : ∑ e ∈ γ, frameWeights Φ (f x) e • e = ∑ v ∈ s, frameWeights Φ (f x) v • v :=
    Finset.sum_subset hγs fun v _ hv => by simp [frameWeights, hv]
  have hbxq : bary γ + (x - ∑ e ∈ γ, frameWeights Φ (f x) e • e) =
      ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) + ξ v - frameWeights Φ (f x) v) • v := by
    rw [bary_eq_sum hγs, hq, ← hξx]
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [hbxq, bary_eq_sum hγs, lineMap_sum]
  exact Finset.sum_congr rfl fun v _ => by ring_nf

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An affine map on a point of `conv s`, split into the part on `γ ⊆ s` and the rest. -/
theorem affineMap_split {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
    [Module ℝ V] [DecidableEq E] (M : E →ᵃ[ℝ] V) {s γ : Finset E} (hγs : γ ⊆ s) {ζ : E → ℝ}
    (hζ1 : ∑ v ∈ s, ζ v = 1) {τ : ℝ} (hτ : τ = ∑ v ∈ s \ γ, ζ v) (hτ0 : τ ≠ 0) :
    M (∑ v ∈ s, ζ v • v) = ∑ v ∈ γ, ζ v • M v + τ • M (∑ v ∈ s \ γ, (ζ v / τ) • v) := by
  have h1 : ∑ v ∈ s \ γ, ζ v / τ = 1 := by rw [← Finset.sum_div, ← hτ, div_self hτ0]
  have e1 := affineMap_sum_smul M s ζ id hζ1
  have e2 := affineMap_sum_smul M (s \ γ) _ id h1
  simp only [id] at e1 e2
  rw [e1, e2, Finset.smul_sum, ← Finset.sum_sdiff hγs, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_smul, mul_div_cancel₀ _ hτ0]

/-- **The link map**: the radial lift of a point `w` of the link `conv (s ∖ γ)` to the link part of
`s` (the point of `conv s` over the transversal part of `f w`, mapped to the cube sphere). -/
def linkMap [DecidableEq E] (Φ : TubeFrame (fun e : γ => f e.1) m) (δ : ℝ) (w : E) : E :=
  AffineMap.lineMap (bary γ) (bary γ + (w - ∑ e ∈ γ, frameWeights Φ (f w) e • e))
    (δ / ‖Φ.ω (f w)‖)

/-- **The link part of `s` is the link of `γ` in `s`**: `linkMap` maps `conv (s ∖ γ)` bijectively
onto the points of `conv s` mapped to the cube sphere `Φ.link δ` (Weber's `f(V⁺)`). -/
theorem bijOn_linkMap (hf : AffOn L f) (hγ : γ ∈ L.faces) (Φ : TubeFrame (fun e : γ => f e.1) m)
    [Nonempty γ] [DecidableEq E] {X : Set E}
    (hinj : ∀ x ∈ X, ∀ y ∈ convexHull ℝ (γ : Set E), f x = f y → x = y) {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hδ : 0 < δ)
    (hfar : FarCond L f X (bary γ) (Φ.gauge lam δ)) {s : Finset E} (hs : s ∈ L.faces)
    (hγs : γ ⊆ s) (hsX : convexHull ℝ (s : Set E) ⊆ X) :
    Set.BijOn (linkMap Φ δ) (convexHull ℝ ((s \ γ : Finset E) : Set E))
      {z | z ∈ convexHull ℝ (s : Set E) ∧ f z ∈ Φ.link δ} := by
  have hne := L.nonempty_of_mem_faces hγ
  obtain ⟨A, hA⟩ := hf s hs
  have hγsc : convexHull ℝ (γ : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hγs)
  have hsγc : convexHull ℝ ((s \ γ : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 Finset.sdiff_subset)
  have hAγ : ∀ e ∈ γ, A e = f e := fun e he => (hA (hγsc (subset_convexHull ℝ _ he))).symm
  have hbs : bary γ ∈ convexHull ℝ (s : Set E) := hγsc (bary_mem hne)
  have hAb : A (bary γ) = vcentre (fun e : γ => f e.1) := by rw [← hA hbs, f_bary hf hγ]
  have hG := Φ.isGaugeAt hlam0 hδ
  have hcard : (Fintype.card γ : ℝ) = #γ := by rw [Fintype.card_coe]
  have hn0 : (0 : ℝ) < #γ := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  -- weights of a point of the link `conv (s ∖ γ)` on `s`
  have hlinkw : ∀ w ∈ convexHull ℝ ((s \ γ : Finset E) : Set E), ∃ ξ : E → ℝ,
      (∀ v, 0 ≤ ξ v) ∧ (∀ v ∉ s \ γ, ξ v = 0) ∧ ∑ v ∈ s, ξ v = 1 ∧ ∑ v ∈ s, ξ v • v = w := by
    intro w hw
    obtain ⟨ξ, hξ0, hξs, hξ1, hξw⟩ := exists_weights hw
    refine ⟨ξ, hξ0, hξs, ?_, ?_⟩
    · rw [← hξ1]
      exact (Finset.sum_subset Finset.sdiff_subset fun v _ hv => hξs v hv).symm
    · rw [← hξw]
      exact (Finset.sum_subset Finset.sdiff_subset fun v _ hv => by rw [hξs v hv, zero_smul]).symm
  -- the transversal part of `f w` does not vanish
  have hω : ∀ w ∈ convexHull ℝ ((s \ γ : Finset E) : Set E), Φ.ω (f w) ≠ 0 := by
    intro w hw hω0
    obtain ⟨ξ, hξ0, hξs, hξ1, hξw⟩ := hlinkw w hw
    have hsγ : (s \ γ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.coe_empty, convexHull_empty] at hw
      exact hw
    have hsγL : s \ γ ∈ L.faces := L.down_closed hs Finset.sdiff_subset hsγ
    have hbnot : bary γ ∉ convexHull ℝ ((s \ γ : Finset E) : Set E) := fun h =>
      (Finset.disjoint_left.1 Finset.sdiff_disjoint) (subset_of_bary_mem hγ hsγL h hne.choose_spec)
        hne.choose_spec
    have hGw : 1 < Φ.gauge lam δ (f w) := hfar _ hsγL hbnot w hw (hsX (hsγc hw))
    set t₀ := (Φ.gauge lam δ (f w))⁻¹
    have ht₀ : 0 < t₀ := inv_pos.2 (by linarith)
    have ht₀1 : t₀ ≤ 1 := inv_le_one_of_one_le₀ hGw.le
    set p := AffineMap.lineMap (bary γ) w t₀
    have hps : p ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).lineMap_mem hbs (hsγc hw) ⟨ht₀.le, ht₀1⟩
    have hfp : f p = AffineMap.lineMap (vcentre (fun e : γ => f e.1)) (f w) t₀ := by
      rw [hA hps, AffineMap.apply_lineMap, hAb, ← hA (hsγc hw)]
    have hωp : Φ.ω (f p) = 0 := by rw [hfp, Φ.ω_lineMap, hω0, smul_zero]
    have hPp : Φ.gaugeP lam (f p) = 1 := by
      rw [hfp, Φ.gaugeP_lineMap lam _ ht₀.le]
      have : Φ.gaugeP lam (f w) = Φ.gauge lam δ (f w) := by
        rw [TubeFrame.gauge, hω0, norm_zero, zero_div, add_zero]
      rw [this, inv_mul_cancel₀ (by linarith)]
    -- `f p` is the image of a point of `γ`
    have hwq : ∀ e ∈ γ, 0 ≤ frameWeights Φ (f p) e := by
      intro e he
      have h1 := (Φ.gaugeP_le_iff hlam0 (f p) 1).1 hPp.le ⟨e, he⟩
      rw [hcard] at h1
      simp only [frameWeights, he, dite_true]
      nlinarith
    set x' := ∑ e ∈ γ, frameWeights Φ (f p) e • e
    have hx'γ : x' ∈ convexHull ℝ (γ : Set E) :=
      Finset.mem_convexHull'.2 ⟨_, hwq, sum_frameWeights Φ (f p), rfl⟩
    have hfx' : f x' = f p := by
      rw [hA (hγsc hx'γ), affine_frameWeights Φ A hAγ, ← Φ.eq_proj_of_ω_eq_zero hωp]
    have hpx' : p = x' := hinj p (hsX hps) x' hx'γ hfx'.symm
    -- but `p` has positive weight off `γ`
    obtain ⟨v, hv⟩ := hsγ
    have hξv : ∃ v ∈ s \ γ, 0 < ξ v := by
      by_contra h
      simp only [not_exists, not_and, not_lt] at h
      have : ∑ v ∈ s, ξ v = 0 := Finset.sum_eq_zero fun u hu => by
        by_cases hu' : u ∈ s \ γ
        · exact le_antisymm (h u hu') (hξ0 u)
        · exact hξs u hu'
      linarith
    obtain ⟨u, hu, hξu⟩ := hξv
    have hpw : p = ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) +
        t₀ * (ξ v - (if v ∈ γ then (#γ : ℝ)⁻¹ else 0))) • v := by
      rw [← lineMap_sum, ← bary_eq_sum hγs, hξw]
    have hx's : x' = ∑ v ∈ s, frameWeights Φ (f p) v • v :=
      Finset.sum_subset hγs fun v _ hv => by simp [frameWeights, hv]
    have hsum : ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) +
        t₀ * (ξ v - (if v ∈ γ then (#γ : ℝ)⁻¹ else 0))) = ∑ v ∈ s, frameWeights Φ (f p) v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hξ1,
        sum_bary_weights hγs hne, sub_self, mul_zero, add_zero,
        ← Finset.sum_subset hγs fun v _ hv => by simp [frameWeights, hv],
        sum_frameWeights Φ (f p)]
    have hcoef := (L.indep hs).eq_of_sum_eq_sum_subtype hsum (hpw.symm.trans (hpx'.trans hx's))
      u (Finset.sdiff_subset hu)
    have huγ : u ∉ γ := (Finset.mem_sdiff.1 hu).2
    simp only [huγ, ↓reduceIte, frameWeights, dite_false, zero_add, sub_zero] at hcoef
    have := mul_pos ht₀ hξu
    linarith
  -- the image of a link point
  have hAlink : ∀ w ∈ convexHull ℝ ((s \ γ : Finset E) : Set E),
      A (linkMap Φ δ w) = Φ.linkPt δ (f w) := by
    intro w hw
    rw [linkMap, AffineMap.apply_lineMap, affineMap_add_sub, hAb, ← hA (hsγc hw),
      affine_frameWeights Φ A hAγ, TubeFrame.linkPt, inv_div]
  have hmaps : ∀ w ∈ convexHull ℝ ((s \ γ : Finset E) : Set E),
      linkMap Φ δ w ∈ convexHull ℝ (s : Set E) ∧ f (linkMap Φ δ w) ∈ Φ.link δ := by
    intro w hw
    have hl : A (linkMap Φ δ w) ∈ Φ.link δ := by
      rw [hAlink w hw]; exact Φ.mem_link_linkPt hδ (hω w hw)
    have hmem : linkMap Φ δ w ∈ convexHull ℝ (s : Set E) :=
      mem_convexHull_of_link hγ Φ hf hlam0 hδ hfar hs hγs hsX (hsγc hw)
        (div_nonneg hδ.le (norm_nonneg _)) A hA hl
    exact ⟨hmem, by rw [hA hmem]; exact hl⟩
  refine ⟨fun w hw => hmaps w hw, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun z hz => ?_⟩
  · -- injectivity: compare the weights off `γ`
    obtain ⟨ξ₁, -, hξ₁s, hξ₁1, hξ₁w⟩ := hlinkw w₁ hw₁
    obtain ⟨ξ₂, -, hξ₂s, hξ₂1, hξ₂w⟩ := hlinkw w₂ hw₂
    have ht₁ : 0 < δ / ‖Φ.ω (f w₁)‖ := div_pos hδ (norm_pos_iff.2 (hω w₁ hw₁))
    have hsums := (lineMap_link_weights Φ hγs hξ₁w _).symm.trans
      (heq.trans (lineMap_link_weights Φ hγs hξ₂w _))
    have hwsum : ∀ (w : E) (ξ : E → ℝ) (t : ℝ), ∑ v ∈ s, ξ v = 1 →
        ∑ v ∈ s, ((if v ∈ γ then (#γ : ℝ)⁻¹ else 0) + t * (ξ v - frameWeights Φ (f w) v)) = 1 := by
      intro w ξ t hξ1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hξ1,
        sum_bary_weights hγs hne, ← Finset.sum_subset hγs fun v _ hv => by simp [frameWeights, hv],
        sum_frameWeights Φ (f w), sub_self, mul_zero, add_zero]
    have hcoef := (L.indep hs).eq_of_sum_eq_sum_subtype
      ((hwsum w₁ ξ₁ _ hξ₁1).trans (hwsum w₂ ξ₂ _ hξ₂1).symm) hsums
    have hoff : ∀ v ∈ s \ γ, δ / ‖Φ.ω (f w₁)‖ * ξ₁ v = δ / ‖Φ.ω (f w₂)‖ * ξ₂ v := by
      intro v hv
      have := hcoef v (Finset.sdiff_subset hv)
      have hvγ := (Finset.mem_sdiff.1 hv).2
      simpa [hvγ, frameWeights] using this
    have hsd : ∀ ξ : E → ℝ, (∀ v ∉ s \ γ, ξ v = 0) → ∑ v ∈ s \ γ, ξ v = ∑ v ∈ s, ξ v :=
      fun ξ hξ => Finset.sum_subset Finset.sdiff_subset fun v _ hv => hξ v hv
    have htt : δ / ‖Φ.ω (f w₁)‖ = δ / ‖Φ.ω (f w₂)‖ := by
      have h := Finset.sum_congr rfl hoff
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsd ξ₁ hξ₁s, hsd ξ₂ hξ₂s, hξ₁1, hξ₂1] at h
      simpa using h
    have hξ : ∀ v ∈ s, ξ₁ v = ξ₂ v := by
      intro v hv
      by_cases hv' : v ∈ s \ γ
      · have := hoff v hv'
        rw [htt] at this
        exact mul_left_cancel₀ (htt ▸ ht₁).ne' this
      · rw [hξ₁s v hv', hξ₂s v hv']
    rw [← hξ₁w, ← hξ₂w]
    exact Finset.sum_congr rfl fun v hv => by rw [hξ v hv]
  · -- surjectivity: the link point of `z` comes from the normalized weights of `z` off `γ`
    obtain ⟨hzs, hzl⟩ := hz
    obtain ⟨ζ, hζ0, hζs, hζ1, hζz⟩ := exists_weights hzs
    set τ := ∑ v ∈ s \ γ, ζ v with hτdef
    have hτ : 0 < τ := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hζ0 v) fun h0 => ?_
      have hz0 : ∀ v ∈ s \ γ, ζ v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hζ0 v).1 h0.symm
      have hoff : ∀ v ∈ s, v ∉ γ → ζ v = 0 := fun v hv hvγ =>
        hz0 v (Finset.mem_sdiff.2 ⟨hv, hvγ⟩)
      have hzγ : z ∈ convexHull ℝ (γ : Set E) := by
        refine Finset.mem_convexHull'.2 ⟨ζ, fun v _ => hζ0 v, ?_, ?_⟩
        · rw [Finset.sum_subset hγs hoff, hζ1]
        · rw [Finset.sum_subset hγs fun v hv hvγ => by rw [hoff v hv hvγ, zero_smul], hζz]
      have := hzl.2
      rw [ω_f_of_mem hf hγ Φ hzγ, norm_zero] at this
      exact hδ.ne this
    set w := ∑ v ∈ s \ γ, (ζ v / τ) • v with hwdef
    have hw : w ∈ convexHull ℝ ((s \ γ : Finset E) : Set E) :=
      Finset.mem_convexHull'.2 ⟨_, fun v _ => div_nonneg (hζ0 v) hτ.le,
        by rw [← Finset.sum_div, div_self hτ.ne'], rfl⟩
    refine ⟨w, hw, ?_⟩
    have hAw : A w = f w := (hA (hsγc hw)).symm
    have hAz : A z = f z := (hA hzs).symm
    -- `μ` and `ω` of `f z` in terms of `f w`
    have hμz : ∀ e (he : e ∈ γ), (#γ : ℝ)⁻¹ = ζ e + τ * Φ.μ ⟨e, he⟩ (f w) := by
      intro e he
      have h := affineMap_split ((Φ.μ ⟨e, he⟩).comp A) hγs hζ1 hτdef hτ.ne'
      rw [hζz, AffineMap.comp_apply, hAz, hzl.1 ⟨e, he⟩, hcard, ← hwdef, AffineMap.comp_apply,
        hAw, smul_eq_mul] at h
      rw [h]
      congr 1
      rw [Finset.sum_eq_single e]
      · rw [AffineMap.comp_apply, hAγ e he, Φ.μ_self, smul_eq_mul, mul_one]
      · intro v hv hve
        rw [AffineMap.comp_apply, hAγ v hv,
          Φ.μ_ne ⟨e, he⟩ ⟨v, hv⟩ fun h => hve (congrArg Subtype.val h).symm, smul_zero]
      · intro h; exact absurd he h
    have hωz : Φ.ω (f z) = τ • Φ.ω (f w) := by
      have h := affineMap_split (Φ.ω.comp A) hγs hζ1 hτdef hτ.ne'
      rw [hζz, AffineMap.comp_apply, hAz, ← hwdef, AffineMap.comp_apply, hAw] at h
      rw [h, Finset.sum_eq_zero fun v hv => by
        rw [AffineMap.comp_apply, hAγ v hv, Φ.ω_vertex ⟨v, hv⟩, smul_zero], zero_add]
    have ht : δ / ‖Φ.ω (f w)‖ = τ := by
      have h := hzl.2
      rw [hωz, norm_smul, Real.norm_of_nonneg hτ.le] at h
      rw [← h, mul_div_assoc, div_self (norm_pos_iff.2 (hω w hw)).ne', mul_one]
    -- compare the weights
    set ξ : E → ℝ := fun v => if v ∈ γ then 0 else ζ v / τ
    have hξw : ∑ v ∈ s, ξ v • v = w := by
      rw [hwdef, ← Finset.sum_sdiff hγs, Finset.sum_eq_zero (s := γ) fun v hv => by simp [ξ, hv],
        add_zero]
      exact Finset.sum_congr rfl fun v hv => by simp [ξ, (Finset.mem_sdiff.1 hv).2]
    rw [linkMap, lineMap_link_weights Φ hγs hξw, ht, ← hζz]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    by_cases hvγ : v ∈ γ
    · simp only [ξ, hvγ, ↓reduceIte, frameWeights, dite_true]
      linarith [hμz v hvγ]
    · simp only [ξ, hvγ, ↓reduceIte, frameWeights, dite_false, zero_add, sub_zero]
      field_simp

end Tube

/-! ### W1 in the situation of Prop. 7 -/

section Weber

variable {N : ℕ}

/-- `|L| ∪ σ` is a closed union of simplices of a subdivision `L₁` of `K`. -/
theorem weberSpace_props {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ : Finset (Fin (N + 1))} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)} (hL₁ : IsSubdiv K L₁)
    (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) :
    PLGen.IsSubOf L₁ (spaceOf S ∪ face σ) ∧ spaceOf S ∪ face σ ⊆ L₁.space ∧
      IsClosed (spaceOf S ∪ face σ) := by
  have hSfin : S.Finite := (Set.toFinite K.faces).subset hSK
  refine ⟨?_, ?_, ?_⟩
  · intro s hs ⟨x, hxs, hxX⟩
    rcases hxX with hx | hx
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      exact (hL₁.isSubOf τ (hSK hτ) s hs ⟨x, hxs, hxτ⟩).trans fun y hy =>
        Or.inl (mem_iUnion₂.2 ⟨τ, hτ, hy⟩)
    · exact (hL₁.isSubOf σ hσK s hs ⟨x, hxs, hx⟩).trans fun y hy => Or.inr hy
  · rw [hL₁.space_eq]
    rintro x (hx | hx)
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      exact face_subset_space (hSK hτ) hxτ
    · exact face_subset_space hσK hx
  · refine IsClosed.union ?_ (isCompact_face σ).isClosed
    exact hSfin.isClosed_biUnion fun τ _ => (isCompact_face τ).isClosed

/-- **W1 in the situation of Prop. 7.** Let `f` be affine on a subdivision `L₁` of `K`, satisfy
Weber's invariant, and be injective on `|L|` (faces `S`), let `σ` be a face of `K`, and `γ` a
simplex of `L₁` in `σ ∩ |L|` (for instance in the common face `σ ∩ τ` of Prop. 7). For a frame
`Φ` of `f(γ)` (`exists_tubeFrame_of_injOn`) and `0 < λ < 1`, for all small `δ`: the far
condition holds for `X = |L| ∪ σ`, and the part of `X` mapped into Weber's neighbourhood
`N = {Φ.gauge λ δ ≤ 1}` is the cone from the barycentre `b` of `γ` over the part mapped to `∂N`,
inside the simplices `s ⊇ γ` of `L₁`, with `f` radial. -/
theorem exists_tube_nbhd_of_weber {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ : Finset (Fin (N + 1))} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)} (hL₁ : IsSubdiv K L₁)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f) (hf : WInv K f) (hSK : S ⊆ K.faces)
    (hσK : σ ∈ K.faces) (hfS : InjOn f (spaceOf S)) {γ : Finset (Fin (N + 1) → ℝ)}
    (hγ : γ ∈ L₁.faces) (hγσ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face σ ∩ spaceOf S)
    {m : ℕ} (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      FarCond L₁ f (spaceOf S ∪ face σ) (bary γ) (Φ.gauge lam δ) ∧
      ∀ x ∈ spaceOf S ∪ face σ, Φ.gauge lam δ (f x) ≤ 1 →
        ∃ s ∈ L₁.faces, γ ⊆ s ∧ x ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
          convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ spaceOf S ∪ face σ ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            f (AffineMap.lineMap (bary γ) x t) = AffineMap.lineMap (f (bary γ)) (f x) t) ∧
          (x ≠ bary γ → ∃ y ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)),
            Φ.gauge lam δ (f y) = 1 ∧ ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap (bary γ) y t) := by
  obtain ⟨hX, hXL, hXc⟩ := weberSpace_props hL₁ hSK hσK
  refine exists_tube_nbhd hL₁.finite hfL hX hXL hXc hγ Φ ?_ hlam0 hlam1
  rintro x (hx | hx) y hy hxy
  · exact hfS hx (hγσ hy).2 hxy
  · exact hf.2.1 σ hσK hx (hγσ hy).1 hxy

end Weber

end TopComb.HW
