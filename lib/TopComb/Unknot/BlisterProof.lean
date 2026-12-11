module

public import TopComb.Unknot.Blister
public import TopComb.PLMfd.Polyhedron
public import TauCeti.Topology.PL.FiniteInf

@[expose] public section

/-!
# Hanging blisters: proof of `TopComb.BlisterStmt`

For a top simplex `B` of the double-point complex `TL` (`#B = c`), with `B̂` its centroid, `B` lies
in a cone facet `vE = v * (D \ {d})` of a top simplex `Σ = v * D` of `C`, and `u = v − D̂`. Two
cases, by the `v`-coordinate of `B̂` in `Σ`:
* **case 1** (`B` in the base of `vE`): a one-sided blister. `a = B̂ + ε (v − B̂)` lies in the
  relative interior of a `c`-simplex `s ⊇ B` of `T` (`exists_apex`), `b` lies slightly below the
  midpoint of `a` and `B̂`, `Z = conv (a, b, B)` with bottom `a B` and top `a b Ḃ` (`Data`);
* **case 2** (`B̂ ∈ relint vE`): a two-sided blister. `a, a' = B̂ ± ε (v − B̂)` on both sides of `B`,
  `b` below `B̂`, `Z = conv (a, a', b, B)`, the union of the two half-blisters `conv (a, b, B)` and
  `conv (a', b, B)`, with bottom `a a' B` and top `a b Ḃ ∪ a' b Ḃ` (`Data2`). The bottom is a
  neighbourhood of `B̊` in `|C₀|`, as (Fr2) requires.

All properties come from barycentric coordinates in the simplices `Σ`, `s` and the half-blisters,
and from one face lemma (`mem_convexHull_filter_of_eq_zero`). The raising map is
`x ↦ x + c μ(x) (b − B̂)`, `μ` the smallest `B`-coordinate, on each half.
-/

noncomputable section

open Set Geometry Metric
open TopComb.RegNbhd (simplexCoord simplexCoord_affineCombination
  simplexCoord_self simplexCoord_ne simplexCoord_nonneg mem_convexHull_iff_simplexCoord
  eq_affineCombination_simplexCoord simplexCoord_eq_zero_of_mem_affineSpan)

namespace TopComb

namespace BlisterProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Convex combinations and affine maps -/

/-- An affine map of a finite convex combination. -/
theorem affine_sum {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (S : Finset E)
    (w : E → ℝ) (hw1 : ∑ y ∈ S, w y = 1) :
    f (∑ y ∈ S, w y • y) = ∑ y ∈ S, w y • f y := by
  have hf : ∀ x, f x = f.linear x + f 0 := fun x => by
    have := f.linear_apply_vsub x 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at this
    rw [this, sub_add_cancel]
  calc f (∑ y ∈ S, w y • y) = f.linear (∑ y ∈ S, w y • y) + f 0 := hf _
    _ = ∑ y ∈ S, w y • f.linear y + (∑ y ∈ S, w y) • f 0 := by
        rw [map_sum, hw1, one_smul]
        simp only [map_smul]
    _ = ∑ y ∈ S, w y • (f.linear y + f 0) := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        simp only [smul_add]
    _ = ∑ y ∈ S, w y • f y := Finset.sum_congr rfl fun y _ => by rw [← hf y]

/-- **The face lemma.** If an affine function `f` is nonnegative on the finite set `S` and vanishes
at `x ∈ conv S`, then `x` lies in the hull of the points of `S` where `f` vanishes. -/
theorem mem_convexHull_filter_of_eq_zero [DecidableEq E] {S : Finset E} (f : E →ᵃ[ℝ] ℝ)
    (hf : ∀ y ∈ S, 0 ≤ f y) {x : E} (hx : x ∈ convexHull ℝ (S : Set E)) (hfx : f x = 0) :
    x ∈ convexHull ℝ ((S.filter fun y => f y = 0 : Finset E) : Set E) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [affine_sum f S w hw1] at hfx
  simp only [smul_eq_mul] at hfx
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hw0 y hy) (hf y hy)).1 hfx
  have hw : ∀ y ∈ S, f y ≠ 0 → w y = 0 := fun y hy hne =>
    (mul_eq_zero.1 (hterm y hy)).resolve_right hne
  refine Finset.mem_convexHull'.2 ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter]
    rw [← hw1]
    refine Finset.sum_congr rfl fun y hy => ?_
    split_ifs with h
    · rfl
    · exact (hw y hy h).symm
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    split_ifs with h
    · rfl
    · rw [hw y hy h, zero_smul]

/-- Coordinates of an explicit affine combination of the vertices. -/
theorem simplexCoord_sum {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (g : E → ℝ)
    (hg : ∑ y ∈ s, g y = 1) (i : s) : simplexCoord hs i (∑ y ∈ s, g y • y) = g i := by
  have h1 : ∑ j : s, g j = 1 := by rw [Finset.sum_coe_sort s g]; exact hg
  have := simplexCoord_affineCombination hs (fun j => g j) h1 i
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    Finset.sum_coe_sort s (fun y => g y • y)] at this

/-- The centroid of a finset. -/
theorem finsetCentroid_eq_sum (s : Finset E) :
    finsetCentroid s = ∑ y ∈ s, (s.card : ℝ)⁻¹ • y := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_inv_card {s : Finset E} (hs : s.Nonempty) : ∑ _y ∈ s, (s.card : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')

/-- The centroid has coordinates `1 / #s`. -/
theorem simplexCoord_centroid {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) (i : s) : simplexCoord hs i (finsetCentroid s) = (s.card : ℝ)⁻¹ :=
  simplexCoord_sum hs (fun _ => (s.card : ℝ)⁻¹) (sum_inv_card hne) i

theorem finsetCentroid_mem_convexHull {s : Finset E} (hne : s.Nonempty) :
    finsetCentroid s ∈ convexHull ℝ (s : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (sum_inv_card hne)
    fun y hy => subset_convexHull ℝ _ hy

theorem finsetCentroid_mem_affineSpan {s : Finset E} (hne : s.Nonempty) :
    finsetCentroid s ∈ affineSpan ℝ (s : Set E) :=
  convexHull_subset_affineSpan _ (finsetCentroid_mem_convexHull hne)

/-- An affine function along a direction `p − q`. -/
theorem affine_add_smul_sub {F : Type*} [AddCommGroup F] [Module ℝ F] (g : E →ᵃ[ℝ] F)
    (x p q : E) (t : ℝ) : g (x + t • (p - q)) = g x + t • (g p - g q) := by
  have h1 := g.linear_apply_vsub (x + t • (p - q)) x
  have h2 := g.linear_apply_vsub p q
  rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul] at h1
  rw [vsub_eq_sub, vsub_eq_sub] at h2
  rw [h2] at h1
  rw [h1]
  abel

/-- The same for continuous affine maps. -/
theorem cAff_add_smul_sub (g : E →ᴬ[ℝ] ℝ) (x p q : E) (t : ℝ) :
    g (x + t • (p - q)) = g x + t * (g p - g q) := by
  have := affine_add_smul_sub g.toAffineMap x p q t
  simpa using this

/-- Coordinates of the midpoint `(1/2) (x + y)`. -/
theorem cAff_half_add (g : E →ᴬ[ℝ] ℝ) (x y : E) :
    g ((1 / 2 : ℝ) • (x + y)) = (g x + g y) / 2 := by
  have h : (1 / 2 : ℝ) • (x + y) = x + (1 / 2 : ℝ) • (y - x) := by module
  rw [h, cAff_add_smul_sub]
  ring

/-- **The apex is off the affine span of a top double-point simplex.** Otherwise the generator
through the centroid would meet `|TL|` in a segment, contradicting Zeeman's condition (1). -/
theorem not_mem_affineSpan {TL : SimplicialComplex ℝ E} {v : E}
    (hfin : ∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite) (hv : v ∉ TL.space)
    {B : Finset E} (hB : B ∈ TL.faces) : v ∉ affineSpan ℝ (B : Set E) := by
  intro hvB
  have hne := TL.nonempty_of_mem_faces hB
  have hBind := TL.indep hB
  set Bc := finsetCentroid B
  have hBcL : Bc ∈ TL.space :=
    TL.convexHull_subset_space hB (finsetCentroid_mem_convexHull hne)
  have hBcv : Bc ≠ v := fun h => hv (h ▸ hBcL)
  set M := ∑ k : B, |simplexCoord hBind k v - (B.card : ℝ)⁻¹|
  have hcpos : (0 : ℝ) < (B.card : ℝ)⁻¹ := by
    have := hne.card_pos
    positivity
  set η := (B.card : ℝ)⁻¹ / (M + 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη : 0 < η := by positivity
  refine Set.Infinite.mono (s := Set.Ioo (1 - η) (1 + η)) (fun t ht => ?_)
    (Set.Ioo_infinite (by linarith)) (hfin Bc hBcv)
  -- the point lies in `aff B` with positive coordinates
  have hmem : v + t • (Bc - v) ∈ affineSpan ℝ (B : Set E) := by
    have h := AffineMap.lineMap_mem (k := ℝ) t hvB (finsetCentroid_mem_affineSpan hne)
    rwa [AffineMap.lineMap_apply_module', add_comm] at h
  have hconv : v + t • (Bc - v) ∈ convexHull ℝ (B : Set E) := by
    refine (mem_convexHull_iff_simplexCoord hBind).2 ⟨hmem, fun k => ?_⟩
    rw [cAff_add_smul_sub, simplexCoord_centroid hBind hne]
    have hk : |simplexCoord hBind k v - (B.card : ℝ)⁻¹| ≤ M :=
      Finset.single_le_sum (f := fun k : B => |simplexCoord hBind k v - (B.card : ℝ)⁻¹|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have ht' : |t - 1| < η := abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    -- coordinate = 1/#B + (t - 1) (1/#B - λ_k v)
    have key : simplexCoord hBind k v + t * ((B.card : ℝ)⁻¹ - simplexCoord hBind k v) =
        (B.card : ℝ)⁻¹ + (t - 1) * ((B.card : ℝ)⁻¹ - simplexCoord hBind k v) := by ring
    rw [key]
    have h1 : |(t - 1) * ((B.card : ℝ)⁻¹ - simplexCoord hBind k v)| < (B.card : ℝ)⁻¹ := by
      rw [abs_mul, abs_sub_comm ((B.card : ℝ)⁻¹)]
      calc |t - 1| * |simplexCoord hBind k v - (B.card : ℝ)⁻¹| ≤ η * M := by
            gcongr
        _ < (B.card : ℝ)⁻¹ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    linarith [neg_abs_le ((t - 1) * ((B.card : ℝ)⁻¹ - simplexCoord hBind k v))]
  exact TL.convexHull_subset_space hB hconv

/-! ### Affine maps on a simplex -/

/-- An affine map on the affine span of a simplex, in barycentric coordinates. -/
theorem affine_simplexCoord {F : Type*} [AddCommGroup F] [Module ℝ F] {S : Finset E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) {x : E} (hx : x ∈ affineSpan ℝ (S : Set E))
    (f : E →ᵃ[ℝ] F) : f x = ∑ y : S, simplexCoord hS y x • f y := by
  obtain ⟨h1, heq⟩ := eq_affineCombination_simplexCoord hS hx
  conv_lhs => rw [heq]
  rw [Finset.map_affineCombination _ _ _ h1, Finset.affineCombination_eq_linear_combination _ _ _ h1]
  rfl

/-- Two affine maps agreeing on the vertices of a simplex agree on its affine span. -/
theorem affine_eq_of_vertices {F : Type*} [AddCommGroup F] [Module ℝ F] {S : Finset E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) (f g : E →ᵃ[ℝ] F) (h : ∀ y ∈ S, f y = g y) (x : E)
    (hx : x ∈ affineSpan ℝ (S : Set E)) : f x = g x := by
  rw [affine_simplexCoord hS hx f, affine_simplexCoord hS hx g]
  exact Finset.sum_congr rfl fun y _ => by rw [h y y.2]

/-- **Local finiteness**: near a point `x`, the space of a finite complex is covered by the
simplices containing `x`. -/
theorem exists_ball_star {T : SimplicialComplex ℝ E} (hT : T.faces.Finite) (x : E) :
    ∃ ε > (0 : ℝ), ∀ y ∈ ball x ε ∩ T.space, ∃ s ∈ T.faces,
      x ∈ convexHull ℝ (s : Set E) ∧ y ∈ convexHull ℝ (s : Set E) := by
  set N : Set E := ⋃ s ∈ {s ∈ T.faces | x ∉ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)
  have hNc : IsClosed N := (hT.subset fun s (hs : s ∈ {s ∈ T.faces |
      x ∉ convexHull ℝ (s : Set E)}) => hs.1).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxN : x ∉ N := fun h => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
    exact hs.2 hxs
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNc.isOpen_compl x hxN
  refine ⟨ε, hε, fun y ⟨hyb, hyT⟩ => ?_⟩
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hyT
  refine ⟨s, hs, by_contra fun hxs => hεN hyb (mem_iUnion₂.2 ⟨s, ⟨hs, hxs⟩, hys⟩), hys⟩

/-- An affine function nonnegative on the vertices is nonnegative on the hull. -/
theorem nonneg_of_mem_convexHull {S : Finset E} (f : E →ᴬ[ℝ] ℝ) (hf : ∀ y ∈ S, 0 ≤ f y) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) : 0 ≤ f x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have := affine_sum f.toAffineMap S w hw1
  simp only [ContinuousAffineMap.coe_toAffineMap] at this
  rw [this]
  exact Finset.sum_nonneg fun y hy => smul_nonneg (hw0 y hy) (hf y hy)

/-- An affine function nonnegative on `B` and vanishing at its centroid vanishes on `B`. -/
theorem zero_of_centroid {B : Finset E} (hne : B.Nonempty) (g : E →ᴬ[ℝ] ℝ)
    (hg : ∀ w ∈ B, 0 ≤ g w) (h0 : g (finsetCentroid B) = 0) : ∀ w ∈ B, g w = 0 := by
  have hsum := affine_sum g.toAffineMap B (fun _ => (B.card : ℝ)⁻¹) (sum_inv_card hne)
  simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hsum
  rw [← finsetCentroid_eq_sum, h0] at hsum
  have hc : (0 : ℝ) < (B.card : ℝ)⁻¹ := by
    have := hne.card_pos
    positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => mul_nonneg hc.le (hg w hw))).1 hsum.symm
  intro w hw
  exact (mul_eq_zero.1 (this w hw)).resolve_left hc.ne'

/-! ### The data of one blister -/

variable [DecidableEq E]

/-- The data of the blister of `B`: the top simplex `Σ = v * D`, the vertex `d ∈ D` opposite the
cone facet `vE ⊇ B`, the apex `a ∈ relint s` of the bottom, the point `b` below the midpoint of `a`
and `B̂`, and the `c`-simplex `s ⊇ B` of `T`. -/
structure Data (C T : SimplicialComplex ℝ E) (v : E) (c : ℕ) (δ : ℝ) (B D : Finset E) (d a b : E)
    (s : Finset E) (θ : ℝ) : Prop where
  vD : v ∉ D
  cardD : D.card = c + 1
  faceS : insert v D ∈ C.faces
  dmem : d ∈ D
  Bsub : ∀ x ∈ B, x ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)
  amem : a ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)
  θnn : 0 ≤ θ
  θlt : θ < 1
  bdef : ∃ σ > (0 : ℝ),
    b = finsetCentroid B + θ • (a - finsetCentroid B) + σ • (finsetCentroid D - v)
  bmem : b ∈ convexHull ℝ ((insert v D : Finset E) : Set E)
  bpos : ∀ x (hx : x ∈ D), 0 < simplexCoord (C.indep faceS) ⟨x, Finset.mem_insert_of_mem hx⟩ b
  sface : s ∈ T.faces
  Bs : B ⊆ s
  cards : s.card = c + 1
  amem_s : a ∈ convexHull ℝ (s : Set E)
  apos : ∀ k : s, 0 < simplexCoord (T.indep sface) k a
  astar_out : ∀ k : s, (k : E) ∉ B → simplexCoord (T.indep sface) k a < 1 / (2 * c)
  astar_in : ∀ k : s, (k : E) ∈ B → 1 / (2 * c) < simplexCoord (T.indep sface) k a
  aclose : ‖a - finsetCentroid B‖ < δ
  bclose : ‖b - finsetCentroid B‖ < δ
  Bne : B.Nonempty
  cardB : B.card = c

/-- The coordinates of the centroid of `B` in a simplex `s ⊇ B`. -/
theorem simplexCoord_centroid_of_subset {s B : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hBs : B ⊆ s) (hne : B.Nonempty) (k : s) :
    simplexCoord hs k (finsetCentroid B) = if (k : E) ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  have hsum : ∑ y ∈ s, (if y ∈ B then (B.card : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hBs]
    exact sum_inv_card hne
  have h := simplexCoord_sum hs (fun y => if y ∈ B then (B.card : ℝ)⁻¹ else 0) hsum k
  have heq : ∑ y ∈ s, (if y ∈ B then (B.card : ℝ)⁻¹ else 0) • y = finsetCentroid B := by
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hBs]
    rfl
  rwa [heq] at h

/-- The coordinates of `v` and of the centroid of `D` in `Σ = insert v D`. -/
theorem simplexCoord_cone {D : Finset E} {v : E} (hv : v ∉ D) (hne : D.Nonempty)
    (hs : AffineIndependent ℝ ((↑) : ↥(insert v D) → E))
    (k : ↥(insert v D)) :
    simplexCoord hs k (finsetCentroid D) = (if (k : E) = v then 0 else (D.card : ℝ)⁻¹) := by
  have hsum : ∑ y ∈ insert v D, (if y ∈ D then (D.card : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert v D)]
    exact sum_inv_card hne
  have h := simplexCoord_sum hs (fun y => if y ∈ D then (D.card : ℝ)⁻¹ else 0) hsum k
  have heq : ∑ y ∈ insert v D, (if y ∈ D then (D.card : ℝ)⁻¹ else 0) • y = finsetCentroid D := by
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert v D)]
    rfl
  rw [heq] at h
  rw [h]
  obtain ⟨k, hk⟩ := k
  by_cases hkv : k = v
  · subst hkv
    simp [hv]
  · have hkD : k ∈ D := (Finset.mem_insert.1 hk).resolve_left hkv
    simp [hkD, hkv]

theorem simplexCoord_vertex {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (k : s)
    {x : E} (hx : x ∈ s) : simplexCoord hs k x = if (k : E) = x then 1 else 0 := by
  by_cases h : (k : E) = x
  · subst h
    simpa using simplexCoord_self hs k
  · simp only [h, ite_false]
    exact simplexCoord_ne hs (i := k) (j := ⟨x, hx⟩) fun h' => h (congrArg Subtype.val h')

/-- The hypotheses of `BlisterStmt`. -/
structure Setting (C T TL : SimplicialComplex ℝ E) (v : E) (c : ℕ) : Prop where
  cone : IsConeComplex C v (c + 1)
  Tfin : T.faces.Finite
  TLT : TL ≤ T
  Tsp : T.space = coneSkelSpace C v c
  TC : ∀ s ∈ T.faces, ∃ f ∈ C.faces, (f.erase v).card ≤ c ∧
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (f : Set E)
  TLc : ∀ s ∈ TL.faces, s.card ≤ c
  vL : v ∉ TL.space
  fin : ∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem card_le_succ_of_erase {f : Finset E} {v : E} {c : ℕ} (h : (f.erase v).card ≤ c) :
    f.card ≤ c + 1 := by
  by_cases hv : v ∈ f
  · rw [Finset.card_erase_of_mem hv] at h
    omega
  · rw [Finset.erase_eq_of_notMem hv] at h
    omega

/-- The cone facet `vE ⊇ B` of a top simplex `Σ = v * D` of `C`. -/
theorem exists_face {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {B : Finset E} (hB : B ∈ TL.faces) :
    ∃ D d, v ∉ D ∧ D.card = c + 1 ∧ insert v D ∈ C.faces ∧ d ∈ D ∧
      ∀ x ∈ B, x ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
  obtain ⟨f, hfC, hfcard, hBf⟩ := hS.TC B (hS.TLT hB)
  obtain ⟨D, hvD, hDc, hDC₀, hfD₀⟩ := hS.cone.pure f hfC
  have hDC : insert v D ∈ C.faces := by convert hDC₀
  have hfD : f ⊆ insert v D := by convert hfD₀
  obtain ⟨d, hdD, hdf⟩ : ∃ d ∈ D, d ∉ f := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have hsub : D ⊆ f.erase v := fun x hx =>
      Finset.mem_erase.2 ⟨fun hxv => hvD (hxv ▸ hx), h x hx⟩
    have := Finset.card_le_card hsub
    omega
  have hfVE : f ⊆ insert v (D.erase d) := by
    intro x hx
    rcases Finset.mem_insert.1 (hfD hx) with rfl | hxD
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hdf (h ▸ hx), hxD⟩)
  exact ⟨D, d, hvD, hDc, hDC, hdD, fun x hx =>
    (hBf.trans (convexHull_mono (by exact_mod_cast hfVE))) (subset_convexHull ℝ _ hx)⟩

/-- **The apex of a bottom.** For a point `q` of the cone facet `vE` off `aff B`, and all small
`ε`, the point `a = B̂ + ε (q − B̂)` lies in the relative interior of a `c`-simplex `s ⊇ B` of `T`,
with coordinate bounds. -/
theorem exists_apex [FiniteDimensional ℝ E] {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (hB : B ∈ TL.faces)
    (hBc : B.card = c) {VE : Finset E} (hVEC : VE ∈ C.faces) (hVEcard : (VE.erase v).card = c)
    (hBVE : ∀ x ∈ B, x ∈ convexHull ℝ (VE : Set E)) {q : E}
    (hqVE : q ∈ convexHull ℝ (VE : Set E)) (hqB : q ∉ affineSpan ℝ (B : Set E)) :
    ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ s : Finset E, ∃ hs : s ∈ T.faces,
      B ⊆ s ∧ s.card = c + 1 ∧
      finsetCentroid B + ε • (q - finsetCentroid B) ∈ convexHull ℝ (VE : Set E) ∧
      finsetCentroid B + ε • (q - finsetCentroid B) ∈ convexHull ℝ (s : Set E) ∧
      (∀ k : s, 0 < simplexCoord (T.indep hs) k
        (finsetCentroid B + ε • (q - finsetCentroid B))) ∧
      (∀ k : s, (k : E) ∉ B → simplexCoord (T.indep hs) k
        (finsetCentroid B + ε • (q - finsetCentroid B)) < 1 / (2 * c)) ∧
      (∀ k : s, (k : E) ∈ B → 1 / (2 * c) < simplexCoord (T.indep hs) k
        (finsetCentroid B + ε • (q - finsetCentroid B))) ∧
      ‖finsetCentroid B + ε • (q - finsetCentroid B) - finsetCentroid B‖ < δ := by
  have hBT : B ∈ T.faces := hS.TLT hB
  have hne := TL.nonempty_of_mem_faces hB
  have hc : 0 < c := hBc ▸ hne.card_pos
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  set Bc := finsetCentroid B with hBcdef
  have hBVE' : convexHull ℝ (B : Set E) ⊆ convexHull ℝ (VE : Set E) :=
    convexHull_min (fun x hx => hBVE x hx) (convex_convexHull ℝ _)
  have hVEsk : convexHull ℝ (VE : Set E) ⊆ T.space := by
    rw [hS.Tsp]
    intro x hx
    exact ⟨VE, hVEC, hVEcard.le, hx⟩
  have hBcVE : Bc ∈ convexHull ℝ (VE : Set E) := hBVE' (finsetCentroid_mem_convexHull hne)
  -- a simplex `s ⊇ B` of `T` containing a short segment from `B̂` towards `q`
  set N : Set E := ⋃ s' ∈ {s' ∈ T.faces | Bc ∉ convexHull ℝ (s' : Set E)},
    convexHull ℝ (s' : Set E) with hN
  have hNc : IsClosed N := (hS.Tfin.subset fun s' (hs' : s' ∈ {s' ∈ T.faces |
      Bc ∉ convexHull ℝ (s' : Set E)}) => hs'.1).isClosed_biUnion fun s' _ =>
    (s'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hBcN : Bc ∉ N := by
    intro h
    obtain ⟨s', hs', hBs'⟩ := mem_iUnion₂.1 h
    exact hs'.2 hBs'
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hNc.isOpen_compl Bc hBcN
  set ε₀ := min (1 / 2 : ℝ) (r / (2 * (‖q - Bc‖ + 1))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  set a₀ := Bc + ε₀ • (q - Bc) with ha₀def
  have ha₀VE : a₀ ∈ convexHull ℝ (VE : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hBcVE hqVE
      ⟨hε₀.le, (min_le_left _ _).trans (by norm_num)⟩
  obtain ⟨s, hs, ha₀s⟩ := SimplicialComplex.mem_space_iff.1 (hVEsk ha₀VE)
  have hBcs : Bc ∈ convexHull ℝ (s : Set E) := by
    by_contra h
    have hmem : a₀ ∈ N := mem_iUnion₂.2 ⟨s, ⟨hs, h⟩, ha₀s⟩
    refine hrN ?_ hmem
    rw [Metric.mem_ball, dist_eq_norm, ha₀def, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε₀.le]
    calc ε₀ * ‖q - Bc‖ ≤ r / (2 * (‖q - Bc‖ + 1)) * ‖q - Bc‖ := by
          gcongr
          exact min_le_right _ _
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (q - Bc)]
  have hsind := T.indep hs
  have hBind := TL.indep hB
  have hBs : B ⊆ s := by
    intro w hw
    by_contra hws
    have hmem := T.inter_subset_convexHull hBT hs ⟨finsetCentroid_mem_convexHull hne, hBcs⟩
    have h0 := simplexCoord_eq_zero_of_mem_affineSpan hBind (t := B ∩ s) Finset.inter_subset_left
      (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hmem) (i := ⟨w, hw⟩)
      (fun h => hws (Finset.mem_inter.1 h).2)
    rw [simplexCoord_centroid hBind hne] at h0
    exact (inv_pos.2 (by exact_mod_cast hne.card_pos)).ne' h0
  have hqs : q ∈ affineSpan ℝ (s : Set E) := by
    have h1 := convexHull_subset_affineSpan _ hBcs
    have h2 := convexHull_subset_affineSpan _ ha₀s
    have := AffineMap.lineMap_mem (k := ℝ) (1 / ε₀) h1 h2
    convert this using 1
    rw [AffineMap.lineMap_apply_module', ha₀def, add_sub_cancel_left, smul_smul,
      one_div, inv_mul_cancel₀ hε₀.ne', one_smul, sub_add_cancel]
  have hsB : s ≠ B := by
    intro h
    exact hqB (h ▸ hqs)
  have hcards : s.card = c + 1 := by
    have hlt : B.card < s.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBs, fun h => hsB h.symm⟩)
    obtain ⟨f', -, hf'card, hsf'⟩ := hS.TC s hs
    have hle : s.card ≤ f'.card := hsind.card_le_card_of_subset_affineSpan fun x hx =>
      convexHull_subset_affineSpan _ (hsf' (subset_convexHull ℝ _ hx))
    have := card_le_succ_of_erase hf'card
    omega
  obtain ⟨p, hp⟩ : ∃ p, s \ B = {p} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hBs, hcards, hBc]
    omega)
  have hpsB : p ∈ s \ B := hp ▸ Finset.mem_singleton_self p
  have hps : p ∈ s := (Finset.mem_sdiff.1 hpsB).1
  have hpB : p ∉ B := (Finset.mem_sdiff.1 hpsB).2
  have hout : ∀ k : s, (k : E) ∉ B → (k : E) = p := fun k hk => by
    have : (k : E) ∈ s \ B := Finset.mem_sdiff.2 ⟨k.2, hk⟩
    rw [hp] at this
    exact Finset.mem_singleton.1 this
  have hBcoord := simplexCoord_centroid_of_subset hsind hBs hne
  set P : s := ⟨p, hps⟩ with hPdef
  have hla0 : simplexCoord hsind P a₀ = ε₀ * simplexCoord hsind P q := by
    rw [ha₀def, cAff_add_smul_sub, hBcoord]
    simp [P, hpB]
  have hqp : 0 < simplexCoord hsind P q := by
    have h0 : 0 ≤ simplexCoord hsind P a₀ := simplexCoord_nonneg hsind ha₀s P
    rw [hla0] at h0
    have h0' : 0 ≤ simplexCoord hsind P q := (mul_nonneg_iff_of_pos_left hε₀).1 h0
    refine lt_of_le_of_ne h0' fun h => hqB ?_
    obtain ⟨h1, heq⟩ := eq_affineCombination_simplexCoord hsind hqs
    rw [heq]
    have hmem := affineCombination_mem_affineSpan_image (s := Finset.univ) h1
      (s' := {k : s | (k : E) ∈ B}) (fun k _ hk => ?_) ((↑) : s → E)
    · convert hmem using 2
      ext x
      simp only [Finset.mem_coe, mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right]
      exact ⟨fun hx => ⟨hx, hBs hx⟩, fun hx => hx.1⟩
    · have hkP : k = P := Subtype.ext (hout k hk)
      rw [hkP]
      exact h.symm
  -- the choice of `ε`
  set M := ∑ k : s, |simplexCoord hsind k q - simplexCoord hsind k Bc| with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε₁ := min ε₀ (min (1 / (4 * c * (M + 1))) (δ / (2 * (‖q - Bc‖ + 1)))) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hε₁1 : ε₁ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  refine ⟨ε₁, hε₁, hε₁1, fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans hε₁1
  set a := Bc + ε • (q - Bc) with hadef
  have hacoord : ∀ k : s, simplexCoord hsind k a =
      simplexCoord hsind k Bc + ε * (simplexCoord hsind k q - simplexCoord hsind k Bc) :=
    fun k => cAff_add_smul_sub _ _ _ _ _
  have hpert : ∀ k : s, |ε * (simplexCoord hsind k q - simplexCoord hsind k Bc)| ≤ 1 / (4 * c) := by
    intro k
    rw [abs_mul, abs_of_pos hε]
    have hk := Finset.single_le_sum (f := fun k : s => |simplexCoord hsind k q -
      simplexCoord hsind k Bc|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have hε' : ε ≤ 1 / (4 * c * (M + 1)) := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε * |simplexCoord hsind k q - simplexCoord hsind k Bc|
        ≤ 1 / (4 * c * (M + 1)) * M := mul_le_mul hε' hk (abs_nonneg _) (by positivity)
      _ ≤ 1 / (4 * c) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hcinv : (B.card : ℝ)⁻¹ = 1 / c := by rw [hBc, one_div]
  have hin : ∀ k : s, (k : E) ∈ B → 1 / (2 * c) < simplexCoord hsind k a := by
    intro k hk
    have h5 : simplexCoord hsind k Bc = 1 / c := by
      rw [hBcoord]
      simp only [hk, ↓reduceIte]
      exact hcinv
    have h4 := hpert k
    rw [h5] at h4
    rw [hacoord, h5]
    have := neg_abs_le (ε * (simplexCoord hsind k q - 1 / c))
    have h6 : (1 : ℝ) / c - 1 / (4 * c) = 3 / (4 * c) := by field_simp; ring
    have : (1 : ℝ) / (2 * c) < 1 / c - 1 / (4 * c) := by
      rw [h6, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hout' : ∀ k : s, (k : E) ∉ B →
      simplexCoord hsind k a = ε * simplexCoord hsind P q := by
    intro k hk
    have hkP : k = P := Subtype.ext (hout k hk)
    rw [hacoord, hBcoord]
    simp only [hk, ↓reduceIte]
    rw [hkP]
    ring
  have hstar_out : ∀ k : s, (k : E) ∉ B → simplexCoord hsind k a < 1 / (2 * c) := by
    intro k hk
    have h1 := hout' k hk
    have h2 := hpert k
    rw [hBcoord] at h2
    simp only [hk, ↓reduceIte, sub_zero] at h2
    have hkP : k = P := Subtype.ext (hout k hk)
    rw [hkP] at h2 h1 ⊢
    rw [h1]
    have : ε * simplexCoord hsind P q ≤ 1 / (4 * c) := (le_abs_self _).trans h2
    have h3 : (1 : ℝ) / (4 * c) < 1 / (2 * c) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hapos : ∀ k : s, 0 < simplexCoord hsind k a := by
    intro k
    by_cases hk : (k : E) ∈ B
    · exact lt_trans (by positivity) (hin k hk)
    · rw [hout' k hk]
      exact mul_pos hε hqp
  have has : a ∈ convexHull ℝ (s : Set E) := by
    refine (mem_convexHull_iff_simplexCoord hsind).2 ⟨?_, fun k => (hapos k).le⟩
    have := AffineMap.lineMap_mem (k := ℝ) ε (convexHull_subset_affineSpan _ hBcs) hqs
    rwa [AffineMap.lineMap_apply_module', add_comm] at this
  have haVE : a ∈ convexHull ℝ (VE : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hBcVE hqVE ⟨hε.le, hε1⟩
  have haclose : ‖a - Bc‖ < δ := by
    rw [hadef, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have hε' : ε ≤ δ / (2 * (‖q - Bc‖ + 1)) :=
      hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε * ‖q - Bc‖ ≤ δ / (2 * (‖q - Bc‖ + 1)) * ‖q - Bc‖ := by gcongr
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (q - Bc)]
  exact ⟨s, hs, hBs, hcards, haVE, has, hapos, hstar_out, hin, haclose⟩

/-- **The point `b`** below a point `y` of `Σ` with positive `v`-coordinate. -/
theorem exists_b {C : SimplicialComplex ℝ E} {v : E} {D : Finset E} (hvD : v ∉ D)
    (hDne : D.Nonempty) (hDC : insert v D ∈ C.faces) {y : E}
    (hy : y ∈ convexHull ℝ ((insert v D : Finset E) : Set E))
    (hyv : 0 < simplexCoord (C.indep hDC) ⟨v, Finset.mem_insert_self v D⟩ y) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ σ > (0 : ℝ), y + σ • (finsetCentroid D - v) ∈
        convexHull ℝ ((insert v D : Finset E) : Set E) ∧
      (∀ x (hx : x ∈ D), 0 < simplexCoord (C.indep hDC) ⟨x, Finset.mem_insert_of_mem hx⟩
        (y + σ • (finsetCentroid D - v))) ∧
      ‖σ • (finsetCentroid D - v)‖ < δ := by
  have hSind := C.indep hDC
  set V : ↥(insert v D) := ⟨v, Finset.mem_insert_self v D⟩ with hVdef
  set m := finsetCentroid D with hmdef
  have hcoordv : ∀ k : ↥(insert v D), simplexCoord hSind k v = if (k : E) = v then 1 else 0 :=
    fun k => simplexCoord_vertex hSind k (Finset.mem_insert_self v D)
  have hcoordm := simplexCoord_cone hvD hDne hSind
  set σ := min (simplexCoord hSind V y / 2) (δ / (2 * (‖m - v‖ + 1))) with hσdef
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  set b := y + σ • (m - v) with hbdef
  have hbcoord : ∀ k : ↥(insert v D), simplexCoord hSind k b =
      simplexCoord hSind k y + σ * (simplexCoord hSind k m - simplexCoord hSind k v) :=
    fun k => cAff_add_smul_sub _ _ _ _ _
  have hbpos : ∀ x (hx : x ∈ D), 0 < simplexCoord hSind ⟨x, Finset.mem_insert_of_mem hx⟩ b := by
    intro x hx
    have hxv : x ≠ v := fun h => hvD (h ▸ hx)
    rw [hbcoord, hcoordm, hcoordv]
    simp only [hxv, ite_false, sub_zero]
    have h0 := simplexCoord_nonneg hSind hy ⟨x, Finset.mem_insert_of_mem hx⟩
    have : (0 : ℝ) < (D.card : ℝ)⁻¹ := by
      have := hDne.card_pos
      positivity
    nlinarith
  have hbsig : b ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := by
    refine (mem_convexHull_iff_simplexCoord hSind).2 ⟨?_, fun k => ?_⟩
    · have hm : m ∈ affineSpan ℝ ((insert v D : Finset E) : Set E) :=
        convexHull_subset_affineSpan _ ((convexHull_mono (by
          exact_mod_cast Finset.subset_insert v D)) (finsetCentroid_mem_convexHull hDne))
      have hv' : v ∈ affineSpan ℝ ((insert v D : Finset E) : Set E) :=
        subset_affineSpan ℝ _ (Finset.mem_insert_self v D)
      have := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ σ (AffineSubspace.vsub_mem_direction hm hv'))
        (convexHull_subset_affineSpan _ hy)
      rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this
    · obtain ⟨x, hx⟩ := k
      rcases Finset.mem_insert.1 hx with rfl | hxD
      · have : simplexCoord hSind ⟨x, hx⟩ b = simplexCoord hSind V b := rfl
        rw [this, hbcoord, hcoordm, hcoordv]
        simp only [V, ite_true]
        have : σ ≤ simplexCoord hSind V y / 2 := min_le_left _ _
        linarith
      · exact (hbpos x hxD).le
  have hbclose : ‖σ • (m - v)‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    have hσ' : σ ≤ δ / (2 * (‖m - v‖ + 1)) := min_le_right _ _
    calc σ * ‖m - v‖ ≤ δ / (2 * (‖m - v‖ + 1)) * ‖m - v‖ := by gcongr
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (m - v)]
  exact ⟨σ, hσ, hbsig, hbpos, hbclose⟩

theorem VEfacts {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {D : Finset E} {d : E}
    (hvD : v ∉ D) (hDc : D.card = c + 1) (hDC : insert v D ∈ C.faces) (hdD : d ∈ D) :
    insert v (D.erase d) ∈ C.faces ∧ ((insert v (D.erase d)).erase v).card = c := by
  refine ⟨C.down_closed hDC (Finset.insert_subset_insert v (Finset.erase_subset d D))
    (Finset.insert_nonempty _ _), ?_⟩
  rw [Finset.erase_insert (fun h => hvD (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hdD, hDc]
  rfl

/-- **Existence of the blister data** (one-sided, `b` below the midpoint of `a` and `B̂`). -/
theorem exists_data [FiniteDimensional ℝ E] {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (hB : B ∈ TL.faces)
    (hBc : B.card = c) {D : Finset E} {d : E} (hvD : v ∉ D) (hDc : D.card = c + 1)
    (hDC : insert v D ∈ C.faces) (hdD : d ∈ D)
    (hBVE : ∀ x ∈ B, x ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)) :
    ∃ a b s, Data C T v c δ B D d a b s (1 / 2) := by
  have hne := TL.nonempty_of_mem_faces hB
  obtain ⟨hVEC, hVEcard⟩ := VEfacts hvD hDc hDC hdD
  have hvVE : v ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  obtain ⟨ε, hε, hε1, hap⟩ := exists_apex hS hδ hB hBc hVEC hVEcard hBVE hvVE
    (not_mem_affineSpan hS.fin hS.vL hB)
  obtain ⟨s, hs, hBs, hcards, haVE, has, hapos, hout, hin, haclose⟩ := hap ε hε le_rfl
  set Bc := finsetCentroid B
  set a := Bc + ε • (v - Bc) with hadef
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos, hDc]
    omega
  have hSind := C.indep hDC
  set V : ↥(insert v D) := ⟨v, Finset.mem_insert_self v D⟩
  have hVEsig : convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) ⊆
      convexHull ℝ ((insert v D : Finset E) : Set E) :=
    convexHull_mono (by exact_mod_cast Finset.insert_subset_insert v (Finset.erase_subset d D))
  have hBcsig : Bc ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
    hVEsig ((convexHull_min (fun x hx => hBVE x hx) (convex_convexHull ℝ _))
      (finsetCentroid_mem_convexHull hne))
  have hasig := hVEsig haVE
  set y := Bc + (1 / 2 : ℝ) • (a - Bc) with hydef
  have hysig : y ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem hBcsig hasig ⟨by norm_num, by norm_num⟩
  have hlvy : 0 < simplexCoord hSind V y := by
    have h0 := simplexCoord_nonneg hSind hBcsig V
    have hv1 : simplexCoord hSind V v = 1 := by
      rw [simplexCoord_vertex _ _ (Finset.mem_insert_self v D)]
      simp [V]
    rw [hydef, cAff_add_smul_sub, hadef, cAff_add_smul_sub, hv1]
    nlinarith
  obtain ⟨σ, hσ, hbsig, hbpos, hbclose⟩ := exists_b hvD hDne hDC hysig hlvy (half_pos hδ)
  refine ⟨a, y + σ • (finsetCentroid D - v), s, hvD, hDc, hDC, hdD, hBVE, haVE,
    by norm_num, by norm_num, ⟨σ, hσ, rfl⟩, hbsig, hbpos, hs, hBs, hcards, has, hapos, hout,
    hin, haclose, ?_, hne, hBc⟩
  have heq : y + σ • (finsetCentroid D - v) - Bc =
      (1 / 2 : ℝ) • (a - Bc) + σ • (finsetCentroid D - v) := by
    rw [hydef]
    abel
  rw [heq]
  have h1 : ‖(1 / 2 : ℝ) • (a - Bc)‖ < δ / 2 := by
    rw [norm_smul]
    norm_num
    linarith
  calc ‖(1 / 2 : ℝ) • (a - Bc) + σ • (finsetCentroid D - v)‖
      ≤ ‖(1 / 2 : ℝ) • (a - Bc)‖ + ‖σ • (finsetCentroid D - v)‖ := norm_add_le _ _
    _ < δ := by linarith

/-! ### The blister and its properties -/

/-- The blister `Z = conv (B ∪ {a, b})`. -/
def Zs (a b : E) (B : Finset E) : Set E := convexHull ℝ ((insert a (insert b B) : Finset E) : Set E)

/-- The bottom `conv (a, B)`. -/
def bot (a : E) (B : Finset E) : Set E := convexHull ℝ ((insert a B : Finset E) : Set E)

/-- The top `a b Ḃ`. -/
def top (a b : E) (B : Finset E) : Set E :=
  ⋃ w ∈ B, convexHull ℝ ((insert a (insert b (B.erase w)) : Finset E) : Set E)

/-- The direction `u = v − centroid D`. -/
def udir (v : E) (D : Finset E) : E := v - finsetCentroid D

omit [DecidableEq E] in
theorem conv_filter_sub {S S' : Finset E} {f : E → ℝ} (h : ∀ y ∈ S, f y = 0 → y ∈ S') :
    convexHull ℝ ((S.filter fun y => f y = 0 : Finset E) : Set E) ⊆
      convexHull ℝ (S' : Set E) :=
  convexHull_mono fun y hy => by
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    exact Finset.mem_coe.2 (h y hy.1 hy.2)

/-- Near a point of `Σ = v * D` with positive coordinates on the base `D \ d`, the cone on the
skeleton lies in the cone facet `vE`. -/
theorem near_VE {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {D : Finset E} {d : E} (hvD : v ∉ D) (hDc : D.card = c + 1)
    (hDC : insert v D ∈ C.faces) (hdD : d ∈ D) {x : E}
    (hxS : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E))
    (hpos : ∀ e (he : e ∈ D.erase d), 0 < simplexCoord (C.indep hDC)
      ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩ x) :
    ∃ ε > (0 : ℝ), ∀ y ∈ ball x ε ∩ coneSkelSpace C v c,
      y ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
  obtain ⟨ε, hε, hstar⟩ := exists_ball_star hS.Tfin x
  refine ⟨ε, hε, fun y ⟨hyb, hyC⟩ => ?_⟩
  rw [← hS.Tsp] at hyC
  obtain ⟨s'', hs'', hxs, hys⟩ := hstar y ⟨hyb, hyC⟩
  obtain ⟨f', hf'C, hf'c, hsf'⟩ := hS.TC s'' hs''
  have hmem := C.inter_subset_convexHull hf'C hDC ⟨hsf' hxs, hxS⟩
  have hEf : ∀ e ∈ D.erase d, e ∈ f' := by
    intro e he
    by_contra hef
    have := simplexCoord_eq_zero_of_mem_affineSpan (C.indep hDC) (t := f' ∩ insert v D)
      Finset.inter_subset_right
      (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hmem)
      (i := ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩)
      (fun h => hef (Finset.mem_inter.1 h).1)
    exact (hpos e he).ne' this
  have hsub : D.erase d ⊆ f'.erase v := fun e he =>
    Finset.mem_erase.2 ⟨fun h => hvD (h ▸ Finset.mem_of_mem_erase he), hEf e he⟩
  have heq : D.erase d = f'.erase v := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_erase_of_mem hdD, hDc, Nat.add_sub_cancel]; exact hf'c)
  have hf'VE : f' ⊆ insert v (D.erase d) := by
    intro z hz
    by_cases hzv : z = v
    · rw [hzv]
      exact Finset.mem_insert_self _ _
    · have : z ∈ f'.erase v := Finset.mem_erase.2 ⟨hzv, hz⟩
      rw [← heq] at this
      exact Finset.mem_insert_of_mem this
  exact convexHull_mono (by exact_mod_cast hf'VE) (hsf' hys)

/-- **Existence of the two-sided blister data** (Zeeman's case 2: `B̂` has positive
`v`-coordinate in `Σ`): apexes `a = B̂ + ε (v − B̂)` and `a' = B̂ − ε (v − B̂)` on both sides of `B`
in `vE`, and `b` below `B̂`. -/
theorem exists_data2 [FiniteDimensional ℝ E] {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (hB : B ∈ TL.faces)
    (hBc : B.card = c) {D : Finset E} {d : E} (hvD : v ∉ D) (hDc : D.card = c + 1)
    (hDC : insert v D ∈ C.faces) (hdD : d ∈ D)
    (hBVE : ∀ x ∈ B, x ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E))
    (hκ : 0 < simplexCoord (C.indep hDC) ⟨v, Finset.mem_insert_self v D⟩ (finsetCentroid B)) :
    ∃ a a' b s s', Data C T v c δ B D d a b s 0 ∧ Data C T v c δ B D d a' b s' 0 ∧
      a' = finsetCentroid B - (a - finsetCentroid B) := by
  have hne := TL.nonempty_of_mem_faces hB
  obtain ⟨hVEC, hVEcard⟩ := VEfacts hvD hDc hDC hdD
  have hSind := C.indep hDC
  set V : ↥(insert v D) := ⟨v, Finset.mem_insert_self v D⟩
  set Bc := finsetCentroid B with hBcdef
  set κ := simplexCoord hSind V Bc with hκdef
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos, hDc]
    omega
  have hvB := not_mem_affineSpan hS.fin hS.vL hB
  have hVEsub : insert v (D.erase d) ⊆ insert v D :=
    Finset.insert_subset_insert v (Finset.erase_subset d D)
  have hBcVE : Bc ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) :=
    (convexHull_min (fun x hx => hBVE x hx) (convex_convexHull ℝ _))
      (finsetCentroid_mem_convexHull hne)
  have hBcsig : Bc ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
    (convexHull_mono (by exact_mod_cast hVEsub)) hBcVE
  have hvVE : v ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  -- the reflected direction point `q = B̂ − κ (v − B̂)`
  set q := Bc + (-κ) • (v - Bc) with hqdef
  have hqVE : q ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
    have hqsig : q ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := by
      refine (mem_convexHull_iff_simplexCoord hSind).2 ⟨?_, fun k => ?_⟩
      · have := AffineMap.lineMap_mem (k := ℝ) (-κ) (convexHull_subset_affineSpan _ hBcsig)
          (subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self v D)))
        rwa [AffineMap.lineMap_apply_module', add_comm] at this
      · rw [hqdef, cAff_add_smul_sub, simplexCoord_vertex _ _ (Finset.mem_insert_self v D)]
        have h0 := simplexCoord_nonneg hSind hBcsig k
        by_cases hk : (k : E) = v
        · have hkV : k = V := Subtype.ext hk
          simp only [hk, ↓reduceIte]
          rw [hkV]
          nlinarith
        · simp only [hk, ↓reduceIte, zero_sub]
          nlinarith
    have hd0 : simplexCoord hSind ⟨d, Finset.mem_insert_of_mem hdD⟩ q = 0 := by
      have hdv : d ≠ v := fun h => hvD (h ▸ hdD)
      have hBc0 : simplexCoord hSind ⟨d, Finset.mem_insert_of_mem hdD⟩ Bc = 0 :=
        simplexCoord_eq_zero_of_mem_affineSpan hSind hVEsub (convexHull_subset_affineSpan _ hBcVE)
          (by
            intro h
            rcases Finset.mem_insert.1 h with h | h
            · exact hdv h
            · exact (Finset.notMem_erase d D) h)
      rw [hqdef, cAff_add_smul_sub, hBc0, simplexCoord_vertex _ _ (Finset.mem_insert_self v D)]
      simp [hdv]
    have hface := mem_convexHull_filter_of_eq_zero
      (simplexCoord hSind ⟨d, Finset.mem_insert_of_mem hdD⟩).toAffineMap (S := insert v D)
      (fun y hy => simplexCoord_nonneg _ (subset_convexHull ℝ _ hy) _) hqsig hd0
    refine conv_filter_sub (fun y hy hy0 => ?_) hface
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun hyd => ?_, hy⟩)
      subst hyd
      simp only [ContinuousAffineMap.coe_toAffineMap,
        simplexCoord_vertex _ _ (Finset.mem_insert_of_mem hy), ↓reduceIte] at hy0
      exact one_ne_zero hy0
  have hqB : q ∉ affineSpan ℝ (B : Set E) := by
    intro hq
    apply hvB
    have := AffineMap.lineMap_mem (k := ℝ) (-κ⁻¹) (finsetCentroid_mem_affineSpan hne) hq
    convert this using 1
    rw [AffineMap.lineMap_apply_module', hqdef, add_sub_cancel_left, smul_smul,
      neg_mul_neg, inv_mul_cancel₀ hκ.ne', one_smul]
    abel
  obtain ⟨ε₁, hε₁, -, hap⟩ := exists_apex hS hδ hB hBc hVEC hVEcard hBVE hvVE hvB
  obtain ⟨ε₂, hε₂, -, ham⟩ := exists_apex hS hδ hB hBc hVEC hVEcard hBVE hqVE hqB
  set ε := min ε₁ (κ * ε₂) with hεdef
  have hε : 0 < ε := lt_min hε₁ (mul_pos hκ hε₂)
  obtain ⟨s, hs, hBs, hcards, haVE, has, hapos, hout, hin, haclose⟩ := hap ε hε (min_le_left _ _)
  have hε₂' : ε / κ ≤ ε₂ := by
    rw [div_le_iff₀ hκ, mul_comm]
    exact min_le_right _ _
  obtain ⟨s', hs', hBs', hcards', haVE', has', hapos', hout', hin', haclose'⟩ :=
    ham (ε / κ) (div_pos hε hκ) hε₂'
  have hrefl : Bc + (ε / κ) • (q - Bc) = Bc - (Bc + ε • (v - Bc) - Bc) := by
    rw [hqdef, add_sub_cancel_left, add_sub_cancel_left, smul_smul,
      div_mul_eq_mul_div, mul_neg, neg_div, mul_div_assoc, div_self hκ.ne', mul_one, neg_smul]
    abel
  obtain ⟨σ, hσ, hbsig, hbpos, hbclose⟩ := exists_b hvD hDne hDC hBcsig hκ hδ
  have hbdef : Bc + σ • (finsetCentroid D - v) =
      Bc + (0 : ℝ) • (Bc + ε • (v - Bc) - Bc) + σ • (finsetCentroid D - v) := by simp
  have hbcl : ‖Bc + σ • (finsetCentroid D - v) - Bc‖ < δ := by
    rwa [add_sub_cancel_left]
  refine ⟨Bc + ε • (v - Bc), Bc + (ε / κ) • (q - Bc), Bc + σ • (finsetCentroid D - v), s, s',
    ⟨hvD, hDc, hDC, hdD, hBVE, haVE, le_rfl, zero_lt_one, ⟨σ, hσ, hbdef⟩, hbsig, hbpos, hs,
      hBs, hcards, has, hapos, hout, hin, haclose, hbcl, hne, hBc⟩,
    ⟨hvD, hDc, hDC, hdD, hBVE, haVE', le_rfl, zero_lt_one, ⟨σ, hσ, ?_⟩, hbsig, hbpos, hs',
      hBs', hcards', has', hapos', hout', hin', haclose', hbcl, hne, hBc⟩, hrefl⟩
  simp [hBcdef]

namespace Data

variable {C T : SimplicialComplex ℝ E} {v : E} {c : ℕ} {δ : ℝ} {B D : Finset E} {d a b : E}
  {s : Finset E} {θ : ℝ}

/-- The coordinate of `Σ` at `d`: it vanishes on the cone facet `vE`. -/
def lam (hd : Data C T v c δ B D d a b s θ) : E →ᴬ[ℝ] ℝ :=
  simplexCoord (C.indep hd.faceS) ⟨d, Finset.mem_insert_of_mem hd.dmem⟩

variable (hd : Data C T v c δ B D d a b s θ)
include hd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hd in
theorem VE_subset : (insert v (D.erase d) : Finset E) ⊆ insert v D :=
  Finset.insert_subset_insert v (Finset.erase_subset d D)

theorem lam_VE {x : E} (hx : x ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)) :
    hd.lam x = 0 := by
  refine simplexCoord_eq_zero_of_mem_affineSpan (C.indep hd.faceS) VE_subset
    (convexHull_subset_affineSpan _ hx) ?_
  intro h
  rcases Finset.mem_insert.1 h with h | h
  · exact hd.vD (h ▸ hd.dmem)
  · exact (Finset.notMem_erase d D) h

theorem lam_nonneg {x : E} (hx : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E)) :
    0 ≤ hd.lam x :=
  simplexCoord_nonneg _ hx _

theorem centroid_mem :
    finsetCentroid B ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) :=
  (convexHull_min (fun x hx => hd.Bsub x hx) (convex_convexHull ℝ _))
    (finsetCentroid_mem_convexHull hd.Bne)


omit hd in
theorem VE_sub_sig : convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) ⊆
    convexHull ℝ ((insert v D : Finset E) : Set E) :=
  convexHull_mono (by exact_mod_cast VE_subset)

theorem a_sig : a ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := VE_sub_sig hd.amem

theorem B_sig {x : E} (hx : x ∈ B) : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
  VE_sub_sig (hd.Bsub x hx)

theorem Zs_sub_sig : Zs a b B ⊆ convexHull ℝ ((insert v D : Finset E) : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
  rcases hx with rfl | rfl | hx
  · exact hd.a_sig
  · exact hd.bmem
  · exact hd.B_sig hx

omit hd in
theorem bot_sub_Zs : bot a B ⊆ Zs a b B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

theorem bot_sub_VE : bot a B ⊆ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
  rcases hx with rfl | hx
  · exact hd.amem
  · exact hd.Bsub x hx

omit hd in
theorem conv_B_sub_bot : convexHull ℝ (B : Set E) ⊆ bot a B :=
  convexHull_mono (by simp)

theorem lam_v : hd.lam v = 0 := by
  rw [lam, simplexCoord_vertex _ _ (Finset.mem_insert_self v D)]
  have : d ≠ v := fun h => hd.vD (h ▸ hd.dmem)
  simp [this]

theorem lam_m : hd.lam (finsetCentroid D) = 1 / (c + 1) := by
  rw [lam, simplexCoord_cone hd.vD (by rw [← Finset.card_pos, hd.cardD]; omega)]
  have : d ≠ v := fun h => hd.vD (h ▸ hd.dmem)
  simp [this, hd.cardD]

theorem lam_shift (p : E) (t : ℝ) :
    hd.lam (p + t • udir v D) = hd.lam p - t / (c + 1) := by
  rw [udir, cAff_add_smul_sub, hd.lam_v, hd.lam_m]
  ring

theorem lam_b_pos : 0 < hd.lam b := hd.bpos d hd.dmem

/-- The projection along `u` onto the hyperplane of `vE`. -/
def piA : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E + (AffineMap.lineMap (0 : E) (((c : ℝ) + 1) • udir v D)).comp
    hd.lam.toAffineMap

theorem piA_apply (p : E) : hd.piA p = p + (((c : ℝ) + 1) * hd.lam p) • udir v D := by
  show p + AffineMap.lineMap (0 : E) (((c : ℝ) + 1) • udir v D) (hd.lam p) = _
  rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, smul_smul, mul_comm]

theorem piA_of_lam {p : E} (hp : hd.lam p = 0) : hd.piA p = p := by
  rw [piA_apply, hp, mul_zero, zero_smul, add_zero]

theorem piA_b : hd.piA b = finsetCentroid B + θ • (a - finsetCentroid B) := by
  obtain ⟨σ, -, hb⟩ := hd.bdef
  subst hb
  have hlb : hd.lam (finsetCentroid B + θ • (a - finsetCentroid B) +
      σ • (finsetCentroid D - v)) = σ / (c + 1) := by
    rw [cAff_add_smul_sub, hd.lam_m, hd.lam_v, cAff_add_smul_sub, hd.lam_VE hd.amem,
      hd.lam_VE hd.centroid_mem]
    ring
  rw [piA_apply, hlb, udir]
  have hc : ((c : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hc]
  module

theorem piA_mem_bot {p : E} (hp : p ∈ Zs a b B) : hd.piA p ∈ bot a B := by
  have h : hd.piA '' Zs a b B ⊆ bot a B := by
    rw [Zs, AffineMap.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | rfl | hx
    · rw [hd.piA_of_lam (hd.lam_VE hd.amem)]
      exact subset_convexHull ℝ _ (by simp)
    · rw [hd.piA_b]
      have ha : a ∈ bot a B := subset_convexHull ℝ _ (by simp)
      have hB : finsetCentroid B ∈ bot a B :=
        conv_B_sub_bot (finsetCentroid_mem_convexHull hd.Bne)
      exact (convex_convexHull ℝ ((insert a B : Finset E) : Set E)).add_smul_sub_mem hB ha
        ⟨hd.θnn, hd.θlt.le⟩
    · rw [hd.piA_of_lam (hd.lam_VE (hd.Bsub x hx))]
      exact subset_convexHull ℝ _ (by simp [hx])
  exact h ⟨p, hp, rfl⟩

/-- **(H)**: from every point of the blister, the segment in direction `u` stays in the blister
up to its exit point from `Σ`, which lies in the bottom. -/
theorem exit {p : E} (hp : p ∈ Zs a b B) :
    p + (((c : ℝ) + 1) * hd.lam p) • udir v D ∈ bot a B ∧
      segment ℝ p (p + (((c : ℝ) + 1) * hd.lam p) • udir v D) ⊆ Zs a b B ∧
      ∀ t > ((c : ℝ) + 1) * hd.lam p,
        p + t • udir v D ∉ convexHull ℝ ((insert v D : Finset E) : Set E) := by
  have h1 : p + (((c : ℝ) + 1) * hd.lam p) • udir v D ∈ bot a B := by
    rw [← piA_apply]
    exact hd.piA_mem_bot hp
  refine ⟨h1, (convex_convexHull ℝ ((insert a (insert b B) : Finset E) : Set E)).segment_subset
    hp (bot_sub_Zs h1), fun t ht hmem => ?_⟩
  have h0 := hd.lam_nonneg hmem
  rw [hd.lam_shift] at h0
  have hc : (0 : ℝ) < c + 1 := by positivity
  rw [sub_nonneg, div_le_iff₀ hc] at h0
  linarith


/-- **(B2)**: the blister meets `|C₀|` exactly in its bottom. -/
theorem inter_coneSkel : Zs a b B ∩ coneSkelSpace C v c = bot a B := by
  refine Subset.antisymm ?_ fun x hx => ⟨bot_sub_Zs hx, ?_⟩
  · rintro x ⟨hxZ, s', hs'C, hs'c, hxs'⟩
    have hxS := hd.Zs_sub_sig hxZ
    have hmem := C.inter_subset_convexHull hd.faceS hs'C ⟨hxS, hxs'⟩
    -- a vertex `d₀ ∈ D` outside `s'`
    obtain ⟨d₀, hd₀D, hd₀s'⟩ : ∃ d₀ ∈ D, d₀ ∉ s' := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      have hsub : D ⊆ s'.erase v := fun x hx =>
        Finset.mem_erase.2 ⟨fun hxv => hd.vD (hxv ▸ hx), h x hx⟩
      have := Finset.card_le_card hsub
      rw [hd.cardD] at this
      omega
    set g := simplexCoord (C.indep hd.faceS) ⟨d₀, Finset.mem_insert_of_mem hd₀D⟩
    have hg0 : g x = 0 := simplexCoord_eq_zero_of_mem_affineSpan _ (t := insert v D ∩ s')
      Finset.inter_subset_left (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hmem)
      (fun h => hd₀s' (Finset.mem_inter.1 h).2)
    have hface := mem_convexHull_filter_of_eq_zero g.toAffineMap
      (S := insert a (insert b B)) (fun y hy => simplexCoord_nonneg _ (hd.Zs_sub_sig
        (subset_convexHull ℝ _ hy)) _) hxZ hg0
    refine conv_filter_sub (fun y hy hy0 => ?_) hface
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd hy0 (hd.bpos d₀ hd₀D).ne'
    · exact Finset.mem_insert_of_mem hy
  · refine ⟨insert v (D.erase d), C.down_closed hd.faceS VE_subset (Finset.insert_nonempty _ _),
      ?_, hd.bot_sub_VE hx⟩
    rw [Finset.erase_insert (fun h => hd.vD (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hd.dmem, hd.cardD]
    rfl

/-- **(B3)**: the blister meets the double-point set exactly in `B`. -/
theorem inter_TL {TL : SimplicialComplex ℝ E} (hS : Setting C T TL v c) (hB : B ∈ TL.faces) :
    Zs a b B ∩ TL.space = convexHull ℝ (B : Set E) := by
  refine Subset.antisymm ?_ fun x hx =>
    ⟨bot_sub_Zs (conv_B_sub_bot hx), TL.convexHull_subset_space hB hx⟩
  rintro x ⟨hxZ, hxL⟩
  have hxT : x ∈ T.space := by
    obtain ⟨s'', hs'', hx''⟩ := SimplicialComplex.mem_space_iff.1 hxL
    exact SimplicialComplex.mem_space_iff.2 ⟨s'', hS.TLT hs'', hx''⟩
  rw [hS.Tsp] at hxT
  have hxbot : x ∈ bot a B := hd.inter_coneSkel ▸ ⟨hxZ, hxT⟩
  obtain ⟨s'', hs'', hx''⟩ := SimplicialComplex.mem_space_iff.1 hxL
  have hbots : bot a B ⊆ convexHull ℝ (s : Set E) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro y hy
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hy
    rcases hy with rfl | hy
    · exact hd.amem_s
    · exact subset_convexHull ℝ _ (hd.Bs hy)
  have hmem := T.inter_subset_convexHull hd.sface (hS.TLT hs'') ⟨hbots hxbot, hx''⟩
  obtain ⟨k, hks, hks''⟩ : ∃ k ∈ s, k ∉ s'' := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have := Finset.card_le_card (show s ⊆ s'' from h)
    have := hS.TLc s'' hs''
    rw [hd.cards] at *
    omega
  set g := simplexCoord (T.indep hd.sface) ⟨k, hks⟩
  have hg0 : g x = 0 := simplexCoord_eq_zero_of_mem_affineSpan _ (t := s ∩ s'')
    Finset.inter_subset_left (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hmem)
    (fun h => hks'' (Finset.mem_inter.1 h).2)
  have hface := mem_convexHull_filter_of_eq_zero g.toAffineMap (S := insert a B)
    (fun y hy => simplexCoord_nonneg _ (hbots (subset_convexHull ℝ _ hy)) _) hxbot hg0
  refine conv_filter_sub (fun y hy hy0 => ?_) hface
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact absurd hy0 (hd.apos _).ne'
  · exact hy

/-- The vertex of `s` outside `B`. -/
theorem exists_out : ∃ p ∈ s, p ∉ B :=
  Finset.exists_mem_notMem_of_card_lt_card (by rw [hd.cards, hd.cardB]; omega)

/-- The top meets `B` only in its boundary. -/
theorem top_inter_B : top a b B ∩ convexHull ℝ (B : Set E) ⊆
    ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) := by
  rintro x ⟨hxt, hxB⟩
  obtain ⟨w, hwB, hxw⟩ := mem_iUnion₂.1 hxt
  refine mem_iUnion₂.2 ⟨w, hwB, ?_⟩
  have hBsub : convexHull ℝ (B : Set E) ⊆
      convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) :=
    convexHull_min (fun y hy => hd.Bsub y hy) (convex_convexHull ℝ _)
  -- kill `b` with `λ_d`
  have h1 := mem_convexHull_filter_of_eq_zero hd.lam.toAffineMap
    (S := insert a (insert b (B.erase w))) (fun y hy => hd.lam_nonneg (by
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact hd.a_sig
      · exact hd.bmem
      · exact hd.B_sig (Finset.mem_of_mem_erase hy))) hxw (hd.lam_VE (hBsub hxB))
  have h2 : x ∈ convexHull ℝ ((insert a (B.erase w) : Finset E) : Set E) := by
    refine conv_filter_sub (fun y hy hy0 => ?_) h1
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd hy0 hd.lam_b_pos.ne'
    · exact Finset.mem_insert_of_mem hy
  -- kill `a` with the coordinate of `s` outside `B`
  obtain ⟨p, hps, hpB⟩ := hd.exists_out
  set g := simplexCoord (T.indep hd.sface) ⟨p, hps⟩
  have hg0 : g x = 0 := simplexCoord_eq_zero_of_mem_affineSpan _ hd.Bs
    (convexHull_subset_affineSpan _ hxB) hpB
  have h3 := mem_convexHull_filter_of_eq_zero g.toAffineMap (S := insert a (B.erase w))
    (fun y hy => simplexCoord_nonneg _ (by
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hd.amem_s
      · exact subset_convexHull ℝ _ (hd.Bs (Finset.mem_of_mem_erase hy))) _) h2 hg0
  refine conv_filter_sub (fun y hy hy0 => ?_) h3
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact absurd hy0 (hd.apos _).ne'
  · exact hy


theorem bot_sub_s : bot a B ⊆ convexHull ℝ (s : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro y hy
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hy
  rcases hy with rfl | hy
  · exact hd.amem_s
  · exact subset_convexHull ℝ _ (hd.Bs hy)

/-- A point of the bottom with a vanishing coordinate at a vertex `k` of `s` lies in `conv B`. -/
theorem mem_convB_of_coord {x : E} (hx : x ∈ bot a B) {k : E} (hk : k ∈ s)
    (h0 : simplexCoord (T.indep hd.sface) ⟨k, hk⟩ x = 0) : x ∈ convexHull ℝ (B : Set E) := by
  have hface := mem_convexHull_filter_of_eq_zero
    (simplexCoord (T.indep hd.sface) ⟨k, hk⟩).toAffineMap (S := insert a B)
    (fun y hy => simplexCoord_nonneg _ (hd.bot_sub_s (subset_convexHull ℝ _ hy)) _) hx h0
  refine conv_filter_sub (fun y hy hy0 => ?_) hface
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact absurd hy0 (hd.apos _).ne'
  · exact hy

/-- Coordinates of a point of the bottom: `x = (1 − σ) y + σ a` with `y ∈ conv B`. -/
theorem bot_coords {x : E} (hx : x ∈ bot a B) : ∃ σ : ℝ, 0 ≤ σ ∧
    (σ = 0 → x ∈ convexHull ℝ (B : Set E)) ∧
    ∀ k (hk : k ∈ s), σ * simplexCoord (T.indep hd.sface) ⟨k, hk⟩ a ≤
        simplexCoord (T.indep hd.sface) ⟨k, hk⟩ x ∧
      (k ∉ B → simplexCoord (T.indep hd.sface) ⟨k, hk⟩ x =
        σ * simplexCoord (T.indep hd.sface) ⟨k, hk⟩ a) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have haB : a ∉ B := by
    intro haB
    obtain ⟨p, hps, hpB⟩ := hd.exists_out
    have := simplexCoord_vertex (T.indep hd.sface) ⟨p, hps⟩ (hd.Bs haB)
    have hpa : p ≠ a := fun h => hpB (h ▸ haB)
    simp only [hpa, ↓reduceIte] at this
    exact (hd.apos ⟨p, hps⟩).ne' this
  refine ⟨w a, hw0 a (Finset.mem_insert_self _ _), fun h0 => ?_, fun k hk => ?_⟩
  · refine Finset.mem_convexHull'.2 ⟨w, fun y hy => hw0 y (Finset.mem_insert_of_mem hy), ?_, ?_⟩
    · rw [← hw1, Finset.sum_insert haB, h0, zero_add]
    · rw [Finset.sum_insert haB, h0, zero_smul, zero_add]
  · set g := simplexCoord (T.indep hd.sface) ⟨k, hk⟩
    have hsum := affine_sum g.toAffineMap (insert a B) w hw1
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hsum
    rw [hsum, Finset.sum_insert haB]
    have hBnn : ∀ y ∈ B, 0 ≤ w y * g y := fun y hy =>
      mul_nonneg (hw0 y (Finset.mem_insert_of_mem hy))
        (simplexCoord_nonneg _ (subset_convexHull ℝ _ (hd.Bs hy)) _)
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg hBnn), fun hkB => ?_⟩
    have : ∑ y ∈ B, w y * g y = 0 := Finset.sum_eq_zero fun y hy => by
      rw [simplexCoord_vertex _ _ (hd.Bs hy)]
      have : k ≠ y := fun h => hkB (h ▸ hy)
      simp [this]
    rw [this, add_zero]

/-- A point of the blister strictly below its exit point projects outside `conv B`. -/
theorem piA_not_mem {x : E} (hx : x ∈ Zs a b B) (hlam : 0 < hd.lam x) {B' : Finset E}
    (hB' : B' ∈ T.faces) (hB'c : B'.card = c) (hne : B ≠ B') :
    hd.piA x ∉ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E) := by
  obtain ⟨p, hpB, hpB'⟩ : ∃ p ∈ B, p ∉ B' := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne (Finset.eq_of_subset_of_card_le h (by rw [hB'c, hd.cardB]))
  have hps := hd.Bs hpB
  have hBT : B ∈ T.faces := T.down_closed hd.sface hd.Bs hd.Bne
  set g := simplexCoord (T.indep hd.sface) ⟨p, hps⟩
  have hg0 : ∀ y ∈ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E), g y = 0 := by
    intro y hy
    have hmem := T.inter_subset_convexHull hBT hB' hy
    exact simplexCoord_eq_zero_of_mem_affineSpan _ (t := B ∩ B')
      (Finset.inter_subset_left.trans hd.Bs)
      (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hmem)
      (fun h => hpB' (Finset.mem_inter.1 h).2)
  intro hmem
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hb : b ∈ insert a (insert b B) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- the weight of `b` is positive
  have hlamsum := affine_sum hd.lam.toAffineMap (insert a (insert b B)) w hw1
  simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hlamsum
  have hlam0 : ∀ y ∈ insert a (insert b B), y ≠ b → hd.lam y = 0 := by
    intro y hy hyb
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hd.lam_VE hd.amem
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hyb
    · exact hd.lam_VE (hd.Bsub y hy)
  rw [hlamsum, Finset.sum_eq_single b (fun y hy hyb => by rw [hlam0 y hy hyb, mul_zero])
    (fun h => absurd hb h)] at hlam
  have hwb : 0 < w b := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hd.lam_b_pos.le
    linarith
  -- the coordinate `g` of the projection is positive
  have hgsum := affine_sum (g.toAffineMap.comp hd.piA) (insert a (insert b B)) w hw1
  simp only [AffineMap.coe_comp, Function.comp_apply, ContinuousAffineMap.coe_toAffineMap,
    smul_eq_mul] at hgsum
  have hnn : ∀ y ∈ insert a (insert b B), 0 ≤ w y * g (hd.piA y) := by
    intro y hy
    refine mul_nonneg (hw0 y hy) (simplexCoord_nonneg _ (hd.bot_sub_s (hd.piA_mem_bot
      (subset_convexHull ℝ _ hy))) _)
  have hgb : 0 < g (hd.piA b) := by
    rw [hd.piA_b, cAff_add_smul_sub, simplexCoord_centroid_of_subset _ hd.Bs hd.Bne]
    simp only [hpB, ↓reduceIte]
    have h1 : (0 : ℝ) < (B.card : ℝ)⁻¹ := by
      have := hd.Bne.card_pos
      positivity
    have h2 := hd.apos ⟨p, hps⟩
    have h3 := hd.θnn
    have h4 := hd.θlt
    nlinarith
  have hpos : 0 < g (hd.piA (∑ y ∈ insert a (insert b B), w y • y)) := by
    rw [hgsum]
    calc 0 < w b * g (hd.piA b) := mul_pos hwb hgb
      _ ≤ _ := Finset.single_le_sum hnn hb
  exact hpos.ne' (hg0 _ hmem)

/-! #### (F): the blister as a `(c+1)`-simplex of `aff Σ` -/

theorem a_not_mem : a ∉ affineSpan ℝ (B : Set E) := by
  obtain ⟨p, hps, hpB⟩ := hd.exists_out
  intro h
  exact (hd.apos ⟨p, hps⟩).ne' (simplexCoord_eq_zero_of_mem_affineSpan (T.indep hd.sface) hd.Bs h hpB)

theorem lam_aff {x : E} (hx : x ∈ affineSpan ℝ ((insert a B : Finset E) : Set E)) :
    hd.lam x = 0 := by
  refine simplexCoord_eq_zero_of_mem_affineSpan (C.indep hd.faceS) (VE_subset (d := d)) ?_ ?_
  · refine (affineSpan_le.2 ?_) hx
    intro y hy
    rw [Finset.coe_insert] at hy
    rcases hy with rfl | hy
    · exact convexHull_subset_affineSpan _ hd.amem
    · exact convexHull_subset_affineSpan _ (hd.Bsub y hy)
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hd.vD (h ▸ hd.dmem)
    · exact (Finset.notMem_erase d D) h

theorem b_not_mem : b ∉ affineSpan ℝ ((insert a B : Finset E) : Set E) :=
  fun h => hd.lam_b_pos.ne' (hd.lam_aff h)

theorem b_notin : b ∉ insert a B := fun h =>
  hd.b_not_mem (subset_affineSpan ℝ _ (Finset.mem_coe.2 h))

theorem a_notin : a ∉ B := fun h => hd.a_not_mem (subset_affineSpan ℝ _ (Finset.mem_coe.2 h))

/-- The vertices `B ∪ {a, b}` of the blister are affinely independent. -/
theorem indepZ : AffineIndependent ℝ ((↑) : ↥(insert b (insert a B)) → E) := by
  have hs : AffineIndepOn ℝ id ((s : Finset E) : Set E) := T.indep hd.sface
  have hB : AffineIndepOn ℝ id (B : Set E) := hs.mono (by exact_mod_cast hd.Bs)
  have haB := hB.id_insert hd.a_not_mem
  have h := haB.id_insert (q := b) (by rw [← Finset.coe_insert]; exact hd.b_not_mem)
  rw [← Finset.coe_insert, ← Finset.coe_insert] at h
  exact h

theorem cardZ : (insert b (insert a B)).card = c + 2 := by
  rw [Finset.card_insert_of_notMem hd.b_notin, Finset.card_insert_of_notMem hd.a_notin, hd.cardB]

omit hd in
theorem Zs_eq : Zs a b B = convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  rw [Zs, Finset.insert_comm]

/-- The blister spans `aff Σ`. -/
theorem affZ [FiniteDimensional ℝ E] : affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) =
    affineSpan ℝ ((insert v D : Finset E) : Set E) := by
  have hle : affineSpan ℝ (Set.range ((↑) : ↥(insert b (insert a B)) → E)) ≤
      affineSpan ℝ ((insert v D : Finset E) : Set E) := by
    rw [TopComb.RegNbhd.range_coe_finset]
    refine affineSpan_le.2 fun y hy => convexHull_subset_affineSpan _ (hd.Zs_sub_sig ?_)
    rw [Data.Zs_eq]
    exact subset_convexHull ℝ _ hy
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : ↥(insert v D) → E))) = c + 1 :=
    (C.indep hd.faceS).finrank_vectorSpan (by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hd.vD, hd.cardD])
  rw [TopComb.RegNbhd.range_coe_finset] at hdim
  have h := hd.indepZ.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle (by
    rw [Fintype.card_coe, hd.cardZ, direction_affineSpan, hdim])
  rwa [TopComb.RegNbhd.range_coe_finset] at h

/-- No coordinate of the blister simplex is constant along `u`. -/
theorem coord_ne [FiniteDimensional ℝ E] (y : ↥(insert b (insert a B)))
    (hy : (y : E) ≠ a ∨ 0 < θ) :
    simplexCoord hd.indepZ y v ≠ simplexCoord hd.indepZ y (finsetCentroid D) := by
  set ζ := simplexCoord hd.indepZ
  have hbZ : b ∈ insert b (insert a B) := Finset.mem_insert_self _ _
  set Y : ↥(insert b (insert a B)) := ⟨b, hbZ⟩
  have hDne : D.Nonempty := by rw [← Finset.card_pos, hd.cardD]; omega
  have hvA : v ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self v D))
  have hmA : finsetCentroid D ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact (affineSpan_mono ℝ (by exact_mod_cast Finset.subset_insert v D))
      (finsetCentroid_mem_affineSpan hDne)
  have hrest : ∀ z ∈ insert b (insert a B), z ≠ b → z ∈ insert a B := fun z hz hzb =>
    (Finset.mem_insert.1 hz).resolve_left hzb
  have hζb : ∀ z ∈ insert a B, ζ Y z = 0 := fun z hz => by
    rw [simplexCoord_vertex _ _ (Finset.mem_insert_of_mem hz)]
    have : b ≠ z := fun h => hd.b_notin (h ▸ hz)
    simp [Y, this]
  have hYb : ζ Y b = 1 := by
    rw [simplexCoord_vertex _ Y hbZ]
    simp [Y]
  -- `λ = λ(b) ζ_b` on `aff Z`
  have hlamZ : ∀ x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E),
      hd.lam x = hd.lam b * ζ Y x := by
    intro x hx
    have := affine_eq_of_vertices hd.indepZ hd.lam.toAffineMap (hd.lam b • (ζ Y).toAffineMap)
      (fun z hz => by
        by_cases hzb : z = b
        · rw [hzb]
          simp [hYb]
        · simp [hζb z (hrest z hz hzb), hd.lam_aff (subset_affineSpan ℝ _
            (Finset.mem_coe.2 (hrest z hz hzb)))]) x hx
    simpa using this
  have hbne : ζ Y v ≠ ζ Y (finsetCentroid D) := by
    intro h
    have h1 := hlamZ v hvA
    have h2 := hlamZ _ hmA
    rw [hd.lam_v] at h1
    rw [hd.lam_m, ← h, ← h1] at h2
    have : (1 : ℝ) / (c + 1) ≠ 0 := by positivity
    exact this h2
  intro h
  by_cases hyb : (y : E) = b
  · have : y = Y := Subtype.ext hyb
    subst this
    exact hbne h
  · have hyAB : (y : E) ∈ insert a B := hrest y y.2 hyb
    set κ := ζ y (hd.piA b)
    have hκ : 0 < κ := by
      simp only [κ]
      rw [hd.piA_b, cAff_add_smul_sub, simplexCoord_vertex _ _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_self a B)), simplexCoord_centroid_of_subset _
        ((Finset.subset_insert a B).trans (Finset.subset_insert b _)) hd.Bne]
      have h4 := hd.θlt
      rcases Finset.mem_insert.1 hyAB with h' | h'
      · have hθ := hy.resolve_left (not_not.2 h')
        simp only [h', ↓reduceIte, hd.a_notin]
        linarith
      · have : (y : E) ≠ a := fun h'' => hd.a_notin (h'' ▸ h')
        simp only [this, h', ↓reduceIte]
        have : (0 : ℝ) < (B.card : ℝ)⁻¹ := by
          have := hd.Bne.card_pos
          positivity
        nlinarith
    have key := affine_eq_of_vertices hd.indepZ ((ζ y).toAffineMap.comp hd.piA)
      ((ζ y).toAffineMap + κ • (ζ Y).toAffineMap) (fun z hz => by
        by_cases hzb : z = b
        · rw [hzb]
          have hyb' : ζ y b = 0 := by
            rw [simplexCoord_vertex _ y hbZ]
            simp [hyb]
          simp [hYb, hyb', κ]
        · have hz' := hrest z hz hzb
          have hpz : hd.piA z = z := hd.piA_of_lam (hd.lam_aff (subset_affineSpan ℝ _
            (Finset.mem_coe.2 hz')))
          simp [hpz, hζb z hz'])
    have k1 := key v hvA
    have k2 := key _ hmA
    have hpv : hd.piA v = v := hd.piA_of_lam hd.lam_v
    have hpm : hd.piA (finsetCentroid D) = v := by
      rw [piA_apply, hd.lam_m, udir]
      have hc : ((c : ℝ) + 1) ≠ 0 := by positivity
      rw [mul_one_div_cancel hc, one_smul]
      abel
    simp only [AffineMap.coe_comp, Function.comp_apply, ContinuousAffineMap.coe_toAffineMap,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k1 k2
    rw [hpv] at k1
    rw [hpm] at k2
    apply hbne
    have : κ * (ζ Y v - ζ Y (finsetCentroid D)) = 0 := by
      have := k1.symm.trans k2
      rw [h] at this
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hκ.ne')

/-- Coordinates of the blister simplex strictly inside a `u`-segment of the blister are positive,
except possibly the `a`-coordinate when `θ = 0`. -/
theorem coord_pos_seg [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Zs a b B) {t : ℝ}
    (hpt : p + t • udir v D ∈ Zs a b B) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t)
    (y : ↥(insert b (insert a B))) (hy : (y : E) ≠ a ∨ 0 < θ) :
    0 < simplexCoord hd.indepZ y (p + r • udir v D) := by
  rw [Data.Zs_eq] at hp hpt
  have h1 := simplexCoord_nonneg hd.indepZ hp y
  have h2 := simplexCoord_nonneg hd.indepZ hpt y
  have hne := hd.coord_ne y hy
  rw [udir, cAff_add_smul_sub]
  rw [udir, cAff_add_smul_sub] at h2
  set L := simplexCoord hd.indepZ y v - simplexCoord hd.indepZ y (finsetCentroid D)
  rcases lt_trichotomy L 0 with hL | hL | hL
  · nlinarith [hr.2]
  · exact absurd (sub_eq_zero.1 hL) hne
  · nlinarith [hr.1, mul_pos hr.1 hL]

/-- Small moves inside `aff Σ` keep positive coordinates positive. -/
theorem nhd_coords [FiniteDimensional ℝ E] {m : E}
    (hm : m ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E)) :
    ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E), ‖w‖ < ε →
      m + w ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) ∧
      ∀ y, 0 < simplexCoord hd.indepZ y m → 0 < simplexCoord hd.indepZ y (m + w) := by
  set ζ := simplexCoord hd.indepZ
  set P := (Finset.univ : Finset ↥(insert b (insert a B))).filter fun y => 0 < ζ y m
  have hopen : IsOpen {z : E | ∀ y ∈ P, 0 < ζ y z} := by
    have : {z : E | ∀ y ∈ P, 0 < ζ y z} = ⋂ y ∈ P, {z : E | 0 < ζ y z} := by
      ext
      simp
    rw [this]
    exact isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (ζ y).continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen m (fun y hy => (Finset.mem_filter.1 hy).2)
  refine ⟨ε, hε, fun w hw hwε => ⟨?_, fun y hy => hball ?_ y (Finset.mem_filter.2
    ⟨Finset.mem_univ _, hy⟩)⟩⟩
  · have hw' : w ∈ (affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E)).direction := by
      rw [hd.affZ, direction_affineSpan]
      exact hw
    have := AffineSubspace.vadd_mem_of_mem_direction hw' hm
    rwa [vadd_eq_add, add_comm] at this
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hwε

/-- **(F)**, interior form, for `θ > 0`: a point strictly inside a `u`-segment of the blister is
interior to the blister relative to `aff Σ`. -/
theorem fibre [FiniteDimensional ℝ E] (hθ : 0 < θ) {p : E} (hp : p ∈ Zs a b B) {t : ℝ}
    (ht : 0 < t) (hpt : p + t • udir v D ∈ Zs a b B) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t) :
    ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E), ‖w‖ < ε →
      p + r • udir v D + w ∈ Zs a b B := by
  have hmZ : p + r • udir v D ∈ Zs a b B := by
    have e : p + r • udir v D = p + (r / t) • ((p + t • udir v D) - p) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
    rw [e]
    exact (convex_convexHull ℝ ((insert a (insert b B) : Finset E) : Set E)).add_smul_sub_mem
      hp hpt ⟨div_nonneg hr.1.le ht.le, (div_le_one ht).2 hr.2.le⟩
  rw [Data.Zs_eq] at hmZ
  obtain ⟨ε, hε, hnhd⟩ := hd.nhd_coords (convexHull_subset_affineSpan _ hmZ)
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨haff, hpos⟩ := hnhd w hw hwε
  rw [Data.Zs_eq]
  exact (mem_convexHull_iff_simplexCoord hd.indepZ).2 ⟨haff, fun y =>
    (hpos y (hd.coord_pos_seg hp hpt hr y (Or.inr hθ))).le⟩

/-! #### The raising map -/

/-- The barycentric coordinates of the blister simplex, extended by zero. -/
def zc (w : E) : E →ᴬ[ℝ] ℝ :=
  if h : w ∈ insert b (insert a B) then simplexCoord hd.indepZ ⟨w, h⟩ else 0

/-- The smallest `B`-coordinate. -/
def mu (x : E) : ℝ := B.inf' hd.Bne fun w => hd.zc w x

/-- **The raising map** `x ↦ x + c μ(x) (b − B̂)`: on the piece of the bottom where the `w`-coordinate
is the smallest, it is the affine map sending `conv (a, B̂, B \ w)` onto `conv (a, b, B \ w)`. -/
def raise (x : E) : E := x + ((c : ℝ) * hd.mu x) • (b - finsetCentroid B)

theorem zc_of_mem {w : E} (hw : w ∈ insert b (insert a B)) :
    hd.zc w = simplexCoord hd.indepZ ⟨w, hw⟩ := by
  simp only [zc, hw, ↓reduceDIte]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hd in
theorem mem_Z_of_B {w : E} (hw : w ∈ B) : w ∈ insert b (insert a B) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)

theorem zc_vertex {w y : E} (hw : w ∈ insert b (insert a B)) (hy : y ∈ insert b (insert a B)) :
    hd.zc w y = if w = y then 1 else 0 := by
  rw [hd.zc_of_mem hw, simplexCoord_vertex _ _ hy]

theorem zc_nonneg {w x : E} (hx : x ∈ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E)) :
    0 ≤ hd.zc w x := by
  by_cases hw : w ∈ insert b (insert a B)
  · rw [hd.zc_of_mem hw]
    exact simplexCoord_nonneg _ hx _
  · simp [zc, hw]

theorem zc_centroid {w : E} (hw : w ∈ insert b (insert a B)) :
    hd.zc w (finsetCentroid B) = if w ∈ B then (c : ℝ)⁻¹ else 0 := by
  rw [hd.zc_of_mem hw, simplexCoord_centroid_of_subset _
    ((Finset.subset_insert a B).trans (Finset.subset_insert b _)) hd.Bne, hd.cardB]

theorem zc_raise (w x : E) : hd.zc w (hd.raise x) =
    hd.zc w x + (c : ℝ) * hd.mu x * (hd.zc w b - hd.zc w (finsetCentroid B)) :=
  cAff_add_smul_sub _ _ _ _ _

omit hd in
theorem bot_sub_Z : bot a B ⊆ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) :=
  convexHull_mono (by exact_mod_cast Finset.subset_insert b _)

theorem zc_b_bot {x : E} (hx : x ∈ bot a B) : hd.zc b x = 0 := by
  rw [hd.zc_of_mem (Finset.mem_insert_self _ _)]
  exact simplexCoord_eq_zero_of_mem_affineSpan _ (Finset.subset_insert b _)
    (convexHull_subset_affineSpan _ hx) hd.b_notin

theorem mu_nonneg {x : E} (hx : x ∈ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E)) :
    0 ≤ hd.mu x :=
  Finset.le_inf' _ _ fun _ _ => hd.zc_nonneg hx

theorem mu_le {x w : E} (hw : w ∈ B) : hd.mu x ≤ hd.zc w x := Finset.inf'_le _ hw

theorem hcpos : (0 : ℝ) < c := by
  have := hd.Bne.card_pos
  rw [hd.cardB] at this
  exact_mod_cast this

theorem zc_raise_b {x : E} (hx : x ∈ bot a B) : hd.zc b (hd.raise x) = c * hd.mu x := by
  have hb := Finset.mem_insert_self b (insert a B)
  rw [zc_raise, hd.zc_b_bot hx, hd.zc_vertex hb hb, hd.zc_centroid hb]
  have : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  simp [this]

theorem raise_injOn : InjOn hd.raise (bot a B) := by
  intro x hx x' hx' h
  have h1 := hd.zc_raise_b hx
  have h2 := hd.zc_raise_b hx'
  rw [h] at h1
  have hmu : hd.mu x = hd.mu x' := by
    have := h1.symm.trans h2
    exact mul_left_cancel₀ hd.hcpos.ne' this
  have : hd.raise x - ((c : ℝ) * hd.mu x) • (b - finsetCentroid B) =
      hd.raise x' - ((c : ℝ) * hd.mu x') • (b - finsetCentroid B) := by rw [h, hmu]
  simpa [raise] using this

/-- Points of the affine span of the blister simplex, moved along `b − B̂`. -/
theorem add_mem_affZ {x : E} (hx : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E))
    (t : ℝ) : x + t • (b - finsetCentroid B) ∈
      affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  have hb : b ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) :=
    subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hB : finsetCentroid B ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) :=
    (affineSpan_mono ℝ (by exact_mod_cast
      (Finset.subset_insert a B).trans (Finset.subset_insert b _)))
      (finsetCentroid_mem_affineSpan hd.Bne)
  have := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hb hB)) hx
  rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this

/-- Membership in a facet of the blister simplex via its coordinates. -/
theorem mem_face {y : E} (hy : y ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E))
    (hnn : ∀ z ∈ insert b (insert a B), 0 ≤ hd.zc z y) {z₀ : E}
    (hz₀ : z₀ ∈ insert b (insert a B)) (h0 : hd.zc z₀ y = 0) {S' : Finset E}
    (hS' : ∀ z ∈ insert b (insert a B), z ≠ z₀ → z ∈ S') :
    y ∈ convexHull ℝ (S' : Set E) := by
  have hconv : y ∈ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    refine (mem_convexHull_iff_simplexCoord hd.indepZ).2 ⟨hy, fun k => ?_⟩
    rw [← hd.zc_of_mem k.2]
    exact hnn k k.2
  have hface := mem_convexHull_filter_of_eq_zero (hd.zc z₀).toAffineMap
    (S := insert b (insert a B)) (fun z hz => hd.zc_nonneg (subset_convexHull ℝ _ hz)) hconv h0
  refine conv_filter_sub (fun z hz hz0 => hS' z hz fun h => ?_) hface
  rw [h] at hz0
  simp only [ContinuousAffineMap.coe_toAffineMap, hd.zc_vertex hz₀ hz₀, ↓reduceIte] at hz0
  exact one_ne_zero hz0

theorem top_sub_Z : top a b B ⊆ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  refine iUnion₂_subset fun w _ => convexHull_mono ?_
  intro z hz
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz ⊢
  rcases hz with rfl | rfl | hz
  · right; left; rfl
  · left; rfl
  · right; right; exact Finset.mem_of_mem_erase hz

theorem raise_mem_top {x : E} (hx : x ∈ bot a B) : hd.raise x ∈ top a b B := by
  obtain ⟨w₀, hw₀, hmin⟩ := B.exists_min_image (fun w => hd.zc w x) hd.Bne
  have hmu : hd.mu x = hd.zc w₀ x :=
    le_antisymm (hd.mu_le hw₀) (Finset.le_inf' _ _ fun w hw => hmin w hw)
  have hxZ := Data.bot_sub_Z (b := b) hx
  have hmu0 := hd.mu_nonneg hxZ
  have hbB : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  have hzc : ∀ z ∈ insert b (insert a B), hd.zc z (hd.raise x) =
      if z = b then c * hd.mu x else if z ∈ B then hd.zc z x - hd.mu x else hd.zc z x := by
    intro z hz
    rw [zc_raise, hd.zc_vertex hz (Finset.mem_insert_self _ _), hd.zc_centroid hz]
    by_cases hzb : z = b
    · subst hzb
      simp [hbB, hd.zc_b_bot hx]
    · by_cases hzB : z ∈ B
      · simp only [hzb, hzB, ↓reduceIte]
        field_simp [hd.hcpos.ne']
        ring
      · simp [hzb, hzB]
  have haff : hd.raise x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) :=
    hd.add_mem_affZ (convexHull_subset_affineSpan _ hxZ) _
  refine mem_iUnion₂.2 ⟨w₀, hw₀, hd.mem_face haff (fun z hz => ?_) (Data.mem_Z_of_B hw₀) ?_ ?_⟩
  · rw [hzc z hz]
    split_ifs with h1 h2
    · positivity
    · linarith [hd.mu_le (x := x) h2]
    · exact hd.zc_nonneg hxZ
  · rw [hzc _ (Data.mem_Z_of_B hw₀), hmu]
    have : w₀ ≠ b := fun h => hbB (h ▸ hw₀)
    simp [this, hw₀]
  · intro z hz hzw
    simp only [Finset.mem_insert] at hz ⊢
    rcases hz with rfl | rfl | hz
    · right; left; rfl
    · left; rfl
    · right; right; exact Finset.mem_erase.2 ⟨hzw, hz⟩

theorem top_sub_image {y : E} (hy : y ∈ top a b B) : y ∈ hd.raise '' bot a B := by
  obtain ⟨w₀, hw₀, hyw⟩ := mem_iUnion₂.1 hy
  have hyZ := hd.top_sub_Z hy
  have hbZ := Finset.mem_insert_self b (insert a B)
  have hbB : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  set γ := hd.zc b y
  have hγ : 0 ≤ γ := hd.zc_nonneg hyZ
  have hyw₀ : hd.zc w₀ y = 0 := by
    rw [hd.zc_of_mem (Data.mem_Z_of_B hw₀)]
    refine simplexCoord_eq_zero_of_mem_affineSpan _ (t := insert a (insert b (B.erase w₀)))
      ?_ (convexHull_subset_affineSpan _ hyw) ?_
    · intro z hz
      simp only [Finset.mem_insert] at hz ⊢
      rcases hz with rfl | rfl | hz
      · right; left; rfl
      · left; rfl
      · right; right; exact Finset.mem_of_mem_erase hz
    · intro h
      simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      · exact hd.a_notin (h ▸ hw₀)
      · exact hbB (h ▸ hw₀)
      · exact Finset.notMem_erase _ _ h
  set x := y + (-(γ / c)) • (((c : ℝ)) • (b - finsetCentroid B)) with hxdef
  have hx' : x = y + (-γ) • (b - finsetCentroid B) := by
    rw [hxdef, smul_smul]
    congr 2
    field_simp [hd.hcpos.ne']
  have hzc : ∀ z ∈ insert b (insert a B), hd.zc z x =
      if z = b then 0 else if z ∈ B then hd.zc z y + γ / c else hd.zc z y := by
    intro z hz
    rw [hx', cAff_add_smul_sub, hd.zc_vertex hz hbZ, hd.zc_centroid hz]
    by_cases hzb : z = b
    · subst hzb
      simp [hbB, γ]
    · by_cases hzB : z ∈ B
      · simp only [hzb, hzB, ↓reduceIte]
        field_simp
        ring
      · simp [hzb, hzB]
  have hxaff : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hx']
    exact hd.add_mem_affZ (convexHull_subset_affineSpan _ hyZ) _
  have hxbot : x ∈ bot a B := by
    refine hd.mem_face hxaff (fun z hz => ?_) hbZ (by rw [hzc b hbZ]; simp)
      (fun z hz hzb => (Finset.mem_insert.1 hz).resolve_left hzb)
    rw [hzc z hz]
    have := hd.zc_nonneg (w := z) hyZ
    split_ifs
    · exact le_rfl
    · have : 0 ≤ γ / c := div_nonneg hγ hd.hcpos.le
      linarith
    · exact this
  have hmu : hd.mu x = γ / c := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun w hw => ?_)
    · refine (hd.mu_le hw₀).trans ?_
      rw [hzc _ (Data.mem_Z_of_B hw₀)]
      have : w₀ ≠ b := fun h => hbB (h ▸ hw₀)
      simp [this, hw₀, hyw₀]
    · rw [hzc _ (Data.mem_Z_of_B hw)]
      have : w ≠ b := fun h => hbB (h ▸ hw)
      simp only [this, hw, ↓reduceIte]
      linarith [hd.zc_nonneg (w := w) hyZ]
  refine ⟨x, hxbot, ?_⟩
  rw [raise, hmu, hx']
  have : (c : ℝ) * (γ / c) = γ := by field_simp [hd.hcpos.ne']
  rw [this]
  module

theorem raise_image : hd.raise '' bot a B = top a b B :=
  Subset.antisymm (image_subset_iff.2 fun _ hx => hd.raise_mem_top hx)
    fun _ hy => hd.top_sub_image hy

theorem raise_fix {x : E} (hx : x ∈ bot a B ∩ top a b B) : hd.raise x = x := by
  obtain ⟨w₀, hw₀, hxw⟩ := mem_iUnion₂.1 hx.2
  have hbB : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  have h0 : hd.zc w₀ x = 0 := by
    rw [hd.zc_of_mem (Data.mem_Z_of_B hw₀)]
    refine simplexCoord_eq_zero_of_mem_affineSpan _ (t := insert a (insert b (B.erase w₀)))
      ?_ (convexHull_subset_affineSpan _ hxw) ?_
    · intro z hz
      simp only [Finset.mem_insert] at hz ⊢
      rcases hz with rfl | rfl | hz
      · right; left; rfl
      · left; rfl
      · right; right; exact Finset.mem_of_mem_erase hz
    · intro h
      simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      · exact hd.a_notin (h ▸ hw₀)
      · exact hbB (h ▸ hw₀)
      · exact Finset.notMem_erase _ _ h
  have hmu : hd.mu x = 0 :=
    le_antisymm (h0 ▸ hd.mu_le hw₀) (hd.mu_nonneg (Data.bot_sub_Z (b := b) hx.1))
  rw [raise, hmu, mul_zero, zero_smul, add_zero]

/-! #### (T): the top is the set of topmost points in direction `a − B̂` -/

theorem tdir_mem [FiniteDimensional ℝ E] :
    a - finsetCentroid B ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E) := by
  rw [← direction_affineSpan, ← hd.affZ]
  refine AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ?_)
    ((affineSpan_mono ℝ (by exact_mod_cast
      (Finset.subset_insert a B).trans (Finset.subset_insert b _)))
      (finsetCentroid_mem_affineSpan hd.Bne))
  simp

theorem tdir_ne : a - finsetCentroid B ≠ 0 := by
  intro h
  exact hd.a_not_mem (sub_eq_zero.1 h ▸ finsetCentroid_mem_affineSpan hd.Bne)

theorem zc_tdir (w x : E) (t : ℝ) : hd.zc w (x + t • (a - finsetCentroid B)) =
    hd.zc w x + t * (hd.zc w a - hd.zc w (finsetCentroid B)) :=
  cAff_add_smul_sub _ _ _ _ _

theorem zc_top {x w₀ : E} (hw₀ : w₀ ∈ B)
    (hxw : x ∈ convexHull ℝ ((insert a (insert b (B.erase w₀)) : Finset E) : Set E)) :
    hd.zc w₀ x = 0 := by
  have hbB : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  rw [hd.zc_of_mem (Data.mem_Z_of_B hw₀)]
  refine simplexCoord_eq_zero_of_mem_affineSpan _ (t := insert a (insert b (B.erase w₀)))
    ?_ (convexHull_subset_affineSpan _ hxw) ?_
  · intro z hz
    simp only [Finset.mem_insert] at hz ⊢
    rcases hz with rfl | rfl | hz
    · right; left; rfl
    · left; rfl
    · right; right; exact Finset.mem_of_mem_erase hz
  · intro h
    simp only [Finset.mem_insert] at h
    rcases h with h | h | h
    · exact hd.a_notin (h ▸ hw₀)
    · exact hbB (h ▸ hw₀)
    · exact Finset.notMem_erase _ _ h

theorem topSet_eq [FiniteDimensional ℝ E] :
    Cyl.topSet (Zs a b B) (a - finsetCentroid B) = top a b B := by
  have hbB : b ∉ B := fun h => hd.b_notin (Finset.mem_insert_of_mem h)
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hbZ := Finset.mem_insert_self b (insert a B)
  rw [Data.Zs_eq]
  ext x
  constructor
  · rintro ⟨hxZ, hmax⟩
    obtain ⟨w₀, hw₀, hmin⟩ := B.exists_min_image (fun w => hd.zc w x) hd.Bne
    have hmu : hd.mu x = hd.zc w₀ x :=
      le_antisymm (hd.mu_le hw₀) (Finset.le_inf' _ _ fun w hw => hmin w hw)
    have hmu0 : hd.mu x = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => hmax (c * hd.mu x) (mul_pos hd.hcpos hpos) ?_)
        (hd.mu_nonneg hxZ)
      refine (mem_convexHull_iff_simplexCoord hd.indepZ).2 ⟨?_, fun k => ?_⟩
      · have ha : a ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) :=
          subset_affineSpan ℝ _ (Finset.mem_coe.2 haZ)
        have hB : finsetCentroid B ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) :=
          (affineSpan_mono ℝ (by exact_mod_cast
            (Finset.subset_insert a B).trans (Finset.subset_insert b _)))
            (finsetCentroid_mem_affineSpan hd.Bne)
        have := AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ((c : ℝ) * hd.mu x) (AffineSubspace.vsub_mem_direction ha hB))
          (convexHull_subset_affineSpan _ hxZ)
        rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this
      · rw [← hd.zc_of_mem k.2, zc_tdir, hd.zc_vertex k.2 haZ, hd.zc_centroid k.2]
        have h0 := hd.zc_nonneg (w := k) hxZ
        by_cases hkB : (k : E) ∈ B
        · have hka : (k : E) ≠ a := fun h => hd.a_notin (h ▸ hkB)
          simp only [hka, hkB, ↓reduceIte, zero_sub]
          have := hd.mu_le (x := x) hkB
          have : (c : ℝ) * hd.mu x * -(c : ℝ)⁻¹ = -hd.mu x := by
            field_simp [hd.hcpos.ne']
          linarith
        · simp only [hkB, ↓reduceIte, sub_zero]
          have := hd.mu_nonneg hxZ
          split_ifs <;> nlinarith [hd.hcpos]
    refine mem_iUnion₂.2 ⟨w₀, hw₀, hd.mem_face (convexHull_subset_affineSpan _ hxZ)
      (fun z _ => hd.zc_nonneg hxZ) (Data.mem_Z_of_B hw₀) (hmu ▸ hmu0) ?_⟩
    intro z hz hzw
    simp only [Finset.mem_insert] at hz ⊢
    rcases hz with rfl | rfl | hz
    · right; left; rfl
    · left; rfl
    · right; right; exact Finset.mem_erase.2 ⟨hzw, hz⟩
  · intro hx
    obtain ⟨w₀, hw₀, hxw⟩ := mem_iUnion₂.1 hx
    refine ⟨hd.top_sub_Z hx, fun t ht hmem => ?_⟩
    have h0 := hd.zc_nonneg (w := w₀) hmem
    rw [zc_tdir, hd.zc_top hw₀ hxw, hd.zc_vertex (Data.mem_Z_of_B hw₀) haZ,
      hd.zc_centroid (Data.mem_Z_of_B hw₀)] at h0
    have hwa : w₀ ≠ a := fun h => hd.a_notin (h ▸ hw₀)
    simp only [hwa, hw₀, ↓reduceIte, zero_sub, zero_add] at h0
    have : 0 < t * (c : ℝ)⁻¹ := mul_pos ht (inv_pos.2 hd.hcpos)
    linarith

omit hd in
theorem top_closed : IsClosed (top a b B) :=
  B.finite_toSet.isClosed_biUnion fun _ _ =>
    ((Finset.finite_toSet _).isCompact_convexHull (𝕜 := ℝ)).isClosed

omit hd in
/-- **(Fr1)**: the boundary of `B` lies in the top. -/
theorem convB_erase_sub_top {x : E} (hx : x ∈ B) :
    convexHull ℝ ((B.erase x : Finset E) : Set E) ⊆ top a b B :=
  fun _ hy => mem_iUnion₂.2 ⟨x, hx, convexHull_mono (by
    intro z hz
    simp only [Finset.coe_insert, Set.mem_insert_iff]
    exact Or.inr (Or.inr hz)) hy⟩

/-! #### Coordinates along `u` -/

theorem piA_m : hd.piA (finsetCentroid D) = v := by
  rw [piA_apply, hd.lam_m, udir]
  have hc : ((c : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_one_div_cancel hc, one_smul]
  abel

theorem vA [FiniteDimensional ℝ E] :
    v ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  rw [hd.affZ]
  exact subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self v D))

theorem mA [FiniteDimensional ℝ E] :
    finsetCentroid D ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  have hDne : D.Nonempty := by rw [← Finset.card_pos, hd.cardD]; omega
  rw [hd.affZ]
  exact (affineSpan_mono ℝ (by exact_mod_cast Finset.subset_insert v D))
    (finsetCentroid_mem_affineSpan hDne)

/-- `λ = λ(b) ζ_b` on the affine span of the blister. -/
theorem lam_eq_zc {x : E} (hx : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E)) :
    hd.lam x = hd.lam b * hd.zc b x := by
  have hbZ := Finset.mem_insert_self b (insert a B)
  have := affine_eq_of_vertices hd.indepZ hd.lam.toAffineMap (hd.lam b • (hd.zc b).toAffineMap)
    (fun z hz => by
      simp only [ContinuousAffineMap.coe_toAffineMap, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hd.zc_vertex hbZ hz]
      by_cases hzb : b = z
      · rw [← hzb]
        simp
      · simp only [hzb, ↓reduceIte, mul_zero]
        exact hd.lam_aff (subset_affineSpan ℝ _ (Finset.mem_coe.2
          ((Finset.mem_insert.1 hz).resolve_left (Ne.symm hzb))))) x hx
  simpa using this

/-- The coordinates of a projection along `u`. -/
theorem zc_piA {y x : E} (hy : y ∈ insert a B)
    (hx : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E)) :
    hd.zc y (hd.piA x) = hd.zc y x + hd.zc b x * hd.zc y (hd.piA b) := by
  have hbZ := Finset.mem_insert_self b (insert a B)
  have hyZ : y ∈ insert b (insert a B) := Finset.mem_insert_of_mem hy
  have hyb : y ≠ b := fun h => hd.b_notin (h ▸ hy)
  have := affine_eq_of_vertices hd.indepZ ((hd.zc y).toAffineMap.comp hd.piA)
    ((hd.zc y).toAffineMap + hd.zc y (hd.piA b) • (hd.zc b).toAffineMap) (fun z hz => by
      simp only [AffineMap.coe_comp, Function.comp_apply, ContinuousAffineMap.coe_toAffineMap,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hd.zc_vertex hbZ hz]
      by_cases hzb : b = z
      · rw [← hzb, hd.zc_vertex hyZ hbZ]
        simp [hyb]
      · have hz' := (Finset.mem_insert.1 hz).resolve_left (Ne.symm hzb)
        rw [hd.piA_of_lam (hd.lam_aff (subset_affineSpan ℝ _ (Finset.mem_coe.2 hz')))]
        simp [hzb]) x hx
  simpa [mul_comm] using this

theorem zc_b_v [FiniteDimensional ℝ E] : hd.zc b v = 0 := by
  have h1 := hd.lam_eq_zc hd.vA
  rw [hd.lam_v] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hd.lam_b_pos.ne'

theorem zc_b_m [FiniteDimensional ℝ E] :
    hd.zc b (finsetCentroid D) = 1 / ((c + 1) * hd.lam b) := by
  have h2 := hd.lam_eq_zc hd.mA
  rw [hd.lam_m] at h2
  have hb := hd.lam_b_pos
  rw [eq_div_iff (by positivity)]
  have : hd.zc b (finsetCentroid D) * hd.lam b = 1 / (c + 1) := by rw [h2]; ring
  rw [mul_comm ((c : ℝ) + 1), ← mul_assoc, this]
  field_simp

/-- The rate of change of the coordinates of the blister simplex along `m − v` (`m = D̂`). -/
theorem zc_y_dir [FiniteDimensional ℝ E] {y : E} (hy : y ∈ insert a B) :
    hd.zc y (finsetCentroid D) - hd.zc y v =
      -(hd.zc y (hd.piA b) * (1 / ((c + 1) * hd.lam b))) := by
  have k2 := hd.zc_piA hy hd.mA
  rw [hd.piA_m, hd.zc_b_m] at k2
  linarith

theorem zc_dir (y x : E) (t : ℝ) : hd.zc y (x + t • (finsetCentroid D - v)) =
    hd.zc y x + t * (hd.zc y (finsetCentroid D) - hd.zc y v) :=
  cAff_add_smul_sub _ _ _ _ _

theorem zc_a_piA (hθ : θ = 0) : hd.zc a (hd.piA b) = 0 := by
  subst hθ
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  rw [hd.piA_b, zero_smul, add_zero, hd.zc_centroid haZ]
  simp [hd.a_notin]

theorem zc_w_piA (hθ : θ = 0) {w : E} (hw : w ∈ B) : hd.zc w (hd.piA b) = (c : ℝ)⁻¹ := by
  subst hθ
  rw [hd.piA_b, zero_smul, add_zero, hd.zc_centroid (Data.mem_Z_of_B hw)]
  simp [hw]

theorem dir_mem [FiniteDimensional ℝ E] {x : E}
    (hx : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E)) (t : ℝ) :
    x + t • (finsetCentroid D - v) ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
  have := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hd.mA hd.vA)) hx
  rwa [vsub_eq_sub, vadd_eq_add, add_comm] at this

/-- A point of the blister with a vertex `a''` reflected through `B̂`, with nonnegative
`a`-coordinate, lies in the blister. -/
theorem mem_Zs_of_refl [FiniteDimensional ℝ E] {a'' : E}
    (ha'' : a'' = finsetCentroid B - (a - finsetCentroid B))
    (ha''S : a'' ∈ convexHull ℝ ((insert v D : Finset E) : Set E)) {x : E}
    (hx : x ∈ convexHull ℝ ((insert a'' (insert a (insert b B)) : Finset E) : Set E))
    (h0 : 0 ≤ hd.zc a x) : x ∈ Zs a b B := by
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  rw [Data.Zs_eq]
  have hxS : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _) hx
    intro z hz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact ha''S
    · exact hd.a_sig
    · exact hd.bmem
    · exact hd.B_sig hz
  refine (mem_convexHull_iff_simplexCoord hd.indepZ).2
    ⟨by rw [hd.affZ]; exact convexHull_subset_affineSpan _ hxS, fun k => ?_⟩
  rw [← hd.zc_of_mem k.2]
  by_cases hka : (k : E) = a
  · rw [hka]
    exact h0
  refine nonneg_of_mem_convexHull _ (fun z hz => ?_) hx
  rcases Finset.mem_insert.1 hz with rfl | hz
  · have e : finsetCentroid B - (a - finsetCentroid B) =
        finsetCentroid B + (-1 : ℝ) • (a - finsetCentroid B) := by module
    rw [ha'', e, cAff_add_smul_sub, hd.zc_vertex k.2 haZ]
    simp only [hka, ↓reduceIte]
    have hBZ : B ⊆ insert b (insert a B) :=
      (Finset.subset_insert a B).trans (Finset.subset_insert b _)
    have := hd.zc_nonneg (w := k) ((convexHull_mono (by exact_mod_cast hBZ))
      (finsetCentroid_mem_convexHull hd.Bne))
    linarith
  · have hz' : z ∈ insert b (insert a B) := by
      simp only [Finset.mem_insert] at hz ⊢
      tauto
    rw [hd.zc_vertex k.2 hz']
    split_ifs <;> norm_num

/-- A point of the blister with `λ = 0` lies in the bottom. -/
theorem mem_bot_of_lam {x : E} (hx : x ∈ Zs a b B) (h0 : hd.lam x = 0) : x ∈ bot a B := by
  have hface := mem_convexHull_filter_of_eq_zero hd.lam.toAffineMap
    (S := insert a (insert b B)) (fun y hy => hd.lam_nonneg (hd.Zs_sub_sig
      (subset_convexHull ℝ _ hy))) hx h0
  refine conv_filter_sub (fun y hy hy0 => ?_) hface
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact absurd hy0 hd.lam_b_pos.ne'
  · exact Finset.mem_insert_of_mem hy

/-- For `θ = 0`, the `a`-coordinate is constant along `u`. -/
theorem zc_a_dir [FiniteDimensional ℝ E] (hθ : θ = 0) (x : E) (t : ℝ) :
    hd.zc a (x + t • (finsetCentroid D - v)) = hd.zc a x := by
  rw [zc_dir, hd.zc_y_dir (Finset.mem_insert_self a B), hd.zc_a_piA hθ]
  ring

/-- For `θ = 0`, the topmost points of the blister in direction `m − v` lie in the top. -/
theorem top_of_max [FiniteDimensional ℝ E] (hθ : θ = 0) {x : E} (hx : x ∈ Zs a b B)
    (hmax : ∀ t : ℝ, 0 < t → x + t • (finsetCentroid D - v) ∉ Zs a b B) : x ∈ top a b B := by
  have hxZ : x ∈ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [← Data.Zs_eq]
    exact hx
  have hK : 0 < 1 / ((c + 1) * hd.lam b) := by
    have := hd.lam_b_pos
    positivity
  set K := 1 / ((c + 1) * hd.lam b)
  obtain ⟨w₀, hw₀, hmin⟩ := B.exists_min_image (fun w => hd.zc w x) hd.Bne
  have hmu : hd.mu x = hd.zc w₀ x :=
    le_antisymm (hd.mu_le hw₀) (Finset.le_inf' _ _ fun w hw => hmin w hw)
  have hmu0 : hd.mu x = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => hmax (c * hd.mu x / K) (by
      have := hd.hcpos
      positivity) ?_) (hd.mu_nonneg hxZ)
    rw [Data.Zs_eq]
    refine (mem_convexHull_iff_simplexCoord hd.indepZ).2
      ⟨hd.dir_mem (convexHull_subset_affineSpan _ hxZ) _, fun k => ?_⟩
    rw [← hd.zc_of_mem k.2, zc_dir]
    have h0 := hd.zc_nonneg (w := k) hxZ
    by_cases hkb : (k : E) = b
    · rw [hkb, hd.zc_b_m, hd.zc_b_v]
      have := hd.hcpos
      have : 0 ≤ c * hd.mu x / K * (K - 0) := by positivity
      rw [hkb] at h0
      linarith
    · have hk : (k : E) ∈ insert a B := (Finset.mem_insert.1 k.2).resolve_left hkb
      rw [hd.zc_y_dir hk]
      by_cases hkB : (k : E) ∈ B
      · rw [hd.zc_w_piA hθ hkB]
        have hle := hd.mu_le (x := x) hkB
        have : c * hd.mu x / K * -((c : ℝ)⁻¹ * K) = -hd.mu x := by
          field_simp [hd.hcpos.ne']
        rw [this]
        linarith
      · have hka : (k : E) = a := (Finset.mem_insert.1 hk).resolve_right hkB
        rw [hka, hd.zc_a_piA hθ]
        rw [hka] at h0
        simpa using h0
  refine mem_iUnion₂.2 ⟨w₀, hw₀, hd.mem_face (convexHull_subset_affineSpan _ hxZ)
    (fun z _ => hd.zc_nonneg hxZ) (Data.mem_Z_of_B hw₀) (hmu ▸ hmu0) ?_⟩
  intro z hz hzw
  simp only [Finset.mem_insert] at hz ⊢
  rcases hz with rfl | rfl | hz
  · right; left; rfl
  · left; rfl
  · right; right; exact Finset.mem_erase.2 ⟨hzw, hz⟩

/-- For `θ = 0`, from a point of the top one leaves the blister in direction `m − v`. -/
theorem not_up [FiniteDimensional ℝ E] (hθ : θ = 0) {x : E} (hx : x ∈ top a b B) {t : ℝ}
    (ht : 0 < t) : x + t • (finsetCentroid D - v) ∉ Zs a b B := by
  intro hmem
  rw [Data.Zs_eq] at hmem
  obtain ⟨w₀, hw₀, hxw⟩ := mem_iUnion₂.1 hx
  have h0 := hd.zc_nonneg (w := w₀) hmem
  rw [zc_dir, hd.zc_top hw₀ hxw, hd.zc_y_dir (Finset.mem_insert_of_mem hw₀), hd.zc_w_piA hθ hw₀]
    at h0
  have : 0 < t * ((c : ℝ)⁻¹ * (1 / ((c + 1) * hd.lam b))) := by
    have := hd.lam_b_pos
    have := hd.hcpos
    positivity
  linarith

/-- The affine piece of the raising map where the `w`-coordinate is the smallest. -/
def raiseAff [FiniteDimensional ℝ E] (w : E) : E →ᴬ[ℝ] E :=
  ⟨AffineMap.id ℝ E + (AffineMap.lineMap (0 : E) ((c : ℝ) • (b - finsetCentroid B))).comp
    (hd.zc w).toAffineMap, AffineMap.continuous_of_finiteDimensional _⟩

theorem raise_isPLOn [FiniteDimensional ℝ E] : TauCeti.IsPLOn hd.raise (bot a B) := by
  refine (TauCeti.isPiecewiseAffineOn_of_finite (C := B.infCell hd.zc)
    (A := fun w => hd.raiseAff w) (fun w => B.isConvexPolyhedron_infCell hd.zc w)
    ((subset_univ _).trans (B.subset_iUnion_infCell hd.Bne hd.zc)) ?_).isPLOn.mono (subset_univ _)
  intro w x hx
  have hmu : hd.mu x = hd.zc w x := B.infAffine_eq_of_mem_infCell hd.Bne hd.zc w hx.2
  show x + _ = x + AffineMap.lineMap (0 : E) ((c : ℝ) • (b - finsetCentroid B)) (hd.zc w x)
  rw [hmu, AffineMap.lineMap_apply_module', sub_zero, add_zero, smul_smul, mul_comm]

theorem raise_eq_raiseAff [FiniteDimensional ℝ E] {w : B} {x : E} (hx : x ∈ B.infCell hd.zc w) :
    hd.raise x = hd.raiseAff w x := by
  have hmu : hd.mu x = hd.zc w x := B.infAffine_eq_of_mem_infCell hd.Bne hd.zc w hx
  show x + _ = x + AffineMap.lineMap (0 : E) ((c : ℝ) • (b - finsetCentroid B)) (hd.zc w x)
  rw [hmu, AffineMap.lineMap_apply_module', sub_zero, add_zero, smul_smul, mul_comm]

/-- A point of the bottom with vanishing `a`-coordinate lies in `conv B`. -/
theorem mem_convB_of_za {x : E} (hx : x ∈ bot a B) (h0 : hd.zc a x = 0) :
    x ∈ convexHull ℝ (B : Set E) := by
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have hface := mem_convexHull_filter_of_eq_zero (hd.zc a).toAffineMap (S := insert a B)
    (fun y hy => hd.zc_nonneg (Data.bot_sub_Z (b := b) (subset_convexHull ℝ _ hy))) hx h0
  refine conv_filter_sub (fun y hy hy0 => ?_) hface
  rcases Finset.mem_insert.1 hy with rfl | hy
  · simp only [ContinuousAffineMap.coe_toAffineMap, hd.zc_vertex haZ haZ, ↓reduceIte] at hy0
    exact absurd hy0 one_ne_zero
  · exact hy

/-- **(F)** with a positive `a`-coordinate at the interior point. -/
theorem fibre_of_pos [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Zs a b B) {t : ℝ} (ht : 0 < t)
    (hpt : p + t • udir v D ∈ Zs a b B) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t)
    (ha : 0 < hd.zc a (p + r • udir v D)) :
    ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E), ‖w‖ < ε →
      p + r • udir v D + w ∈ Zs a b B := by
  have hmZ : p + r • udir v D ∈ Zs a b B := by
    have e : p + r • udir v D = p + (r / t) • ((p + t • udir v D) - p) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
    rw [e]
    exact (convex_convexHull ℝ ((insert a (insert b B) : Finset E) : Set E)).add_smul_sub_mem
      hp hpt ⟨div_nonneg hr.1.le ht.le, (div_le_one ht).2 hr.2.le⟩
  rw [Data.Zs_eq] at hmZ
  obtain ⟨ε, hε, hnhd⟩ := hd.nhd_coords (convexHull_subset_affineSpan _ hmZ)
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨haff, hpos⟩ := hnhd w hw hwε
  rw [Data.Zs_eq]
  refine (mem_convexHull_iff_simplexCoord hd.indepZ).2 ⟨haff, fun y => (hpos y ?_).le⟩
  by_cases hya : (y : E) = a
  · have hyZ : a ∈ insert b (insert a B) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
    have hy : y = ⟨a, hyZ⟩ := Subtype.ext hya
    rw [hy, ← hd.zc_of_mem hyZ]
    exact ha
  · exact hd.coord_pos_seg hp hpt hr y (Or.inl hya)

/-- A triangulation of the bottom on whose simplices the raising map is affine. -/
theorem exists_Tb [FiniteDimensional ℝ E] : ∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧
    Tb.space = bot a B ∧
    ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn hd.raise A (convexHull ℝ (s : Set E)) := by
  obtain ⟨K, ⟨hKf, hK⟩, -, haff⟩ := IsCompactPolyhedron.exists_triangulation
    (isCompactPolyhedron_convexHull_finset (insert a B)) (ι := Empty) (Y := Empty.elim) (fun i => i.elim) (fun i => i.elim)
    (M := Unit) (f := fun _ => hd.raise) (fun _ => hd.raise_isPLOn)
  refine ⟨K, hKf, hK, fun s hs => ?_⟩
  obtain ⟨A, hA⟩ := haff s hs ()
  exact ⟨A.toAffineMap, hA⟩

/-! #### (Fr2): the frontier of the bottom in `|C₀|` -/

theorem pos_of_not_top {x : E} (hx : x ∈ bot a B) (hxt : x ∉ top a b B) : 0 < hd.mu x := by
  by_contra h
  push Not at h
  have h0 : hd.mu x = 0 := le_antisymm h (hd.mu_nonneg (Data.bot_sub_Z (b := b) hx))
  apply hxt
  have := hd.raise_mem_top hx
  rwa [raise, h0, mul_zero, zero_smul, add_zero] at this

/-- The centroid of `B` has positive `Σ`-coordinates on the base `E = D \ d` of `vE`. -/
theorem centroid_pos_E [FiniteDimensional ℝ E] (hvB : v ∉ affineSpan ℝ (B : Set E)) {e : E}
    (he : e ∈ D.erase d) :
    0 < simplexCoord (C.indep hd.faceS)
      ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩ (finsetCentroid B) := by
  set g := simplexCoord (C.indep hd.faceS)
    ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩
  have hev : e ≠ v := fun h => hd.vD (h ▸ Finset.mem_of_mem_erase he)
  have hnn : ∀ y ∈ insert v (D.erase d), 0 ≤ g y := fun y hy =>
    simplexCoord_nonneg _ (VE_sub_sig (subset_convexHull ℝ _ hy)) _
  refine lt_of_le_of_ne (simplexCoord_nonneg _ (VE_sub_sig hd.centroid_mem) _) fun h0 => hvB ?_
  have hBw := zero_of_centroid hd.Bne g (fun w hw => simplexCoord_nonneg _ (hd.B_sig hw) _)
    h0.symm
  set F := (insert v (D.erase d)).erase e with hFdef
  have hBF : ∀ w ∈ B, w ∈ affineSpan ℝ (F : Set E) := by
    intro w hw
    have hface := mem_convexHull_filter_of_eq_zero g.toAffineMap (S := insert v (D.erase d)) hnn
      (hd.Bsub w hw) (hBw w hw)
    refine convexHull_subset_affineSpan _ (conv_filter_sub (fun y hy hy0 =>
      Finset.mem_erase.2 ⟨fun hye => ?_, hy⟩) hface)
    rw [hye] at hy0
    simp only [ContinuousAffineMap.coe_toAffineMap, g, simplexCoord_vertex _ _
      (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)), ↓reduceIte] at hy0
    exact one_ne_zero hy0
  have hBind : AffineIndependent ℝ ((↑) : B → E) :=
    T.indep (T.down_closed hd.sface hd.Bs hd.Bne)
  have hVEC : insert v (D.erase d) ∈ C.faces :=
    C.down_closed hd.faceS VE_subset (Finset.insert_nonempty _ _)
  have hFind : AffineIndependent ℝ ((↑) : F → E) := by
    have hs : AffineIndepOn ℝ id (((insert v (D.erase d)) : Finset E) : Set E) := C.indep hVEC
    have h := hs.mono (t := (F : Set E)) (by exact_mod_cast Finset.erase_subset e _)
    exact h
  have hcardF : F.card = c := by
    rw [hFdef, Finset.card_erase_of_mem (Finset.mem_insert_of_mem he),
      Finset.card_insert_of_notMem (fun h => hd.vD (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hd.dmem, hd.cardD]
    simp
  have hc : 1 ≤ c := by
    have := hd.Bne.card_pos
    rw [hd.cardB] at this
    omega
  have hdim : Module.finrank ℝ (affineSpan ℝ (F : Set E)).direction = c - 1 := by
    rw [direction_affineSpan, ← TopComb.RegNbhd.range_coe_finset F]
    exact hFind.finrank_vectorSpan (by rw [Fintype.card_coe, hcardF]; omega)
  have hle : affineSpan ℝ (Set.range ((↑) : B → E)) ≤ affineSpan ℝ (F : Set E) := by
    rw [TopComb.RegNbhd.range_coe_finset]
    exact affineSpan_le.2 fun w hw => hBF w hw
  have heq := hBind.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle
    (by rw [Fintype.card_coe, hd.cardB, hdim]; omega)
  rw [TopComb.RegNbhd.range_coe_finset] at heq
  rw [heq]
  exact subset_affineSpan ℝ _ (Finset.mem_coe.2
    (Finset.mem_erase.2 ⟨Ne.symm hev, Finset.mem_insert_self _ _⟩))

/-- A point of the bottom off the top has positive `Σ`-coordinates on the base of `vE`. -/
theorem E_pos [FiniteDimensional ℝ E] (hvB : v ∉ affineSpan ℝ (B : Set E)) {x : E}
    (hx : x ∈ bot a B) (hmu : 0 < hd.mu x) {e : E} (he : e ∈ D.erase d) :
    0 < simplexCoord (C.indep hd.faceS)
      ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩ x := by
  set g := simplexCoord (C.indep hd.faceS)
    ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩
  have hxS : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := hd.Zs_sub_sig (bot_sub_Zs hx)
  refine lt_of_le_of_ne (simplexCoord_nonneg _ hxS _) fun h0 => ?_
  have hface := mem_convexHull_filter_of_eq_zero g.toAffineMap (S := insert a B)
    (fun y hy => simplexCoord_nonneg _ (hd.Zs_sub_sig (bot_sub_Zs (subset_convexHull ℝ _ hy))) _)
    hx h0.symm
  have hBw : ∀ w ∈ B, g w = 0 := by
    intro w hw
    by_contra hgw
    have hz : hd.zc w x = 0 := by
      rw [hd.zc_of_mem (Data.mem_Z_of_B hw)]
      refine simplexCoord_eq_zero_of_mem_affineSpan _
        (t := (insert a B).filter fun y => g.toAffineMap y = 0) ?_
        (convexHull_subset_affineSpan _ hface) ?_
      · intro y hy
        exact Finset.mem_insert_of_mem (Finset.mem_filter.1 hy).1
      · intro hm
        exact hgw (Finset.mem_filter.1 hm).2
    have := hd.mu_le (x := x) hw
    linarith
  have hpos := hd.centroid_pos_E hvB he
  have hsum := affine_sum g.toAffineMap B (fun _ => (B.card : ℝ)⁻¹) (sum_inv_card hd.Bne)
  simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at hsum
  rw [← finsetCentroid_eq_sum] at hsum
  rw [hsum, Finset.sum_eq_zero (fun w hw => by rw [hBw w hw, mul_zero])] at hpos
  exact lt_irrefl _ hpos

theorem zc_b_VE [FiniteDimensional ℝ E] {y : E}
    (hyVE : y ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)) : hd.zc b y = 0 := by
  have hyA : y ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact convexHull_subset_affineSpan _ (VE_sub_sig hyVE)
  have := hd.lam_eq_zc hyA
  rw [hd.lam_VE hyVE] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hd.lam_b_pos.ne'

/-- A point of `vE` with nonnegative `a`- and `B`-coordinates lies in the bottom. -/
theorem mem_bot_of_VE [FiniteDimensional ℝ E] {y : E}
    (hyVE : y ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E))
    (hya : 0 ≤ hd.zc a y) (hyw : ∀ w ∈ B, 0 ≤ hd.zc w y) : y ∈ bot a B := by
  have hbZ := Finset.mem_insert_self b (insert a B)
  have hyA : y ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact convexHull_subset_affineSpan _ (VE_sub_sig hyVE)
  have hb0 := hd.zc_b_VE hyVE
  refine hd.mem_face hyA (fun z hz => ?_) hbZ hb0
    (fun z hz hzb => (Finset.mem_insert.1 hz).resolve_left hzb)
  rcases Finset.mem_insert.1 hz with rfl | hz
  · rw [hb0]
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact hya
  · exact hyw z hz

/-- Small moves inside `aff Σ`, in terms of the extended coordinates. -/
theorem nhd_zc [FiniteDimensional ℝ E] {x : E}
    (hx : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E)) :
    ∃ ε > (0 : ℝ), ∀ y ∈ ball x ε, y ∈ convexHull ℝ ((insert v D : Finset E) : Set E) →
      ∀ z ∈ insert b (insert a B), 0 < hd.zc z x → 0 < hd.zc z y := by
  have hxA : x ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact convexHull_subset_affineSpan _ hx
  obtain ⟨ε, hε, hn⟩ := hd.nhd_coords hxA
  refine ⟨ε, hε, fun y hyb hyS z hz hpos => ?_⟩
  have hw : y - x ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hyS)
      (convexHull_subset_affineSpan _ hx)
  have hwε : ‖y - x‖ < ε := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.1 hyb
  obtain ⟨-, hp⟩ := hn (y - x) hw hwε
  rw [add_sub_cancel] at hp
  rw [hd.zc_of_mem hz] at hpos ⊢
  exact hp ⟨z, hz⟩ hpos

/-- In case 1 (`B` in the base of `vE`), the `a`-coordinate is nonnegative on `vE`. -/
theorem zc_a_VE [FiniteDimensional ℝ E]
    (hv0 : simplexCoord (C.indep hd.faceS) ⟨v, Finset.mem_insert_self v D⟩
      (finsetCentroid B) = 0) {y : E}
    (hyVE : y ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E)) : 0 ≤ hd.zc a y := by
  set g := simplexCoord (C.indep hd.faceS) ⟨v, Finset.mem_insert_self v D⟩
  have hbZ := Finset.mem_insert_self b (insert a B)
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have hBw := zero_of_centroid hd.Bne g (fun w hw => simplexCoord_nonneg _ (hd.B_sig hw) _) hv0
  -- `g(a) > 0`, otherwise `a, B` lie in the base `D \ d`, which has only `c` vertices
  have hga : 0 < g a := by
    refine lt_of_le_of_ne (simplexCoord_nonneg _ hd.a_sig _) fun h0 => ?_
    have hsub : ∀ z ∈ insert a B, z ∈ affineSpan ℝ ((D.erase d : Finset E) : Set E) := by
      intro z hz
      have hz0 : g z = 0 := by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact h0.symm
        · exact hBw z hz
      have hzVE : z ∈ convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hd.amem
        · exact hd.Bsub z hz
      have hface := mem_convexHull_filter_of_eq_zero g.toAffineMap
        (S := insert v (D.erase d)) (fun y hy => simplexCoord_nonneg _
          (VE_sub_sig (subset_convexHull ℝ _ hy)) _) hzVE hz0
      refine convexHull_subset_affineSpan _ (conv_filter_sub (fun y hy hy0 => ?_) hface)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simp only [ContinuousAffineMap.coe_toAffineMap, g, simplexCoord_vertex _ _
          (Finset.mem_insert_self y D), ↓reduceIte] at hy0
        exact absurd hy0 one_ne_zero
      · exact hy
    have hind : AffineIndependent ℝ ((↑) : ↥(insert a B) → E) := by
      have hs : AffineIndepOn ℝ id (((insert b (insert a B)) : Finset E) : Set E) := hd.indepZ
      have h := hs.mono (t := ((insert a B : Finset E) : Set E))
        (by exact_mod_cast Finset.subset_insert b _)
      exact h
    have hle := hind.card_le_card_of_subset_affineSpan hsub
    rw [Finset.card_insert_of_notMem hd.a_notin, hd.cardB, Finset.card_erase_of_mem hd.dmem,
      hd.cardD] at hle
    omega
  have hyA : y ∈ affineSpan ℝ ((insert b (insert a B) : Finset E) : Set E) := by
    rw [hd.affZ]
    exact convexHull_subset_affineSpan _ (VE_sub_sig hyVE)
  have key := affine_eq_of_vertices hd.indepZ g.toAffineMap
    (g a • (hd.zc a).toAffineMap + g b • (hd.zc b).toAffineMap) (fun z hz => by
      simp only [ContinuousAffineMap.coe_toAffineMap, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd.zc_vertex haZ hz, hd.zc_vertex hbZ hz]
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · have : a ≠ z := fun h => hd.b_notin (h ▸ Finset.mem_insert_self a B)
        simp [this]
      rcases Finset.mem_insert.1 hz' with rfl | hzB
      · have : b ≠ z := fun h => hd.b_notin (h ▸ Finset.mem_insert_self z B)
        simp [this]
      · have h1 : a ≠ z := fun h => hd.a_notin (h ▸ hzB)
        have h2 : b ≠ z := fun h => hd.b_notin (h ▸ Finset.mem_insert_of_mem hzB)
        simp [h1, h2, hBw z hzB]) y hyA
  simp only [ContinuousAffineMap.coe_toAffineMap, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd.zc_b_VE hyVE, mul_zero, add_zero] at key
  have hgy : 0 ≤ g y := simplexCoord_nonneg _ (VE_sub_sig hyVE) _
  rw [key] at hgy
  exact nonneg_of_mul_nonneg_right (by linarith) hga

/-- **(Fr2)** in case 1 (`B` in the base of `vE`). -/
theorem fr2_one [FiniteDimensional ℝ E] {TL : SimplicialComplex ℝ E} (hS : Setting C T TL v c)
    (hvB : v ∉ affineSpan ℝ (B : Set E))
    (hv0 : simplexCoord (C.indep hd.faceS) ⟨v, Finset.mem_insert_self v D⟩
      (finsetCentroid B) = 0) {x : E} (hx : x ∈ bot a B \ top a b B) :
    ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ bot a B := by
  have hmu := hd.pos_of_not_top hx.1 hx.2
  have hxS : x ∈ convexHull ℝ ((insert v D : Finset E) : Set E) := hd.Zs_sub_sig (bot_sub_Zs hx.1)
  obtain ⟨ε₁, hε₁, h1⟩ := near_VE hS hd.vD hd.cardD hd.faceS hd.dmem hxS
    (fun e he => hd.E_pos hvB hx.1 hmu he)
  obtain ⟨ε₂, hε₂, h2⟩ := hd.nhd_zc hxS
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y ⟨hyb, hyC⟩ => ?_⟩
  have hyVE := h1 y ⟨Metric.ball_subset_ball (min_le_left _ _) hyb, hyC⟩
  refine hd.mem_bot_of_VE hyVE (hd.zc_a_VE hv0 hyVE) fun w hw => (h2 y
    (Metric.ball_subset_ball (min_le_right _ _) hyb) (VE_sub_sig hyVE) w (Data.mem_Z_of_B hw)
    (hmu.trans_le (hd.mu_le hw))).le

end Data

/-! ### (B1) -/

section B1

variable {C T : SimplicialComplex ℝ E} {v : E} {c : ℕ} {δ θ θ' : ℝ}

theorem out_unique {B D s : Finset E} {d a b : E} (hd : Data C T v c δ B D d a b s θ) {p q : E}
    (hps : p ∈ s) (hpB : p ∉ B) (hqs : q ∈ s) (hqB : q ∉ B) : p = q := by
  have hcard : (s \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hd.Bs, hd.cards, hd.cardB]
    omega
  exact Finset.card_le_one.1 hcard.le p (Finset.mem_sdiff.2 ⟨hps, hpB⟩) q
    (Finset.mem_sdiff.2 ⟨hqs, hqB⟩)

theorem eq_erase {B D s : Finset E} {d a b : E} (hd : Data C T v c δ B D d a b s θ) {p : E}
    (hps : p ∈ s) (hpB : p ∉ B) : B = s.erase p :=
  Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2 ⟨fun h => hpB (h ▸ hy), hd.Bs hy⟩)
    (by rw [Finset.card_erase_of_mem hps, hd.cards, hd.cardB]; omega)

/-- **(B1) for bottoms.** -/
theorem bot_inter {B B' D D' s s' : Finset E} {d d' a a' b b' : E}
    (hd : Data C T v c δ B D d a b s θ) (hd' : Data C T v c δ B' D' d' a' b' s' θ') (hne : B ≠ B') :
    bot a B ∩ bot a' B' ⊆ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E) := by
  rintro x ⟨hx, hx'⟩
  by_cases hss : s = s'
  · subst hss
    obtain ⟨p, hps, hpB⟩ := hd.exists_out
    obtain ⟨q, hqs, hqB'⟩ := hd'.exists_out
    have hpq : p ≠ q := by
      intro hpq
      subst hpq
      exact hne ((eq_erase hd hps hpB).trans (eq_erase hd' hps hqB').symm)
    have hqB : q ∈ B := by
      by_contra h
      exact hpq (out_unique hd hps hpB hqs h)
    have hpB' : p ∈ B' := by
      by_contra h
      exact hpq (out_unique hd' hps h hqs hqB')
    obtain ⟨σ, hσ0, hσB, hσk⟩ := hd.bot_coords hx
    obtain ⟨σ', hσ'0, hσ'B, hσ'k⟩ := hd'.bot_coords hx'
    set G := fun k : s => simplexCoord (T.indep hd.sface) k with hG
    have hσk' : ∀ k (hk : k ∈ s), σ' * G ⟨k, hk⟩ a' ≤ G ⟨k, hk⟩ x ∧
        (k ∉ B' → G ⟨k, hk⟩ x = σ' * G ⟨k, hk⟩ a') := hσ'k
    have hapos' : ∀ k : s, 0 < G k a' := hd'.apos
    have hout' : ∀ k : s, (k : E) ∉ B' → G k a' < 1 / (2 * c) := hd'.astar_out
    have hin' : ∀ k : s, (k : E) ∈ B' → 1 / (2 * c) < G k a' := hd'.astar_in
    have hp1 := (hσk p hps).2 hpB
    have hq1 := (hσk q hqs).1
    have hq2 := (hσk' q hqs).2 hqB'
    have hp2 := (hσk' p hps).1
    have hgpa := hd.astar_out ⟨p, hps⟩ hpB
    have hgqa := hd.astar_in ⟨q, hqs⟩ hqB
    have hgqa' := hout' ⟨q, hqs⟩ hqB'
    have hgpa' := hin' ⟨p, hps⟩ hpB'
    have hσ : σ = 0 ∨ σ' = 0 := by
      by_contra h
      push Not at h
      have h1 : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm h.1)
      have h2 : 0 < σ' := lt_of_le_of_ne hσ'0 (Ne.symm h.2)
      have e1 : σ * G ⟨q, hqs⟩ a < σ / (2 * c) := by
        calc σ * G ⟨q, hqs⟩ a ≤ σ' * G ⟨q, hqs⟩ a' := by rw [← hq2]; exact hq1
          _ < σ' * (1 / (2 * c)) := mul_lt_mul_of_pos_left hgqa' h2
          _ < σ' * G ⟨p, hps⟩ a' := mul_lt_mul_of_pos_left hgpa' h2
          _ ≤ σ * G ⟨p, hps⟩ a := by rw [← hp1]; exact hp2
          _ < σ * (1 / (2 * c)) := mul_lt_mul_of_pos_left hgpa h1
          _ = σ / (2 * c) := by ring
      have e2 : σ * (1 / (2 * c)) < σ * G ⟨q, hqs⟩ a := mul_lt_mul_of_pos_left hgqa h1
      have : σ / (2 * c) = σ * (1 / (2 * c)) := by ring
      linarith
    rcases hσ with h | h
    · have hxB := hσB h
      rw [h, zero_mul] at hp1
      have : σ' = 0 := by
        by_contra h'
        have h2 : 0 < σ' := lt_of_le_of_ne hσ'0 (Ne.symm h')
        have := mul_pos h2 (hapos' ⟨p, hps⟩)
        linarith
      exact ⟨hxB, hσ'B this⟩
    · have hxB' := hσ'B h
      rw [h, zero_mul] at hq2
      have : σ = 0 := by
        by_contra h'
        have h1 : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm h')
        have := mul_pos h1 (hd.apos ⟨q, hqs⟩)
        linarith
      exact ⟨hσB this, hxB'⟩
  · have hmem := T.inter_subset_convexHull hd.sface hd'.sface
      ⟨hd.bot_sub_s hx, hd'.bot_sub_s hx'⟩
    have hnsub : ∀ {s₁ s₂ : Finset E}, s₁.card = c + 1 → s₂.card = c + 1 → s₁ ≠ s₂ →
        ∃ k ∈ s₁, k ∉ s₂ := by
      intro s₁ s₂ h1 h2 hne
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hne (Finset.eq_of_subset_of_card_le (fun y hy => h y hy) (by omega))
    obtain ⟨k, hks, hks'⟩ := hnsub hd.cards hd'.cards hss
    obtain ⟨k', hk's', hk's⟩ := hnsub hd'.cards hd.cards (Ne.symm hss)
    refine ⟨hd.mem_convB_of_coord hx hks (simplexCoord_eq_zero_of_mem_affineSpan _
      (t := s ∩ s') Finset.inter_subset_left ?_ (fun h => hks' (Finset.mem_inter.1 h).2)),
      hd'.mem_convB_of_coord hx' hk's' (simplexCoord_eq_zero_of_mem_affineSpan _
      (t := s ∩ s') Finset.inter_subset_right ?_ (fun h => hk's (Finset.mem_inter.1 h).1))⟩
    · rw [Finset.coe_inter]
      exact convexHull_subset_affineSpan _ hmem
    · rw [Finset.coe_inter]
      exact convexHull_subset_affineSpan _ hmem

/-- **(B1)**: distinct blisters meet only inside `B ∩ B'`. -/
theorem inter_Zs {B B' D D' s s' : Finset E} {d d' a a' b b' : E}
    (hd : Data C T v c δ B D d a b s θ) (hd' : Data C T v c δ B' D' d' a' b' s' θ') (hne : B ≠ B') :
    Zs a b B ∩ Zs a' b' B' ⊆ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E) := by
  rintro x ⟨hx, hx'⟩
  by_cases hDD : D = D'
  · subst hDD
    obtain ⟨h1, -, h3⟩ := hd.exit hx
    obtain ⟨h1', -, h3'⟩ := hd'.exit hx'
    have hbotS : ∀ y ∈ bot a B, y ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
      fun y hy => hd.Zs_sub_sig (Data.bot_sub_Zs hy)
    have hbotS' : ∀ y ∈ bot a' B', y ∈ convexHull ℝ ((insert v D : Finset E) : Set E) :=
      fun y hy => hd'.Zs_sub_sig (Data.bot_sub_Zs hy)
    have htt : ((c : ℝ) + 1) * hd.lam x = ((c : ℝ) + 1) * hd'.lam x := by
      refine le_antisymm ?_ ?_
      · by_contra h
        push Not at h
        exact h3' _ h (hbotS _ h1)
      · by_contra h
        push Not at h
        exact h3 _ h (hbotS' _ h1')
    rw [← htt] at h1'
    have hq := bot_inter hd hd' hne ⟨h1, h1'⟩
    by_cases ht : 0 < hd.lam x
    · exact absurd (by rw [Data.piA_apply]; exact hq) (hd.piA_not_mem hx ht
        (T.down_closed hd'.sface hd'.Bs hd'.Bne) hd'.cardB hne)
    · have h0 : hd.lam x = 0 := le_antisymm (not_lt.1 ht) (hd.lam_nonneg (hd.Zs_sub_sig hx))
      rw [h0, mul_zero, zero_smul, add_zero] at hq
      exact hq
  · -- different top simplices: `x` lies in the common face, inside `|C₀|`
    have hmem := C.inter_subset_convexHull hd.faceS hd'.faceS
      ⟨hd.Zs_sub_sig hx, hd'.Zs_sub_sig hx'⟩
    have hcard : ((insert v D ∩ insert v D').erase v).card ≤ c := by
      have hsub : (insert v D ∩ insert v D').erase v ⊆ D ∩ D' := by
        intro y hy
        obtain ⟨hyv, hy⟩ := Finset.mem_erase.1 hy
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
        exact Finset.mem_inter.2 ⟨(Finset.mem_insert.1 h1).resolve_left hyv,
          (Finset.mem_insert.1 h2).resolve_left hyv⟩
      refine (Finset.card_le_card hsub).trans ?_
      by_contra h
      push Not at h
      have h1 : D ∩ D' = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hd.cardD]; omega)
      have h2 : D ∩ D' = D' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hd'.cardD]; omega)
      exact hDD (h1.symm.trans h2)
    have hxC : x ∈ coneSkelSpace C v c := ⟨insert v D ∩ insert v D',
      C.down_closed hd.faceS Finset.inter_subset_left ⟨v, by simp⟩, hcard,
      by rw [Finset.coe_inter]; exact hmem⟩
    exact bot_inter hd hd' hne ⟨hd.inter_coneSkel ▸ ⟨hx, hxC⟩, hd'.inter_coneSkel ▸ ⟨hx', hxC⟩⟩

end B1

/-! ### The two-sided blister (Zeeman's case 2) -/

/-- The data of a two-sided blister: two half-blisters on both sides of `B` in `vE`, sharing `b`
below `B̂`. -/
structure Data2 (C T : SimplicialComplex ℝ E) (v : E) (c : ℕ) (δ : ℝ) (B D : Finset E)
    (d a a' b : E) (s s' : Finset E) : Prop where
  hp : Data C T v c δ B D d a b s 0
  hm : Data C T v c δ B D d a' b s' 0
  refl : a' = finsetCentroid B - (a - finsetCentroid B)

/-- The two-sided blister `conv (a, a', b, B)`. -/
def Z2 (a a' b : E) (B : Finset E) : Set E :=
  convexHull ℝ ((insert a (insert a' (insert b B)) : Finset E) : Set E)

/-- Its bottom `conv (a, a', B)`. -/
def bot2 (a a' : E) (B : Finset E) : Set E :=
  convexHull ℝ ((insert a (insert a' B) : Finset E) : Set E)

/-- Its top `a b Ḃ ∪ a' b Ḃ`. -/
def top2 (a a' b : E) (B : Finset E) : Set E := top a b B ∪ top a' b B

namespace Data2

variable {C T : SimplicialComplex ℝ E} {v : E} {c : ℕ} {δ : ℝ} {B D : Finset E}
  {d a a' b : E} {s s' : Finset E}

variable (h2 : Data2 C T v c δ B D d a a' b s s')
include h2

theorem refl' : a = finsetCentroid B - (a' - finsetCentroid B) := by
  rw [h2.refl]
  abel

theorem h_a' : h2.hp.zc a a' = -1 := by
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have key : ∀ y, y = finsetCentroid B - (a - finsetCentroid B) → h2.hp.zc a y = -1 := by
    rintro y rfl
    rw [show finsetCentroid B - (a - finsetCentroid B) =
        finsetCentroid B + (-1 : ℝ) • (a - finsetCentroid B) by module, cAff_add_smul_sub,
      h2.hp.zc_vertex haZ haZ, h2.hp.zc_centroid haZ]
    simp [h2.hp.a_notin]
  exact key _ h2.refl

/-- The `a'`-coordinate of the `−` half is minus the `a`-coordinate of the `+` half. -/
theorem rel [FiniteDimensional ℝ E] {x : E}
    (hx : x ∈ affineSpan ℝ ((insert v D : Finset E) : Set E)) :
    h2.hm.zc a' x = -h2.hp.zc a x := by
  have hx' : x ∈ affineSpan ℝ ((insert b (insert a' B) : Finset E) : Set E) := by
    rw [h2.hm.affZ]
    exact hx
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have ha'Z : a' ∈ insert b (insert a' B) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self a' B)
  have := affine_eq_of_vertices h2.hm.indepZ (h2.hm.zc a').toAffineMap
    ((-1 : ℝ) • (h2.hp.zc a).toAffineMap) (fun z hz => by
      simp only [ContinuousAffineMap.coe_toAffineMap, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, h2.hm.zc_vertex ha'Z hz]
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · have hbZ := Finset.mem_insert_self z (insert a B)
        rw [h2.hp.zc_vertex haZ hbZ]
        have h1 : a' ≠ z := fun h => h2.hm.b_notin (h ▸ Finset.mem_insert_self a' B)
        have h2' : a ≠ z := fun h => h2.hp.b_notin (h ▸ Finset.mem_insert_self a B)
        simp [h1, h2']
      rcases Finset.mem_insert.1 hz' with rfl | hzB
      · rw [h2.h_a']
        simp
      · rw [h2.hp.zc_vertex haZ (Data.mem_Z_of_B hzB)]
        have h1 : a' ≠ z := fun h => h2.hm.a_notin (h ▸ hzB)
        have h2' : a ≠ z := fun h => h2.hp.a_notin (h ▸ hzB)
        simp [h1, h2']) x hx'
  simpa using this

theorem Z2_sub_sig : Z2 a a' b B ⊆ convexHull ℝ ((insert v D : Finset E) : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact h2.hp.a_sig
  · exact h2.hm.a_sig
  · exact h2.hp.bmem
  · exact h2.hp.B_sig hx

omit h2 in
theorem Zp_sub : Zs a b B ⊆ Z2 a a' b B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

omit h2 in
theorem Zm_sub : Zs a' b B ⊆ Z2 a a' b B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

theorem mem_plus [FiniteDimensional ℝ E] {x : E} (hx : x ∈ Z2 a a' b B)
    (h0 : 0 ≤ h2.hp.zc a x) : x ∈ Zs a b B := by
  refine h2.hp.mem_Zs_of_refl h2.refl h2.hm.a_sig ?_ h0
  have : insert a' (insert a (insert b B)) = insert a (insert a' (insert b B)) :=
    Finset.insert_comm _ _ _
  rw [this]
  exact hx

theorem mem_minus [FiniteDimensional ℝ E] {x : E} (hx : x ∈ Z2 a a' b B)
    (h0 : h2.hp.zc a x ≤ 0) : x ∈ Zs a' b B := by
  refine h2.hm.mem_Zs_of_refl h2.refl' h2.hp.a_sig hx ?_
  rw [h2.rel (convexHull_subset_affineSpan _ (h2.Z2_sub_sig hx))]
  linarith

theorem h_nonneg {x : E} (hx : x ∈ Zs a b B) : 0 ≤ h2.hp.zc a x :=
  h2.hp.zc_nonneg (by rw [← Data.Zs_eq]; exact hx)

theorem h_nonpos [FiniteDimensional ℝ E] {x : E} (hx : x ∈ Zs a' b B) : h2.hp.zc a x ≤ 0 := by
  have h1 := h2.hm.zc_nonneg (w := a') (by rw [← Data.Zs_eq]; exact hx)
  rw [h2.rel (convexHull_subset_affineSpan _ (h2.hm.Zs_sub_sig hx))] at h1
  linarith

theorem dec [FiniteDimensional ℝ E] {x : E} (hx : x ∈ Z2 a a' b B) :
    x ∈ Zs a b B ∨ x ∈ Zs a' b B := by
  by_cases h0 : 0 ≤ h2.hp.zc a x
  · exact Or.inl (h2.mem_plus hx h0)
  · exact Or.inr (h2.mem_minus hx (le_of_not_ge h0))

theorem Z2_eq [FiniteDimensional ℝ E] : Z2 a a' b B = Zs a b B ∪ Zs a' b B :=
  Subset.antisymm (fun _ hx => h2.dec hx) (union_subset Zp_sub Zm_sub)

omit h2 in
theorem bot2_sub_Z2 : bot2 a a' B ⊆ Z2 a a' b B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

omit h2 in
theorem botp_sub : bot a B ⊆ bot2 a a' B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

omit h2 in
theorem botm_sub : bot a' B ⊆ bot2 a a' B :=
  convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto)

theorem top2_sub_Z2 : top2 a a' b B ⊆ Z2 a a' b B := by
  rintro x (hx | hx)
  · exact Zp_sub (by rw [Data.Zs_eq]; exact h2.hp.top_sub_Z hx)
  · exact Zm_sub (by rw [Data.Zs_eq]; exact h2.hm.top_sub_Z hx)

theorem bot2_sub_VE : bot2 a a' B ⊆
    convexHull ℝ ((insert v (D.erase d) : Finset E) : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
  rcases hx with rfl | rfl | hx
  · exact h2.hp.amem
  · exact h2.hm.amem
  · exact h2.hp.Bsub x hx

theorem bot_dec [FiniteDimensional ℝ E] {x : E} (hx : x ∈ bot2 a a' B) :
    (x ∈ bot a B ∧ 0 ≤ h2.hp.zc a x) ∨ (x ∈ bot a' B ∧ h2.hp.zc a x ≤ 0) := by
  have hl := h2.hp.lam_VE (h2.bot2_sub_VE hx)
  by_cases h0 : 0 ≤ h2.hp.zc a x
  · exact Or.inl ⟨h2.hp.mem_bot_of_lam (h2.mem_plus (bot2_sub_Z2 hx) h0) hl, h0⟩
  · have h0' := le_of_not_ge h0
    exact Or.inr ⟨h2.hm.mem_bot_of_lam (h2.mem_minus (bot2_sub_Z2 hx) h0') hl, h0'⟩

/-- **(H)** for the two-sided blister. -/
theorem exit2 [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Z2 a a' b B) :
    ∃ t : ℝ, 0 ≤ t ∧ p + t • udir v D ∈ bot2 a a' B ∧
      segment ℝ p (p + t • udir v D) ⊆ Z2 a a' b B ∧
      ∀ t' > t, p + t' • udir v D ∉ convexHull ℝ ((insert v D : Finset E) : Set E) := by
  rcases h2.dec hp with hp' | hp'
  · obtain ⟨h1, h3, h4⟩ := h2.hp.exit hp'
    exact ⟨_, mul_nonneg (by positivity) (h2.hp.lam_nonneg (h2.hp.Zs_sub_sig hp')),
      botp_sub h1, h3.trans Zp_sub, h4⟩
  · obtain ⟨h1, h3, h4⟩ := h2.hm.exit hp'
    exact ⟨_, mul_nonneg (by positivity) (h2.hm.lam_nonneg (h2.hm.Zs_sub_sig hp')),
      botm_sub h1, h3.trans Zm_sub, h4⟩

/-- **(B2)** for the two-sided blister. -/
theorem inter_coneSkel2 [FiniteDimensional ℝ E] :
    Z2 a a' b B ∩ coneSkelSpace C v c = bot2 a a' B := by
  refine Subset.antisymm ?_ fun x hx => ⟨bot2_sub_Z2 hx, ?_⟩
  · rintro x ⟨hxZ, hxC⟩
    rcases h2.dec hxZ with h | h
    · exact botp_sub (h2.hp.inter_coneSkel ▸ ⟨h, hxC⟩)
    · exact botm_sub (h2.hm.inter_coneSkel ▸ ⟨h, hxC⟩)
  · refine ⟨insert v (D.erase d), C.down_closed h2.hp.faceS Data.VE_subset
      (Finset.insert_nonempty _ _), ?_, h2.bot2_sub_VE hx⟩
    rw [Finset.erase_insert (fun h => h2.hp.vD (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem h2.hp.dmem, h2.hp.cardD]
    rfl

/-- **(B3)** for the two-sided blister. -/
theorem inter_TL2 [FiniteDimensional ℝ E] {TL : SimplicialComplex ℝ E}
    (hS : Setting C T TL v c) (hB : B ∈ TL.faces) :
    Z2 a a' b B ∩ TL.space = convexHull ℝ (B : Set E) := by
  refine Subset.antisymm ?_ fun x hx => ⟨Zp_sub (Data.bot_sub_Zs (Data.conv_B_sub_bot hx)),
    TL.convexHull_subset_space hB hx⟩
  rintro x ⟨hxZ, hxL⟩
  rcases h2.dec hxZ with h | h
  · exact h2.hp.inter_TL hS hB ▸ ⟨h, hxL⟩
  · exact h2.hm.inter_TL hS hB ▸ ⟨h, hxL⟩

theorem top2_inter_B : top2 a a' b B ∩ convexHull ℝ (B : Set E) ⊆
    ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) := by
  rintro x ⟨hx | hx, hxB⟩
  · exact h2.hp.top_inter_B ⟨hx, hxB⟩
  · exact h2.hm.top_inter_B ⟨hx, hxB⟩

omit h2 in
theorem convB_erase_sub_top2 {x : E} (hx : x ∈ B) :
    convexHull ℝ ((B.erase x : Finset E) : Set E) ⊆ top2 a a' b B :=
  (Data.convB_erase_sub_top hx).trans subset_union_left

omit h2 in
theorem top2_closed : IsClosed (top2 a a' b B) :=
  Data.top_closed.union Data.top_closed

/-- **(T)** for the two-sided blister: the topmost points in direction `m − v`. -/
theorem topSet2 [FiniteDimensional ℝ E] :
    Cyl.topSet (Z2 a a' b B) (finsetCentroid D - v) = top2 a a' b B := by
  ext x
  constructor
  · rintro ⟨hxZ, hmax⟩
    rcases h2.dec hxZ with h | h
    · exact Or.inl (h2.hp.top_of_max rfl h fun t ht hm => hmax t ht (Zp_sub hm))
    · exact Or.inr (h2.hm.top_of_max rfl h fun t ht hm => hmax t ht (Zm_sub hm))
  · intro hx
    refine ⟨h2.top2_sub_Z2 hx, fun t ht hmem => ?_⟩
    rcases hx with hx | hx
    · have hxZ : x ∈ Zs a b B := by rw [Data.Zs_eq]; exact h2.hp.top_sub_Z hx
      have h0 : 0 ≤ h2.hp.zc a (x + t • (finsetCentroid D - v)) := by
        rw [h2.hp.zc_a_dir rfl]
        exact h2.h_nonneg hxZ
      exact h2.hp.not_up rfl hx ht (h2.mem_plus hmem h0)
    · have hxZ : x ∈ Zs a' b B := by rw [Data.Zs_eq]; exact h2.hm.top_sub_Z hx
      have h0 : h2.hp.zc a (x + t • (finsetCentroid D - v)) ≤ 0 := by
        rw [h2.hp.zc_a_dir rfl]
        exact h2.h_nonpos hxZ
      exact h2.hm.not_up rfl hx ht (h2.mem_minus hmem h0)


theorem h_udir [FiniteDimensional ℝ E] (x : E) (t : ℝ) :
    h2.hp.zc a (x + t • udir v D) = h2.hp.zc a x := by
  have := h2.hp.zc_a_dir rfl x (-t)
  rwa [show x + (-t) • (finsetCentroid D - v) = x + t • udir v D by rw [udir]; module] at this

/-- **(F)** for the two-sided blister. -/
theorem fibre2 [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Z2 a a' b B) {t : ℝ} (ht : 0 < t)
    (hpt : p + t • udir v D ∈ Z2 a a' b B) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t) :
    ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ ((insert v D : Finset E) : Set E), ‖w‖ < ε →
      p + r • udir v D + w ∈ Z2 a a' b B := by
  have hht := h2.h_udir p t
  have hhr := h2.h_udir p r
  have hmZ : ∀ {S : Set E}, Convex ℝ S → p ∈ S → p + t • udir v D ∈ S →
      p + r • udir v D ∈ S := by
    intro S hS h1 h1'
    have e : p + r • udir v D = p + (r / t) • ((p + t • udir v D) - p) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
    rw [e]
    exact hS.add_smul_sub_mem h1 h1' ⟨div_nonneg hr.1.le ht.le, (div_le_one ht).2 hr.2.le⟩
  rcases lt_trichotomy (h2.hp.zc a p) 0 with hneg | hzero | hpos
  · have hp' := h2.mem_minus hp hneg.le
    have hpt' := h2.mem_minus hpt (by rw [hht]; exact hneg.le)
    have hmS := h2.hm.Zs_sub_sig (hmZ (convex_convexHull ℝ _) hp' hpt')
    have hm' : 0 < h2.hm.zc a' (p + r • udir v D) := by
      rw [h2.rel (convexHull_subset_affineSpan _ hmS), hhr]
      linarith
    obtain ⟨ε, hε, hn⟩ := h2.hm.fibre_of_pos hp' ht hpt' hr hm'
    exact ⟨ε, hε, fun w hw hwε => Zm_sub (hn w hw hwε)⟩
  · have hp1 := h2.mem_plus hp hzero.ge
    have hpt1 := h2.mem_plus hpt (by rw [hht]; exact hzero.ge)
    have hp2 := h2.mem_minus hp hzero.le
    have hpt2 := h2.mem_minus hpt (by rw [hht]; exact hzero.le)
    have hm1 : p + r • udir v D ∈ convexHull ℝ ((insert b (insert a B) : Finset E) : Set E) := by
      rw [← Data.Zs_eq]
      exact hmZ (convex_convexHull ℝ _) hp1 hpt1
    have hm2 : p + r • udir v D ∈ convexHull ℝ ((insert b (insert a' B) : Finset E) : Set E) := by
      rw [← Data.Zs_eq]
      exact hmZ (convex_convexHull ℝ _) hp2 hpt2
    obtain ⟨ε₁, hε₁, hn₁⟩ := h2.hp.nhd_coords (convexHull_subset_affineSpan _ hm1)
    obtain ⟨ε₂, hε₂, hn₂⟩ := h2.hm.nhd_coords (convexHull_subset_affineSpan _ hm2)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw hwε => ?_⟩
    obtain ⟨haff₁, hpos₁⟩ := hn₁ w hw (hwε.trans_le (min_le_left _ _))
    obtain ⟨haff₂, hpos₂⟩ := hn₂ w hw (hwε.trans_le (min_le_right _ _))
    by_cases hq : 0 ≤ h2.hp.zc a (p + r • udir v D + w)
    · refine Zp_sub ?_
      rw [Data.Zs_eq]
      refine (mem_convexHull_iff_simplexCoord h2.hp.indepZ).2 ⟨haff₁, fun y => ?_⟩
      by_cases hya : (y : E) = a
      · have hyZ : a ∈ insert b (insert a B) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
        have hy : y = ⟨a, hyZ⟩ := Subtype.ext hya
        rw [hy, ← h2.hp.zc_of_mem hyZ]
        exact hq
      · exact (hpos₁ y (h2.hp.coord_pos_seg hp1 hpt1 hr y (Or.inl hya))).le
    · push Not at hq
      refine Zm_sub ?_
      rw [Data.Zs_eq]
      refine (mem_convexHull_iff_simplexCoord h2.hm.indepZ).2 ⟨haff₂, fun y => ?_⟩
      by_cases hya : (y : E) = a'
      · have hyZ : a' ∈ insert b (insert a' B) :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self a' B)
        have hy : y = ⟨a', hyZ⟩ := Subtype.ext hya
        rw [hy, ← h2.hm.zc_of_mem hyZ, h2.rel (by rw [← h2.hm.affZ]; exact haff₂)]
        linarith
      · exact (hpos₂ y (h2.hm.coord_pos_seg hp2 hpt2 hr y (Or.inl hya))).le
  · have hp' := h2.mem_plus hp hpos.le
    have hpt' := h2.mem_plus hpt (by rw [hht]; exact hpos.le)
    obtain ⟨ε, hε, hn⟩ := h2.hp.fibre_of_pos hp' ht hpt' hr (by rw [hhr]; exact hpos)
    exact ⟨ε, hε, fun w hw hwε => Zp_sub (hn w hw hwε)⟩

/-! #### The raising map of the two-sided blister -/

/-- The raising map: `e₊` where the `a`-coordinate is nonnegative, `e₋` elsewhere. -/
def raise2 (x : E) : E := if 0 ≤ h2.hp.zc a x then h2.hp.raise x else h2.hm.raise x

theorem raise_agree {x : E} (hx : x ∈ convexHull ℝ (B : Set E)) :
    h2.hp.raise x = h2.hm.raise x := by
  have hBind : AffineIndependent ℝ ((↑) : B → E) :=
    T.indep (T.down_closed h2.hp.sface h2.hp.Bs h2.hp.Bne)
  have hzw : ∀ w ∈ B, h2.hp.zc w x = h2.hm.zc w x := by
    intro w hw
    have := affine_eq_of_vertices hBind (h2.hp.zc w).toAffineMap (h2.hm.zc w).toAffineMap
      (fun z hz => by
        simp only [ContinuousAffineMap.coe_toAffineMap,
          h2.hp.zc_vertex (Data.mem_Z_of_B hw) (Data.mem_Z_of_B hz),
          h2.hm.zc_vertex (Data.mem_Z_of_B hw) (Data.mem_Z_of_B hz)])
      x (convexHull_subset_affineSpan _ hx)
    simpa using this
  have hmu : h2.hp.mu x = h2.hm.mu x := Finset.inf'_congr _ rfl hzw
  simp only [Data.raise, hmu]

theorem h_raise_p (x : E) : h2.hp.zc a (h2.hp.raise x) = h2.hp.zc a x := by
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have hab : a ≠ b := fun h => h2.hp.b_notin (h ▸ Finset.mem_insert_self a B)
  rw [Data.raise, cAff_add_smul_sub, h2.hp.zc_vertex haZ (Finset.mem_insert_self _ _),
    h2.hp.zc_centroid haZ]
  simp [hab, h2.hp.a_notin]

theorem h_raise_m (x : E) : h2.hp.zc a (h2.hm.raise x) = h2.hp.zc a x := by
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have hab : a ≠ b := fun h => h2.hp.b_notin (h ▸ Finset.mem_insert_self a B)
  rw [Data.raise, cAff_add_smul_sub, h2.hp.zc_vertex haZ (Finset.mem_insert_self _ _),
    h2.hp.zc_centroid haZ]
  simp [hab, h2.hp.a_notin]

theorem h_raise2 (x : E) : h2.hp.zc a (h2.raise2 x) = h2.hp.zc a x := by
  unfold raise2
  split_ifs
  · exact h2.h_raise_p x
  · exact h2.h_raise_m x

theorem zero_convB [FiniteDimensional ℝ E] {x : E} (hx : x ∈ bot2 a a' B)
    (h0 : h2.hp.zc a x = 0) : x ∈ convexHull ℝ (B : Set E) := by
  rcases h2.bot_dec hx with ⟨hb, -⟩ | ⟨hb, -⟩
  · exact h2.hp.mem_convB_of_za hb h0
  · refine h2.hm.mem_convB_of_za hb ?_
    rw [h2.rel (convexHull_subset_affineSpan _ (h2.Z2_sub_sig (bot2_sub_Z2 hx))), h0, neg_zero]

theorem bot_plus [FiniteDimensional ℝ E] {x : E} (hx : x ∈ bot2 a a' B)
    (h0 : 0 ≤ h2.hp.zc a x) : x ∈ bot a B := by
  rcases h2.bot_dec hx with ⟨hb, -⟩ | ⟨-, h1⟩
  · exact hb
  · exact Data.conv_B_sub_bot (h2.zero_convB hx (le_antisymm h1 h0))

theorem bot_minus [FiniteDimensional ℝ E] {x : E} (hx : x ∈ bot2 a a' B)
    (h0 : h2.hp.zc a x ≤ 0) : x ∈ bot a' B := by
  rcases h2.bot_dec hx with ⟨-, h1⟩ | ⟨hb, -⟩
  · exact Data.conv_B_sub_bot (h2.zero_convB hx (le_antisymm h0 h1))
  · exact hb

theorem raise2_injOn [FiniteDimensional ℝ E] : InjOn h2.raise2 (bot2 a a' B) := by
  intro x hx x' hx' he
  have hh : h2.hp.zc a x = h2.hp.zc a x' := by
    rw [← h2.h_raise2 x, ← h2.h_raise2 x', he]
  by_cases h0 : 0 ≤ h2.hp.zc a x
  · have h0' : 0 ≤ h2.hp.zc a x' := hh ▸ h0
    simp only [raise2, h0, h0', ↓reduceIte] at he
    exact h2.hp.raise_injOn (h2.bot_plus hx h0) (h2.bot_plus hx' h0') he
  · have h0' : ¬0 ≤ h2.hp.zc a x' := hh ▸ h0
    simp only [raise2, h0, h0', ↓reduceIte] at he
    exact h2.hm.raise_injOn (h2.bot_minus hx (le_of_not_ge h0))
      (h2.bot_minus hx' (le_of_not_ge h0')) he

theorem raise2_image [FiniteDimensional ℝ E] : h2.raise2 '' bot2 a a' B = top2 a a' b B := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
  · by_cases h0 : 0 ≤ h2.hp.zc a x
    · simp only [mem_preimage, raise2, h0, ↓reduceIte]
      exact Or.inl (h2.hp.raise_mem_top (h2.bot_plus hx h0))
    · simp only [mem_preimage, raise2, h0, ↓reduceIte]
      exact Or.inr (h2.hm.raise_mem_top (h2.bot_minus hx (le_of_not_ge h0)))
  · rcases hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := h2.hp.top_sub_image hy
      have h0 : 0 ≤ h2.hp.zc a x := h2.h_nonneg (Data.bot_sub_Zs hx)
      exact ⟨x, botp_sub hx, by simp only [raise2, h0, ↓reduceIte]⟩
    · obtain ⟨x, hx, rfl⟩ := h2.hm.top_sub_image hy
      have h0 : h2.hp.zc a x ≤ 0 := h2.h_nonpos (Data.bot_sub_Zs hx)
      refine ⟨x, botm_sub hx, ?_⟩
      by_cases h1 : 0 ≤ h2.hp.zc a x
      · simp only [raise2, h1, ↓reduceIte]
        exact h2.raise_agree (h2.zero_convB (botm_sub hx) (le_antisymm h0 h1))
      · simp only [raise2, h1, ↓reduceIte]

theorem raise2_fix [FiniteDimensional ℝ E] {x : E} (hx : x ∈ bot2 a a' B ∩ top2 a a' b B) :
    h2.raise2 x = x := by
  obtain ⟨hxb, hxt⟩ := hx
  by_cases h0 : 0 ≤ h2.hp.zc a x
  · simp only [raise2, h0, ↓reduceIte]
    have hxb' := h2.bot_plus hxb h0
    rcases hxt with hxt | hxt
    · exact h2.hp.raise_fix ⟨hxb', hxt⟩
    · have hxZ : x ∈ Zs a' b B := by rw [Data.Zs_eq]; exact h2.hm.top_sub_Z hxt
      have hx0 := le_antisymm (h2.h_nonpos hxZ) h0
      have hxB := h2.zero_convB hxb hx0
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (h2.hm.top_inter_B ⟨hxt, hxB⟩)
      exact h2.hp.raise_fix ⟨hxb', Data.convB_erase_sub_top hw hxw⟩
  · simp only [raise2, h0, ↓reduceIte]
    have hxb' := h2.bot_minus hxb (le_of_not_ge h0)
    rcases hxt with hxt | hxt
    · have hxZ : x ∈ Zs a b B := by rw [Data.Zs_eq]; exact h2.hp.top_sub_Z hxt
      exact absurd (h2.h_nonneg hxZ) h0
    · exact h2.hm.raise_fix ⟨hxb', hxt⟩

theorem raise2_isPLOn [FiniteDimensional ℝ E] : TauCeti.IsPLOn h2.raise2 (bot2 a a' B) := by
  have hge : TauCeti.IsConvexPolyhedron {x : E | 0 ≤ h2.hp.zc a x} :=
    TauCeti.isConvexPolyhedron_iff.2 ⟨1, fun _ => -h2.hp.zc a, by ext; simp⟩
  have hle : TauCeti.IsConvexPolyhedron {x : E | h2.hp.zc a x ≤ 0} :=
    TauCeti.isConvexPolyhedron_iff.2 ⟨1, fun _ => h2.hp.zc a, by ext; simp⟩
  refine (TauCeti.isPiecewiseAffineOn_of_finite
    (C := Sum.elim (fun w : B => B.infCell h2.hp.zc w ∩ {x | 0 ≤ h2.hp.zc a x})
      (fun w : B => B.infCell h2.hm.zc w ∩ {x | h2.hp.zc a x ≤ 0}))
    (A := Sum.elim (fun w : B => h2.hp.raiseAff w) (fun w : B => h2.hm.raiseAff w))
    (by
      rintro (w | w)
      · exact (B.isConvexPolyhedron_infCell h2.hp.zc w).inter hge
      · exact (B.isConvexPolyhedron_infCell h2.hm.zc w).inter hle) ?_ ?_).isPLOn
  · intro x _
    by_cases h0 : 0 ≤ h2.hp.zc a x
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (B.subset_iUnion_infCell h2.hp.Bne h2.hp.zc (mem_univ x))
      exact mem_iUnion.2 ⟨Sum.inl i, hi, h0⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (B.subset_iUnion_infCell h2.hm.Bne h2.hm.zc (mem_univ x))
      exact mem_iUnion.2 ⟨Sum.inr i, hi, le_of_not_ge h0⟩
  · rintro (w | w) x ⟨hxV, hxC, hxh⟩
    · simp only [Sum.elim_inl, raise2, show 0 ≤ h2.hp.zc a x from hxh, ↓reduceIte]
      exact h2.hp.raise_eq_raiseAff hxC
    · simp only [Sum.elim_inr]
      by_cases h0 : 0 ≤ h2.hp.zc a x
      · simp only [raise2, h0, ↓reduceIte]
        rw [h2.raise_agree (h2.zero_convB hxV (le_antisymm hxh h0))]
        exact h2.hm.raise_eq_raiseAff hxC
      · simp only [raise2, h0, ↓reduceIte]
        exact h2.hm.raise_eq_raiseAff hxC

theorem exists_Tb2 [FiniteDimensional ℝ E] : ∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧
    Tb.space = bot2 a a' B ∧
    ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn h2.raise2 A (convexHull ℝ (s : Set E)) := by
  obtain ⟨K, ⟨hKf, hK⟩, -, haff⟩ := IsCompactPolyhedron.exists_triangulation
    (isCompactPolyhedron_convexHull_finset (insert a (insert a' B))) (ι := Empty)
    (Y := Empty.elim) (fun i => i.elim) (fun i => i.elim)
    (M := Unit) (f := fun _ => h2.raise2) (fun _ => h2.raise2_isPLOn)
  refine ⟨K, hKf, hK, fun s hs => ?_⟩
  obtain ⟨A, hA⟩ := haff s hs ()
  exact ⟨A.toAffineMap, hA⟩

/-- **(Fr2)** for the two-sided blister. -/
theorem fr2_two [FiniteDimensional ℝ E] {TL : SimplicialComplex ℝ E} (hS : Setting C T TL v c)
    (hvB : v ∉ affineSpan ℝ (B : Set E)) {x : E} (hx : x ∈ bot2 a a' B \ top2 a a' b B) :
    ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ bot2 a a' B := by
  obtain ⟨hxb, hxt⟩ := hx
  have hxS := h2.Z2_sub_sig (bot2_sub_Z2 hxb)
  have hE : ∀ e (he : e ∈ D.erase d), 0 < simplexCoord (C.indep h2.hp.faceS)
      ⟨e, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase he)⟩ x := by
    by_cases h0 : 0 ≤ h2.hp.zc a x
    · have hb := h2.bot_plus hxb h0
      exact fun e he => h2.hp.E_pos hvB hb (h2.hp.pos_of_not_top hb fun h => hxt (Or.inl h)) he
    · have hb := h2.bot_minus hxb (le_of_not_ge h0)
      exact fun e he => h2.hm.E_pos hvB hb (h2.hm.pos_of_not_top hb fun h => hxt (Or.inr h)) he
  obtain ⟨ε₁, hε₁, h1⟩ := near_VE hS h2.hp.vD h2.hp.cardD h2.hp.faceS h2.hp.dmem hxS hE
  obtain ⟨ε₂, hε₂, hn₂⟩ := h2.hp.nhd_zc hxS
  obtain ⟨ε₃, hε₃, hn₃⟩ := h2.hm.nhd_zc hxS
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun y ⟨hyb, hyC⟩ => ?_⟩
  have hyVE := h1 y ⟨Metric.ball_subset_ball (min_le_left _ _) hyb, hyC⟩
  have hyS := Data.VE_sub_sig hyVE
  have hy2 := hn₂ y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hyb) hyS
  have hy3 := hn₃ y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyb) hyS
  have haZ : a ∈ insert b (insert a B) := Finset.mem_insert_of_mem (Finset.mem_insert_self a B)
  have ha'Z : a' ∈ insert b (insert a' B) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self a' B)
  have hrel : ∀ z ∈ convexHull ℝ ((insert v D : Finset E) : Set E),
      h2.hm.zc a' z = -h2.hp.zc a z := fun z hz => h2.rel (convexHull_subset_affineSpan _ hz)
  -- the `+` side
  have hplus : 0 < h2.hp.mu x → 0 ≤ h2.hp.zc a y → y ∈ bot2 a a' B := fun hmu hya =>
    botp_sub (h2.hp.mem_bot_of_VE hyVE hya fun w hw =>
      (hy2 w (Data.mem_Z_of_B hw) (hmu.trans_le (h2.hp.mu_le hw))).le)
  have hminus : 0 < h2.hm.mu x → 0 ≤ -h2.hp.zc a y → y ∈ bot2 a a' B := fun hmu hya =>
    botm_sub (h2.hm.mem_bot_of_VE hyVE (by rw [hrel y hyS]; exact hya) fun w hw =>
      (hy3 w (Data.mem_Z_of_B hw) (hmu.trans_le (h2.hm.mu_le hw))).le)
  rcases lt_trichotomy (h2.hp.zc a x) 0 with hneg | hzero | hpos
  · have hb := h2.bot_minus hxb hneg.le
    have hmu := h2.hm.pos_of_not_top hb fun h => hxt (Or.inr h)
    refine hminus hmu ?_
    have := hy3 a' ha'Z (by rw [hrel x hxS]; linarith)
    rw [hrel y hyS] at this
    exact this.le
  · have hbp := h2.bot_plus hxb hzero.ge
    have hbm := h2.bot_minus hxb hzero.le
    have hmup := h2.hp.pos_of_not_top hbp fun h => hxt (Or.inl h)
    have hmum := h2.hm.pos_of_not_top hbm fun h => hxt (Or.inr h)
    by_cases hy0 : 0 ≤ h2.hp.zc a y
    · exact hplus hmup hy0
    · exact hminus hmum (by linarith)
  · have hb := h2.bot_plus hxb hpos.le
    have hmu := h2.hp.pos_of_not_top hb fun h => hxt (Or.inl h)
    exact hplus hmu (hy2 a haZ hpos).le

end Data2

/-! ### The theorem -/

/-- The clauses of `BlisterStmt` for one top simplex `B` except (B1), together with the
half-blisters covering `Z`, through which (B1) is proved. -/
def BlisterAt (C T TL : SimplicialComplex ℝ E) (v : E) (c : ℕ) (δ : ℝ) (B D : Finset E)
    (Z bot top : Set E) (e : E → E) : Prop :=
  (v ∉ D ∧ D.card = c + 1 ∧ insert v D ∈ C.faces ∧ Z ⊆ convexHull ℝ (insert v D : Set E)) ∧
  (∃ W : Finset E, (W : Set E) ⊆ ball (finsetCentroid B) δ ∧
    Z = convexHull ℝ ((B : Set E) ∪ (W : Set E))) ∧
  convexHull ℝ (B : Set E) ⊆ bot ∧ bot ⊆ Z ∧ top ⊆ Z ∧
  top ∩ convexHull ℝ (B : Set E) ⊆ ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ∧
  (∀ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ⊆ top) ∧
  (∀ x ∈ bot \ top, ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ bot) ∧
  (∀ p ∈ Z, ∃ s : ℝ, 0 ≤ s ∧ p + s • (v - finsetCentroid D) ∈ bot ∧
    segment ℝ p (p + s • (v - finsetCentroid D)) ⊆ Z ∧
    ∀ t > s, p + t • (v - finsetCentroid D) ∉ convexHull ℝ (insert v D : Set E)) ∧
  (∀ p ∈ Z, ∀ t : ℝ, 0 < t → p + t • (v - finsetCentroid D) ∈ Z →
    ∀ s ∈ Ioo (0 : ℝ) t, ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ (insert v D : Set E),
      ‖w‖ < ε → p + s • (v - finsetCentroid D) + w ∈ Z) ∧
  (∃ u' ∈ vectorSpan ℝ (insert v D : Set E), u' ≠ 0 ∧ Cyl.topSet Z u' = top) ∧ IsClosed top ∧
  Z ∩ coneSkelSpace C v c = bot ∧ Z ∩ TL.space = convexHull ℝ (B : Set E) ∧
  (∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧ Tb.space = bot ∧
    ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn e A (convexHull ℝ (s : Set E))) ∧
  InjOn e bot ∧ e '' bot = top ∧ (∀ x ∈ bot ∩ top, e x = x) ∧
  (∀ x ∈ Z, ∃ (d a b : E) (s : Finset E) (θ : ℝ), Data C T v c δ B D d a b s θ ∧ x ∈ Zs a b B)

theorem centroid_ne {C T : SimplicialComplex ℝ E} {v : E} {c : ℕ} {δ : ℝ} {B D : Finset E}
    {d a b : E} {s : Finset E} {θ : ℝ} (hd : Data C T v c δ B D d a b s θ) :
    finsetCentroid D - v ≠ 0 := by
  intro h
  have := hd.lam_m
  rw [sub_eq_zero.1 h, hd.lam_v] at this
  have : (0 : ℝ) < 1 / (c + 1) := by positivity
  linarith

theorem centroid_dir [FiniteDimensional ℝ E] {C T : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    {δ : ℝ} {B D : Finset E} {d a b : E} {s : Finset E} {θ : ℝ}
    (hd : Data C T v c δ B D d a b s θ) :
    finsetCentroid D - v ∈ vectorSpan ℝ (insert v D : Set E) := by
  rw [← Finset.coe_insert, ← direction_affineSpan, ← hd.affZ]
  exact AffineSubspace.vsub_mem_direction hd.mA hd.vA

/-- **One blister**: case 2 (two-sided) when `B̂` has positive `v`-coordinate, case 1 otherwise. -/
theorem exists_blister [FiniteDimensional ℝ E] {C T TL : SimplicialComplex ℝ E} {v : E} {c : ℕ}
    (hS : Setting C T TL v c) {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (hB : B ∈ TL.faces)
    (hBc : B.card = c) : ∃ D Z bot top e, BlisterAt C T TL v c δ B D Z bot top e := by
  have hvB := not_mem_affineSpan hS.fin hS.vL hB
  obtain ⟨D, d, hvD, hDc, hDC, hdD, hBVE⟩ := exists_face hS hB
  by_cases hκ : 0 < simplexCoord (C.indep hDC) ⟨v, Finset.mem_insert_self v D⟩
    (finsetCentroid B)
  · obtain ⟨a, a', b, s, s', hp, hm, hrefl⟩ :=
      exists_data2 hS hδ hB hBc hvD hDc hDC hdD hBVE hκ
    have h2 : Data2 C T v c δ B D d a a' b s s' := ⟨hp, hm, hrefl⟩
    refine ⟨D, Z2 a a' b B, bot2 a a' B, top2 a a' b B, h2.raise2,
      ⟨hvD, hDc, hDC, by simpa only [Finset.coe_insert] using h2.Z2_sub_sig⟩,
      ⟨{a, a', b}, ?_, ?_⟩, fun x hx => Data2.botp_sub (Data.conv_B_sub_bot hx),
      Data2.bot2_sub_Z2, h2.top2_sub_Z2, h2.top2_inter_B,
      fun x hx => Data2.convB_erase_sub_top2 hx, fun x hx => h2.fr2_two hS hvB hx, ?_, ?_,
      ⟨finsetCentroid D - v, centroid_dir hp, centroid_ne hp, h2.topSet2⟩, Data2.top2_closed,
      h2.inter_coneSkel2, h2.inter_TL2 hS hB, h2.exists_Tb2, h2.raise2_injOn, h2.raise2_image,
      fun x hx => h2.raise2_fix hx, fun x hx => ?_⟩
    · intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rw [Metric.mem_ball, dist_eq_norm]
      rcases hy with rfl | rfl | rfl
      · exact hp.aclose
      · exact hm.aclose
      · exact hp.bclose
    · rw [Z2]
      congr 1
      ext y
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe, Set.mem_singleton_iff]
      tauto
    · intro p hp'
      obtain ⟨t, ht, h1, h3, h4⟩ := h2.exit2 hp'
      exact ⟨t, ht, h1, h3, fun t' ht' => by simpa only [Finset.coe_insert, udir] using h4 t' ht'⟩
    · intro p hp' t ht hpt r hr
      simpa only [Finset.coe_insert, udir] using h2.fibre2 hp' ht hpt hr
    · rcases h2.dec hx with h | h
      · exact ⟨d, a, b, s, 0, hp, h⟩
      · exact ⟨d, a', b, s', 0, hm, h⟩
  · have hv0 : simplexCoord (C.indep hDC) ⟨v, Finset.mem_insert_self v D⟩
        (finsetCentroid B) = 0 :=
      le_antisymm (not_lt.1 hκ) (simplexCoord_nonneg _ (Data.VE_sub_sig
        ((convexHull_min (fun x hx => hBVE x hx) (convex_convexHull ℝ _))
          (finsetCentroid_mem_convexHull (TL.nonempty_of_mem_faces hB)))) _)
    obtain ⟨a, b, s, h⟩ := exists_data hS hδ hB hBc hvD hDc hDC hdD hBVE
    refine ⟨D, Zs a b B, bot a B, top a b B, h.raise,
      ⟨hvD, hDc, hDC, by simpa only [Finset.coe_insert] using h.Zs_sub_sig⟩,
      ⟨{a, b}, ?_, ?_⟩, Data.conv_B_sub_bot, Data.bot_sub_Zs, ?_, h.top_inter_B,
      fun x hx => Data.convB_erase_sub_top hx, fun x hx => h.fr2_one hS hvB hv0 hx, ?_, ?_,
      ⟨a - finsetCentroid B, by simpa only [Finset.coe_insert] using h.tdir_mem, h.tdir_ne,
        h.topSet_eq⟩, Data.top_closed, h.inter_coneSkel, h.inter_TL hS hB, h.exists_Tb,
      h.raise_injOn, h.raise_image, fun x hx => h.raise_fix hx,
      fun x hx => ⟨d, a, b, s, 1 / 2, h, hx⟩⟩
    · intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rw [Metric.mem_ball, dist_eq_norm]
      rcases hy with rfl | rfl
      · exact h.aclose
      · exact h.bclose
    · rw [Zs]
      congr 1
      ext y
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_union,
        Finset.mem_coe, Set.mem_singleton_iff]
      tauto
    · rw [Data.Zs_eq]
      exact h.top_sub_Z
    · intro p hp
      obtain ⟨h1, h3, h4⟩ := h.exit hp
      refine ⟨((c : ℝ) + 1) * h.lam p, mul_nonneg (by positivity)
        (h.lam_nonneg (h.Zs_sub_sig hp)), h1, h3, fun t ht => ?_⟩
      simpa only [Finset.coe_insert, udir] using h4 t ht
    · intro p hp t ht hpt r hr
      simpa only [Finset.coe_insert, udir] using h.fibre (by norm_num) hp ht hpt hr

open Classical in
/-- **Hanging blisters.** -/
theorem blister : BlisterStmt := by
  intro E _ _ _ _ C v c hC T TL hTf hTL hTsp hTC hTLc hvL hfin δ hδ
  have hS : Setting C T TL v c := ⟨hC, hTf, hTL, hTsp, hTC, hTLc, hvL, hfin⟩
  have hex : ∀ B : Finset E, ∃ (D : Finset E) (Z bot top : Set E) (e : E → E),
      B ∈ TL.faces ∧ B.card = c → BlisterAt C T TL v c δ B D Z bot top e := by
    intro B
    by_cases h : B ∈ TL.faces ∧ B.card = c
    · obtain ⟨D, Z, bot, top, e, hb⟩ := exists_blister hS hδ h.1 h.2
      exact ⟨D, Z, bot, top, e, fun _ => hb⟩
    · exact ⟨∅, ∅, ∅, ∅, id, fun h' => absurd h' h⟩
  choose D Z bot top e hb using hex
  refine ⟨D, Z, bot, top, e, fun B hB hBc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    hhalf⟩ := hb B ⟨hB, hBc⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h13, h14, h15, h16, h17, h18⟩
  rintro B' hB' hB'c hne x ⟨hx, hx'⟩
  obtain ⟨d, a, b, s, θ, hd, hxZ⟩ := hhalf x hx
  obtain ⟨d', a', b', s', θ', hd', hxZ'⟩ := (hb B' ⟨hB', hB'c⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    x hx'
  exact inter_Zs hd hd' (Ne.symm hne) ⟨hxZ, hxZ'⟩

end BlisterProof

/-- **Hanging blisters** (`TopComb.BlisterStmt`). -/
theorem blisterStmt : BlisterStmt := BlisterProof.blister

end TopComb
