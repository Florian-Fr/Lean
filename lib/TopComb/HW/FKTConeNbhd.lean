module

public import TopComb.HW.FKTScaffold

@[expose] public section

/-!
# Step B of Weber's theorem: the conical neighbourhood at a vertex (W1 for `r = 0`)

Weber's proof of Prop. 7 ([We67, §6]) starts
from a neighbourhood `N` of the image of the common face `σ^r`, whose preimage in `σ^p` is the cone
`B₁^p` from the barycentre. For a common vertex (`r = 0`, the first stage) the
neighbourhood is a small cube around `f(v)`, and the cone structure comes from the affine
structure of `f` on the simplices through `v`:

* `exists_cone_nbhd_vertex`: let `f` be affine on the simplices of a finite complex `L`, `X ⊆ |L|`
  a closed union of closed simplices containing the vertex `v`, and `v` the only point of `X`
  mapped to `f(v)`. Then for some `ε > 0`, every `x ∈ X` with `‖f x - f v‖ ≤ ε` lies in a simplex
  `s ∋ v` with `conv s ⊆ X`; `f` is radial on the segment `[v, x]`; and if `x ≠ v`, then `x` lies
  on a segment from `v` to a point `y ∈ conv s` with `‖f y - f v‖ = ε`. So the part of `X` mapped
  into the closed `ε`-cube around `f(v)` is the cone from `v` over the part mapped to its boundary.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb.HW

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The point of a simplex `s ∋ v` on the ray from `v` through `x ∈ conv s`, `x ≠ v`, where it
leaves `conv s`: it lies in the opposite face `conv (s.erase v)`. -/
theorem exists_exit_point [DecidableEq E] {s : Finset E} {v x : E} (hv : v ∈ s)
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxv : x ≠ v) :
    ∃ l : ℝ, 1 ≤ l ∧ AffineMap.lineMap v x l ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
  obtain ⟨a, ha0, has, ha1, rfl⟩ := exists_weights hx
  have hrest : ∑ e ∈ s.erase v, a e = 1 - a v := by
    rw [← ha1, ← Finset.add_sum_erase s a hv]; ring
  have hav : a v < 1 := by
    by_contra h
    have h1 : a v = 1 := le_antisymm (by
      have := Finset.single_le_sum (fun e _ => ha0 e) hv; rw [ha1] at this; exact this) (not_lt.1 h)
    have hz : ∀ e ∈ s.erase v, a e = 0 := by
      have h0 : ∑ e ∈ s.erase v, a e = 0 := by rw [hrest, h1, sub_self]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => ha0 e).1 h0
    apply hxv
    rw [← Finset.add_sum_erase s _ hv, h1, one_smul,
      Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul], add_zero]
  set l := 1 / (1 - a v) with hl
  have hpos : 0 < 1 - a v := by linarith
  refine ⟨l, ?_, ?_⟩
  · rw [hl, le_div_iff₀ hpos]; linarith [ha0 v]
  · rw [Finset.mem_convexHull']
    refine ⟨fun e => l * a e, fun e _ => mul_nonneg (by positivity) (ha0 e), ?_, ?_⟩
    · rw [← Finset.mul_sum, hrest, hl]; field_simp
    · rw [AffineMap.lineMap_apply_module']
      have hxv' : ∑ e ∈ s, a e • e - v = ∑ e ∈ s.erase v, a e • (e - v) := by
        rw [← Finset.add_sum_erase s _ hv]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrest]
        rw [sub_smul, one_smul]; abel
      rw [hxv', Finset.smul_sum]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      rw [← Finset.mul_sum, hrest, hl, div_mul_cancel₀ _ hpos.ne', one_smul]
      abel

/-- **W1 at a vertex.** The part of `X` mapped near `f(v)` is a cone from `v`. -/
theorem exists_cone_nbhd_vertex {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {X : Set E} (hX : PLGen.IsSubOf L X)
    (hXL : X ⊆ L.space) (hXc : IsClosed X) {v : E} (hv : v ∈ L.vertices)
    (hinj : ∀ x ∈ X, f x = f v → x = v) :
    ∃ ε > 0, ∀ x ∈ X, ‖f x - f v‖ ≤ ε →
      ∃ s ∈ L.faces, v ∈ s ∧ x ∈ convexHull ℝ (s : Set E) ∧ convexHull ℝ (s : Set E) ⊆ X ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap v x t) = AffineMap.lineMap (f v) (f x) t) ∧
        (x ≠ v → ∃ y ∈ convexHull ℝ (s : Set E), ‖f y - f v‖ = ε ∧
          ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap v y t) := by
  classical
  -- the simplices not containing `v`
  set Far : Set E := X ∩ ⋃ s ∈ {s | s ∈ L.faces ∧ v ∉ s}, convexHull ℝ (s : Set E) with hFar
  have hFarc : IsCompact Far := by
    refine IsCompact.inter_left ?_ hXc
    exact (hL.subset fun s (hs : s ∈ {s | s ∈ L.faces ∧ v ∉ s}) => hs.1).isCompact_biUnion
      fun s _ => Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.finite_toSet
  have hfc : ContinuousOn f L.space := hf.continuousOn hL
  have hFarL : Far ⊆ L.space := fun x hx => hXL hx.1
  have hvFar : ∀ y ∈ Far, f y ≠ f v := by
    rintro y ⟨hyX, hy⟩ hfy
    obtain ⟨s, ⟨hs, hvs⟩, hys⟩ := mem_iUnion₂.1 hy
    rw [hinj y hyX hfy] at hys
    exact hvs ((L.vertex_mem_convexHull_iff hv hs).1 hys)
  -- a margin `ε`
  obtain ⟨ε, hε, hεFar⟩ : ∃ ε > 0, ∀ y ∈ Far, ε < ‖f y - f v‖ := by
    rcases Far.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by simp [h] at hy⟩
    · have hgc : ContinuousOn (fun y => ‖f y - f v‖) Far :=
        ((hfc.mono hFarL).sub continuousOn_const).norm
      obtain ⟨y₀, hy₀, hmin⟩ := hFarc.exists_isMinOn h hgc
      have hpos : 0 < ‖f y₀ - f v‖ := norm_pos_iff.2 (sub_ne_zero.2 (hvFar y₀ hy₀))
      exact ⟨‖f y₀ - f v‖ / 2, by positivity, fun y hy =>
        lt_of_lt_of_le (half_lt_self hpos) (hmin hy)⟩
  refine ⟨ε, hε, fun x hxX hxε => ?_⟩
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hXL hxX)
  have hxs' := intrinsicInterior_subset hxs
  have hvs : v ∈ s := by
    by_contra hvs
    have : x ∈ Far := ⟨hxX, mem_iUnion₂.2 ⟨s, ⟨hs, hvs⟩, hxs'⟩⟩
    exact absurd hxε (not_le.2 (hεFar x this))
  have hsX : convexHull ℝ (s : Set E) ⊆ X := hX s hs ⟨x, hxs, hxX⟩
  have hvconv : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
  obtain ⟨A, hA⟩ := hf s hs
  have hrad : ∀ t ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap v x t) = AffineMap.lineMap (f v) (f x) t := by
    intro t ht
    have hmem : AffineMap.lineMap v x t ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).lineMap_mem hvconv hxs' ht
    rw [hA hmem, AffineMap.apply_lineMap, ← hA hvconv, ← hA hxs']
  refine ⟨s, hs, hvs, hxs', hsX, hrad, fun hxv => ?_⟩
  -- the exit point `y₁` lies in `Far`
  obtain ⟨l, hl1, hy₁⟩ := exists_exit_point hvs hxs' hxv
  have hy₁s : AffineMap.lineMap v x l ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset v s)) hy₁
  have hy₁Far : AffineMap.lineMap v x l ∈ Far := by
    refine ⟨hsX hy₁s, mem_iUnion₂.2 ⟨s.erase v, ⟨?_, Finset.notMem_erase v s⟩, hy₁⟩⟩
    refine L.down_closed hs (Finset.erase_subset v s) ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hy₁
    exact hy₁
  have hfx : f x ≠ f v := fun h => hxv (hinj x hxX h)
  set c := ‖f x - f v‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 (sub_ne_zero.2 hfx)
  -- along the ray inside `conv s`, `‖f - f v‖` is linear
  have hlin : ∀ t, 0 ≤ t → t ≤ l → AffineMap.lineMap v x t ∈ convexHull ℝ (s : Set E) ∧
      ‖f (AffineMap.lineMap v x t) - f v‖ = t * c := by
    intro t ht0 htl
    have hl0 : 0 < l := lt_of_lt_of_le one_pos hl1
    have heq : AffineMap.lineMap v x t =
        AffineMap.lineMap v (AffineMap.lineMap v x l) (t / l) := by
      simp only [AffineMap.lineMap_apply_module']
      rw [add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hl0.ne']
    have hmem : AffineMap.lineMap v x t ∈ convexHull ℝ (s : Set E) := by
      rw [heq]
      exact (convex_convexHull ℝ _).lineMap_mem hvconv hy₁s
        ⟨div_nonneg ht0 hl0.le, (div_le_one hl0).2 htl⟩
    refine ⟨hmem, ?_⟩
    rw [hA hmem, AffineMap.apply_lineMap, ← hA hvconv, ← hA hxs',
      AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht0]
  have hfar := hεFar _ hy₁Far
  rw [(hlin l (by linarith) le_rfl).2] at hfar
  set t₀ := ε / c with ht₀
  have ht₀1 : 1 ≤ t₀ := by rw [ht₀, le_div_iff₀ hcpos, one_mul]; exact hxε
  have ht₀l : t₀ ≤ l := by rw [ht₀, div_le_iff₀ hcpos]; exact hfar.le
  obtain ⟨hy₀s, hy₀n⟩ := hlin t₀ (by linarith) ht₀l
  refine ⟨AffineMap.lineMap v x t₀, hy₀s, by rw [hy₀n, ht₀, div_mul_cancel₀ _ hcpos.ne'],
    1 / t₀, ⟨by positivity, by rw [div_le_one (by linarith)]; exact ht₀1⟩, ?_⟩
  simp only [AffineMap.lineMap_apply_module']
  rw [add_sub_cancel_right, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul,
    sub_add_cancel]


/-! ### In the situation of Prop. 7 -/

variable {N : ℕ}

theorem single_mem_face (v : Fin (N + 1)) {σ : Finset (Fin (N + 1))} (hv : v ∈ σ) :
    (Pi.single v 1 : Fin (N + 1) → ℝ) ∈ face σ := by
  refine ⟨⟨fun w => ?_, by simp⟩, fun w hw => ?_⟩
  · by_cases h : w = v
    · subst h; simp
    · simp [h]
  · by_contra hwσ
    have hwv : w ≠ v := fun h => hwσ (h ▸ hv)
    simp [supp, Pi.single_apply, hwv] at hw

theorem eq_single_of_mem_face_singleton {v : Fin (N + 1)} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face {v}) : x = Pi.single v 1 := by
  have h0 : ∀ w, w ≠ v → x w = 0 := fun w hw =>
    zero_of_mem_face hx (by simpa using hw)
  have h1 : x v = 1 := by simpa using sum_face hx
  funext w
  by_cases h : w = v
  · subst h; simp [h1]
  · simp [h, h0 w h]

/-- **W1 at a vertex, in the situation of Prop. 7.** Let `f` be affine on a subdivision `L₁` of
`K`, satisfy Weber's invariant and be injective on `|L|`, `L` a subcomplex (faces `S`), and let
`v` be a vertex of `σ`. Then near `f(v)` the part of `|L| ∪ σ` mapped into a small cube around
`f(v)` is a cone from `v`, as in `exists_cone_nbhd_vertex`. -/
theorem exists_cone_nbhd_of_weber {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ : Finset (Fin (N + 1))} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)} (hL₁ : IsSubdiv K L₁)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f) (hf : WInv K f) (hSK : S ⊆ K.faces)
    (hσK : σ ∈ K.faces) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    (hfS : InjOn f (spaceOf S)) {v : Fin (N + 1)} (hv : v ∈ σ) :
    ∃ ε > 0, ∀ x ∈ spaceOf S ∪ face σ, ‖f x - f (Pi.single v 1)‖ ≤ ε →
      ∃ s ∈ L₁.faces, (Pi.single v 1 : Fin (N + 1) → ℝ) ∈ s ∧
        x ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
        convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ spaceOf S ∪ face σ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap (Pi.single v 1) x t) =
          AffineMap.lineMap (f (Pi.single v 1)) (f x) t) ∧
        (x ≠ Pi.single v 1 → ∃ y ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)),
          ‖f y - f (Pi.single v 1)‖ = ε ∧
          ∃ t ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap (Pi.single v 1) y t) := by
  classical
  set ev : Fin (N + 1) → ℝ := Pi.single v 1
  have hvK : ({v} : Finset (Fin (N + 1))) ∈ K.faces :=
    K.down_closed σ hσK {v} (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  -- `e_v` is a vertex of `L₁`
  have hev : ev ∈ L₁.vertices := by
    have hevL : ev ∈ L₁.space := hL₁.space_eq ▸ face_subset_space hvK (single_mem_face v
      (Finset.mem_singleton_self v))
    obtain ⟨s, ⟨hs, hevs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hevL
    have hsub := hL₁.isSubOf {v} hvK s hs ⟨ev, hevs, single_mem_face v
      (Finset.mem_singleton_self v)⟩
    obtain ⟨e, he⟩ := L₁.nonempty_of_mem_faces hs
    have hee : e = ev := eq_single_of_mem_face_singleton (hsub (subset_convexHull ℝ _ he))
    have hs1 : s = {ev} := by
      ext e'
      simp only [Finset.mem_singleton]
      refine ⟨fun he' => eq_single_of_mem_face_singleton (hsub (subset_convexHull ℝ _ he')),
        fun h => h ▸ hee ▸ he⟩
    rw [SimplicialComplex.mem_vertices, ← hs1]
    exact hs
  have hSfin : S.Finite := (Set.toFinite K.faces).subset hSK
  set X := spaceOf S ∪ face σ
  have hX : PLGen.IsSubOf L₁ X := by
    intro s hs ⟨x, hxs, hxX⟩
    rcases hxX with hx | hx
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      exact (hL₁.isSubOf τ (hSK hτ) s hs ⟨x, hxs, hxτ⟩).trans fun y hy =>
        Or.inl (mem_iUnion₂.2 ⟨τ, hτ, hy⟩)
    · exact (hL₁.isSubOf σ hσK s hs ⟨x, hxs, hx⟩).trans fun y hy => Or.inr hy
  have hXL : X ⊆ L₁.space := by
    rw [hL₁.space_eq]
    rintro x (hx | hx)
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      exact face_subset_space (hSK hτ) hxτ
    · exact face_subset_space hσK hx
  have hXc : IsClosed X := by
    refine IsClosed.union ?_ (isCompact_face σ).isClosed
    exact hSfin.isClosed_biUnion fun τ _ => (isCompact_face τ).isClosed
  have hinj : ∀ x ∈ X, f x = f ev → x = ev := by
    rintro x (hx | hx) hfx
    · obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      by_cases hvτ : v ∈ τ
      · have hvS : ({v} : Finset (Fin (N + 1))) ∈ S :=
          hdown τ hτ {v} (Finset.singleton_subset_iff.2 hvτ) (Finset.singleton_nonempty v)
        exact hfS hx (mem_iUnion₂.2 ⟨{v}, hvS, single_mem_face v
          (Finset.mem_singleton_self v)⟩) hfx
      · exfalso
        have hdis : Disjoint ({v} : Finset (Fin (N + 1))) τ :=
          Finset.disjoint_singleton_left.2 hvτ
        exact Set.disjoint_left.1 (hf.2.2 {v} hvK τ (hSK hτ) hdis)
          ⟨ev, single_mem_face v (Finset.mem_singleton_self v), rfl⟩ ⟨x, hxτ, hfx⟩
    · exact hf.2.1 σ hσK hx (single_mem_face v hv) hfx
  exact exists_cone_nbhd_vertex hL₁.finite hfL hX hXL hXc hev hinj

end TopComb.HW
