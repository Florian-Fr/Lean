module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TopComb.Embedding.KuehnelBanchoff.Combinatorics
public import TopComb.Embedding.KuehnelBanchoff.Separation

@[expose] public section

/-!
# The solid torus `Y₀₃` and its map to the closed solid torus of `ℂP²`

Points of the Kühnel–Banchoff complex `cp2Nine` are probability vectors `x : Fin 9 → ℝ`.
The solid torus `Y₀₃ = B₂ ∪ B₁` consists of the points with `x₀ = x₃ ≥ x₆` whose support spans a
face with `{0, 3}` (`B₂`) and of the points supported in the tetrahedra `tets` (`B₁`). It contains
the torus `C`, the union of the triangles `tri i`, and `sh` (precomposition with `v ↦ v + 3`)
maps `C` to itself.

On `Y₀₃` we define the angle `u = E ⟨la, x⟩` on `B₂` and `u = E ⟨lA, x⟩` on `B₁`; the two
agree on `B₁ ∩ B₂` (`u_of_B2`). On `C` the product `u x * u (sh x) * u (sh (sh x))` is `1`
(`u_cocycle`). The disc coordinate `w` extends `x ↦ u x * u (sh x)` from `C` to all of `ℝ⁹` by
the Tietze extension theorem and divides by `1 + dist (x, C)`, so `‖w x‖ ≤ 1` with equality
exactly on `C`.

Points of `Y₀₃ \ C` with disjoint supports have different angles `u`
(`u_ne_of_disjoint`), and points of `C` with disjoint supports differ in `u` or in `u ∘ sh`
(`u_ne_or_ne_of_disjoint_C`). Both use the separation inequalities of
`TopComb.Embedding.KuehnelBanchoff.Combinatorics`.
-/

noncomputable section

namespace TopComb.Embedding.KuehnelBanchoff

open Finset Set Metric

/-- Points of `ℝ⁹`. -/
abbrev Pt := Fin 9 → ℝ

/-- The realization of the Kühnel–Banchoff complex. -/
abbrev KS : Set Pt := cp2Nine.space

/-- Precomposition with the vertex rotation `v ↦ v + 3`. -/
def sh (x : Pt) : Pt := fun v => x (v + 3)

theorem continuous_sh : Continuous sh := by
  unfold sh
  fun_prop

theorem add_three_thrice : ∀ v : Fin 9, v + 3 + 3 + 3 = v := by decide

theorem sub_three_twice : ∀ v : Fin 9, v - 3 - 3 = v - 6 := by decide

theorem sh_sh_sh (x : Pt) : sh (sh (sh x)) = x := by
  funext v
  simp only [sh]
  rw [add_three_thrice]

theorem supp_sh (x : Pt) : supp (sh x) = back (supp x) := by
  ext w
  simp only [mem_supp, back, mem_map, Equiv.coe_toEmbedding, Equiv.subRight_apply, sh]
  constructor
  · intro h
    exact ⟨w + 3, h, by simp⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv

theorem back_back_back (s : Finset (Fin 9)) : back (back (back s)) = s := by
  ext v
  simp only [back, mem_map, Equiv.coe_toEmbedding, Equiv.subRight_apply]
  constructor
  · rintro ⟨a, ⟨b, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
    simpa [sub_sub] using hc
  · intro hv
    refine ⟨v + 3, ⟨v + 3 + 3, ⟨v + 3 + 3 + 3, ?_, by simp⟩, by simp⟩, by simp⟩
    rwa [add_three_thrice]

theorem back_mono {s t : Finset (Fin 9)} (h : s ⊆ t) : back s ⊆ back t :=
  Finset.map_subset_map.2 h

theorem facetFace_mono {s t : Finset (Fin 9)} (h : s ⊆ t) (ht : facetFace cp2NineFacets t) :
    facetFace cp2NineFacets s := by
  obtain ⟨f, hf, htf⟩ := ht
  exact ⟨f, hf, h.trans htf⟩

theorem facetFace_back_of {s : Finset (Fin 9)} (h : facetFace cp2NineFacets s) :
    facetFace cp2NineFacets (back s) := by
  obtain ⟨f, hf, hsf⟩ := h
  exact facetFace_mono (back_mono hsf) (back_facet f hf)

theorem facetFace_back_iff (s : Finset (Fin 9)) :
    facetFace cp2NineFacets (back s) ↔ facetFace cp2NineFacets s := by
  refine ⟨fun h => ?_, facetFace_back_of⟩
  have := facetFace_back_of (facetFace_back_of h)
  rwa [back_back_back] at this

theorem back_union (s t : Finset (Fin 9)) : back (s ∪ t) = back s ∪ back t :=
  Finset.map_union _ _

theorem sh_mem_KS {x : Pt} (hx : x ∈ KS) : sh x ∈ KS := by
  obtain ⟨h0, h1, hne, hf⟩ := hx
  refine ⟨fun v => h0 _, ?_, ?_, ?_⟩
  · rw [← h1]
    exact Equiv.sum_comp (Equiv.addRight (3 : Fin 9)) x
  · rw [supp_sh]
    exact hne.map
  · rw [supp_sh]
    exact facetFace_back_of hf

theorem mem_KS_of_sh_mem {x : Pt} (hx : sh x ∈ KS) : x ∈ KS := by
  have := sh_mem_KS (sh_mem_KS hx)
  rwa [sh_sh_sh] at this

theorem KS_nonneg {x : Pt} (hx : x ∈ KS) (v : Fin 9) : 0 ≤ x v := hx.1 v

theorem KS_sum {x : Pt} (hx : x ∈ KS) : ∑ v, x v = 1 := hx.2.1

theorem KS_face {x : Pt} (hx : x ∈ KS) : facetFace cp2NineFacets (supp x) := hx.2.2.2

theorem KS_supp_nonempty {x : Pt} (hx : x ∈ KS) : (supp x).Nonempty := hx.2.2.1

theorem isClosed_KS : IsClosed KS := cp2Nine.isClosed_space

/-! ### Closed sets defined by supports -/

theorem isClosed_supp_subset (t : Finset (Fin 9)) : IsClosed {x : Pt | supp x ⊆ t} := by
  have : {x : Pt | supp x ⊆ t} = ⋂ v ∈ tᶜ, {x : Pt | x v = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_compl]
    constructor
    · intro h v hv
      by_contra hne
      exact hv (h (mem_supp.2 hne))
    · intro h v hv
      by_contra hvt
      exact mem_supp.1 hv (h v hvt)
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const

theorem isClosed_exists_supp_subset (T : Finset (Finset (Fin 9))) :
    IsClosed {x : Pt | ∃ t ∈ T, supp x ⊆ t} := by
  have : {x : Pt | ∃ t ∈ T, supp x ⊆ t} = ⋃ t ∈ T, {x : Pt | supp x ⊆ t} := by
    ext x
    simp
  rw [this]
  exact T.finite_toSet.isClosed_biUnion fun t _ => isClosed_supp_subset t

theorem isClosed_facetFace_union (S : Finset (Fin 9)) :
    IsClosed {x : Pt | facetFace cp2NineFacets (supp x ∪ S)} := by
  have : {x : Pt | facetFace cp2NineFacets (supp x ∪ S)} =
      {x : Pt | ∃ t ∈ cp2NineFacets.filter (S ⊆ ·), supp x ⊆ t} := by
    ext x
    simp only [Set.mem_ofPred_eq, facetFace, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, h⟩
      rw [Finset.union_subset_iff] at h
      exact ⟨t, ⟨ht, h.2⟩, h.1⟩
    · rintro ⟨t, ⟨ht, h2⟩, h1⟩
      exact ⟨t, ht, Finset.union_subset_iff.2 ⟨h1, h2⟩⟩
  rw [this]
  exact isClosed_exists_supp_subset _

theorem isClosed_inTri : IsClosed {x : Pt | InTri (supp x)} := by
  have : {x : Pt | InTri (supp x)} = ⋃ i, {x : Pt | supp x ⊆ tri i} := by
    ext x
    simp [InTri]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_supp_subset _

/-! ### The solid torus `Y₀₃` and the torus `C` -/

/-- The part of `Y₀₃` where `x₀ = x₃ ≥ x₆`. -/
def B2 : Set Pt :=
  {x | x ∈ KS ∧ x 0 = x 3 ∧ x 6 ≤ x 0 ∧ facetFace cp2NineFacets (supp x ∪ {0, 3})}

/-- The part of `Y₀₃` in the tetrahedra. -/
def B1 : Set Pt := {x | x ∈ KS ∧ InTet (supp x)}

/-- The solid torus `Y₀₃`. -/
def Y0 : Set Pt := B2 ∪ B1

/-- The torus `C`. -/
def C : Set Pt := {x | x ∈ KS ∧ x 0 = x 3 ∧ x 3 = x 6 ∧ InTri (supp x)}

theorem isClosed_B2 : IsClosed B2 :=
  isClosed_KS.inter <| (isClosed_eq (continuous_apply 0) (continuous_apply 3)).inter <|
    (isClosed_le (continuous_apply 6) (continuous_apply 0)).inter (isClosed_facetFace_union _)

theorem isClosed_B1 : IsClosed B1 :=
  isClosed_KS.inter (isClosed_exists_supp_subset tets)

theorem isClosed_Y0 : IsClosed Y0 := isClosed_B2.union isClosed_B1

theorem isClosed_C : IsClosed C :=
  isClosed_KS.inter <| (isClosed_eq (continuous_apply 0) (continuous_apply 3)).inter <|
    (isClosed_eq (continuous_apply 3) (continuous_apply 6)).inter isClosed_inTri

theorem tets_plain : ∀ t ∈ tets, Disjoint t specials := by decide +kernel

theorem specials_eq_zero_of_inTet {x : Pt} (h : InTet (supp x)) :
    x 0 = 0 ∧ x 3 = 0 ∧ x 6 = 0 := by
  obtain ⟨t, ht, hs⟩ := h
  have hd := tets_plain t ht
  refine ⟨?_, ?_, ?_⟩ <;> refine notMem_supp.1 fun hv => ?_ <;>
    exact Finset.disjoint_left.1 hd (hs hv) (by simp [specials])

theorem mem_plain_of_ne : ∀ v : Fin 9, v ≠ 0 → v ≠ 3 → v ≠ 6 → v ∈ plain := by decide

theorem subset_plain_of_specials {x : Pt} (h0 : x 0 = 0) (h3 : x 3 = 0) (h6 : x 6 = 0) :
    supp x ∈ plain.powerset := by
  rw [Finset.mem_powerset]
  intro v hv
  have hv' := mem_supp.1 hv
  refine mem_plain_of_ne v ?_ ?_ ?_ <;> rintro rfl <;> contradiction

theorem mem_C_of_specials {x : Pt} (hx : x ∈ KS) (h0 : x 0 = 0) (h3 : x 3 = 0) (h6 : x 6 = 0)
    (ht : InTri (supp x)) : x ∈ C :=
  ⟨hx, h0.trans h3.symm, h3.trans h6.symm, ht⟩

theorem specials_subset_supp {x : Pt} (h03 : x 0 = x 3) (h36 : x 3 = x 6) (h0 : x 0 ≠ 0) :
    specials ⊆ supp x := by
  intro v hv
  simp only [specials, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> rw [mem_supp]
  · exact h0
  · rwa [← h03]
  · rwa [← h36, ← h03]

theorem C_subset_Y0 : C ⊆ Y0 := by
  rintro x ⟨hx, h03, h36, i, hi⟩
  by_cases h8 : 8 ≤ i.val
  · obtain ⟨t, ht, hit⟩ := (tri_inY i).1 h8
    exact Or.inr ⟨hx, t, ht, hi.trans hit⟩
  · refine Or.inl ⟨hx, h03, (h03.trans h36).symm.le, ?_⟩
    exact facetFace_mono (Finset.union_subset_union hi le_rfl) ((tri_inY i).2 (by omega))

theorem sh_mem_C {x : Pt} (hx : x ∈ C) : sh x ∈ C := by
  obtain ⟨hK, h03, h36, i, hi⟩ := hx
  refine ⟨sh_mem_KS hK, ?_, ?_, rotIdx i, ?_⟩
  · simp only [sh]
    exact h36
  · simp only [sh]
    exact (h03.trans h36).symm
  · rw [supp_sh, tri_rotIdx]
    exact back_mono hi

/-! ### The angle `u` -/

/-- The angle coordinate on `Y₀₃`. -/
def u (x : Pt) : ℂ := by
  classical
  exact if InTet (supp x) then E (pair lA x) else E (pair la x)

theorem u_of_B1 {x : Pt} (h : InTet (supp x)) : u x = E (pair lA x) := by
  simp [u, h]

theorem pair_eq_of_supp {l l' : Fin 9 → ℤ} {x : Pt} {s : Finset (Fin 9)} (hs : supp x ⊆ s)
    (c : ℤ) (h : ∀ v ∈ s, l v = l' v + c) (hx : ∑ v, x v = 1) :
    pair l x = pair l' x + c := by
  unfold pair
  have : ∀ v, (l v : ℝ) * x v = (l' v : ℝ) * x v + c * x v := by
    intro v
    by_cases hv : v ∈ supp x
    · rw [h v (hs hv)]
      push_cast
      ring
    · simp [notMem_supp.1 hv]
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_one]

theorem u_of_B2 {x : Pt} (h : x ∈ B2) : u x = E (pair la x) := by
  by_cases ht : InTet (supp x)
  · rw [u_of_B1 ht]
    obtain ⟨t, htets, hst⟩ := ht
    rcases caps t htets (supp x) (Finset.mem_powerset.2 hst) h.2.2.2 with hc | hc
    · rw [pair_eq_of_supp hc 0 (fun v hv => by simpa using caps_lift.1 v hv) (KS_sum h.1)]
      simp
    · rw [pair_eq_of_supp hc 7 (caps_lift.2) (KS_sum h.1), E_add,
        show ((7 : ℤ) : ℝ) = 7 * ((1 : ℤ) : ℝ) by norm_num, E_seven_mul, mul_one]
  · simp [u, ht]

theorem continuousOn_u : ContinuousOn u Y0 := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_B2 isClosed_B1
  · exact ((continuous_E.comp (continuous_pair la)).continuousOn).congr fun x hx => u_of_B2 hx
  · exact ((continuous_E.comp (continuous_pair lA)).continuousOn).congr fun x hx => u_of_B1 hx.2

theorem norm_u (x : Pt) : ‖u x‖ = 1 := by
  unfold u
  split_ifs <;> exact norm_E _

theorem u_of_tri {x : Pt} (hx : x ∈ C) {i : Fin 14} (hi : supp x ⊆ tri i) :
    u x = E (pair (lift i) x) := by
  by_cases h8 : 8 ≤ i.val
  · obtain ⟨t, ht, hit⟩ := (tri_inY i).1 h8
    rw [u_of_B1 ⟨t, ht, hi.trans hit⟩]
    simp [lift, h8]
  · obtain ⟨hK, h03, h36, -⟩ := hx
    rw [u_of_B2 ⟨hK, h03, (h03.trans h36).symm.le,
      facetFace_mono (Finset.union_subset_union hi le_rfl) ((tri_inY i).2 (by omega))⟩]
    simp [lift, h8]

theorem pair_sh (l : Fin 9 → ℤ) (x : Pt) : pair l (sh x) = pair (fun v => l (v - 3)) x := by
  unfold pair sh
  exact ((Equiv.subRight (3 : Fin 9)).sum_comp _).symm.trans (by simp)

theorem u_sh_of_tri {x : Pt} (hx : x ∈ C) {i : Fin 14} (hi : supp x ⊆ tri i) :
    u (sh x) = E (pair (fun v => lift (rotIdx i) (v - 3)) x) := by
  rw [u_of_tri (sh_mem_C hx) (i := rotIdx i), pair_sh]
  rw [supp_sh, tri_rotIdx]
  exact back_mono hi

theorem pair_add (l l' : Fin 9 → ℤ) (x : Pt) : pair l x + pair l' x = pair (l + l') x := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The cocycle condition on the torus `C`. -/
theorem u_cocycle {x : Pt} (hx : x ∈ C) : u x * u (sh x) * u (sh (sh x)) = 1 := by
  obtain ⟨i, hi⟩ := hx.2.2.2
  have hsx : supp (sh x) ⊆ tri (rotIdx i) := by
    rw [supp_sh, tri_rotIdx]
    exact back_mono hi
  rw [u_of_tri hx hi, u_sh_of_tri hx hi, u_sh_of_tri (sh_mem_C hx) hsx, pair_sh, ← E_add,
    ← E_add, pair_add, pair_add]
  obtain ⟨m, -, hm⟩ := cocycle i
  have : ∀ v ∈ tri i, (lift i + (fun v => lift (rotIdx i) (v - 3)) +
      fun v => lift (rotIdx (rotIdx i)) (v - 3 - 3)) v = 0 + 7 * m := by
    intro v hv
    simp only [Pi.add_apply, sub_three_twice, zero_add]
    exact hm v hv
  rw [pair_eq_of_supp hi (7 * m) this (KS_sum hx.1)]
  unfold pair
  simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  push_cast
  exact E_seven_mul m

/-! ### The disc coordinate `w` -/

/-- A point of `C`: the first vertex. -/
theorem single_one_mem_C : (Pi.single 1 1 : Pt) ∈ C := by
  have hs : supp (Pi.single 1 1 : Pt) = {1} := by
    ext v
    rw [mem_supp]
    fin_cases v <;> simp
  refine ⟨⟨fun v => ?_, by simp, by simp [hs], ?_⟩, by simp, by simp, 6, ?_⟩
  · by_cases h : v = 1
    · subst h
      simp
    · simp [h]
  · rw [hs]
    decide
  · rw [hs]
    decide

theorem C_nonempty : C.Nonempty := ⟨_, single_one_mem_C⟩

/-- The function `x ↦ u x * u (sh x)` on `C`, with values in the closed unit disc. -/
def W0 : C(C, closedBall (0 : ℂ) 1) where
  toFun x := ⟨u x * u (sh x), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_u, norm_u, mul_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : ContinuousOn u C := continuousOn_u.mono C_subset_Y0
    have h2 : ContinuousOn (u ∘ sh) C :=
      continuousOn_u.comp continuous_sh.continuousOn fun x hx => C_subset_Y0 (sh_mem_C hx)
    exact (h1.mul h2).domRestrict

/-- A Tietze extension of `W0` to `ℝ⁹` with values in the closed unit disc. -/
def Wt : C(Pt, closedBall (0 : ℂ) 1) :=
  (ContinuousMap.exists_restrict_eq isClosed_C W0).choose

theorem Wt_of_mem_C {x : Pt} (hx : x ∈ C) : (Wt x : ℂ) = u x * u (sh x) := by
  have := (ContinuousMap.exists_restrict_eq isClosed_C W0).choose_spec
  have h := congrArg (fun f : C(C, closedBall (0 : ℂ) 1) => (f ⟨x, hx⟩ : ℂ)) this
  simpa [Wt, W0] using h

/-- The disc coordinate. -/
def w (x : Pt) : ℂ := (Wt x : ℂ) / (1 + infDist x C)

theorem continuous_w : Continuous w := by
  unfold w
  refine Continuous.div (continuous_subtype_val.comp Wt.continuous) ?_ fun x => ?_
  · exact continuous_const.add (Complex.continuous_ofReal.comp (continuous_infDist_pt C))
  · have := infDist_nonneg (x := x) (s := C)
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith

theorem w_of_mem_C {x : Pt} (hx : x ∈ C) : w x = u x * u (sh x) := by
  simp [w, infDist_zero_of_mem hx, Wt_of_mem_C hx]

theorem norm_w_le (x : Pt) : ‖w x‖ ≤ 1 := by
  unfold w
  have hd := infDist_nonneg (x := x) (s := C)
  have hW : ‖(Wt x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (Wt x).2
  rw [norm_div]
  have : ‖(1 + (infDist x C : ℂ))‖ = 1 + infDist x C := by
    rw [show (1 + (infDist x C : ℂ)) = ((1 + infDist x C : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [this, div_le_one (by linarith)]
  linarith

theorem norm_w_lt {x : Pt} (hx : x ∉ C) : ‖w x‖ < 1 := by
  unfold w
  have hd : 0 < infDist x C := by
    rcases (infDist_nonneg (x := x) (s := C)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      rw [← isClosed_C.closure_eq, mem_closure_iff_infDist_zero C_nonempty]
      exact h.symm
  have hW : ‖(Wt x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (Wt x).2
  rw [norm_div]
  have : ‖(1 + (infDist x C : ℂ))‖ = 1 + infDist x C := by
    rw [show (1 + (infDist x C : ℂ)) = ((1 + infDist x C : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [this, div_lt_one (by linarith)]
  linarith

theorem norm_w_of_mem_C {x : Pt} (hx : x ∈ C) : ‖w x‖ = 1 := by
  rw [w_of_mem_C hx, norm_mul, norm_u, norm_u, mul_one]

/-! ### Separation on `Y₀₃` -/

/-- The points of `Y₀₃ \ C`: those with `x₀ > 0`, supported in a facet through `0` and `3`, and
those with support in `b1int`. -/
theorem classify {x : Pt} (hx : x ∈ Y0) (hC : x ∉ C) :
    (0 < x 0 ∧ u x = E (pair la x) ∧ ∃ f ∈ cp2NineFacets, {0, 3} ⊆ f ∧ supp x ⊆ f) ∨
      (supp x ∈ b1int ∧ u x = E (pair lA x)) := by
  have hK : x ∈ KS := hx.elim (·.1) (·.1)
  by_cases h0 : x 0 = 0
  · right
    have hsp : x 0 = 0 ∧ x 3 = 0 ∧ x 6 = 0 := by
      rcases hx with ⟨-, h03, h60, -⟩ | ⟨-, ht⟩
      · exact ⟨h0, h03 ▸ h0, le_antisymm (h0 ▸ h60) (KS_nonneg hK 6)⟩
      · exact specials_eq_zero_of_inTet ht
    have hY : InY (supp x) := by
      rcases hx with ⟨-, -, -, hf⟩ | ⟨-, ht⟩
      · exact Or.inl hf
      · exact Or.inr ht
    have hnt : ¬ InTri (supp x) := fun ht =>
      hC (mem_C_of_specials hK hsp.1 hsp.2.1 hsp.2.2 ht)
    have hb := b1int_of_plain (supp x) (subset_plain_of_specials hsp.1 hsp.2.1 hsp.2.2)
      (KS_supp_nonempty hK) hY hnt
    exact ⟨hb, u_of_B1 (b1int_inTet _ hb)⟩
  · left
    have hpos : 0 < x 0 := lt_of_le_of_ne (KS_nonneg hK 0) (Ne.symm h0)
    have hB2 : x ∈ B2 := by
      rcases hx with h | ⟨-, ht⟩
      · exact h
      · exact absurd (specials_eq_zero_of_inTet ht).1 h0
    obtain ⟨f, hf, hsf⟩ := hB2.2.2.2
    exact ⟨hpos, u_of_B2 hB2, f, hf, (Finset.union_subset_iff.1 hsf).2,
      (Finset.union_subset_iff.1 hsf).1⟩

/-- Points of `Y₀₃ \ C` with disjoint supports have different angles. -/
theorem u_ne_of_disjoint {x y : Pt} (hx : x ∈ Y0) (hxC : x ∉ C) (hy : y ∈ Y0) (hyC : y ∉ C)
    (hd : Disjoint (supp x) (supp y)) : u x ≠ u y := by
  have hxK : x ∈ KS := hx.elim (·.1) (·.1)
  have hyK : y ∈ KS := hy.elim (·.1) (·.1)
  rcases classify hx hxC with ⟨hx0, hux, f, hf, hf03, hxf⟩ | ⟨hxb, hux⟩ <;>
    rcases classify hy hyC with ⟨hy0, huy, g, hg, hg03, hyg⟩ | ⟨hyb, huy⟩
  · exact absurd (mem_supp.2 hy0.ne') (Finset.disjoint_left.1 hd (mem_supp.2 hx0.ne'))
  · obtain ⟨m, -, hm⟩ := sep_b2_b1int (supp y) hyb f hf hf03
    rw [hux, huy]
    exact E_pair_ne (S := f \ supp y) (T := supp y) (KS_nonneg hxK) (KS_nonneg hyK)
      (KS_sum hxK) (KS_sum hyK)
      (fun v hv => Finset.mem_sdiff.2 ⟨hxf hv, Finset.disjoint_left.1 hd hv⟩) le_rfl la lA m hm
  · obtain ⟨m, -, hm⟩ := sep_b2_b1int (supp x) hxb g hg hg03
    rw [hux, huy]
    exact (E_pair_ne (S := g \ supp x) (T := supp x) (KS_nonneg hyK) (KS_nonneg hxK)
      (KS_sum hyK) (KS_sum hxK)
      (fun v hv => Finset.mem_sdiff.2 ⟨hyg hv, Finset.disjoint_right.1 hd hv⟩) le_rfl
      la lA m hm).symm
  · obtain ⟨m, -, hm⟩ := sep_b1int (supp x) hxb (supp y) hyb hd
    rw [hux, huy]
    exact E_pair_ne (KS_nonneg hxK) (KS_nonneg hyK) (KS_sum hxK) (KS_sum hyK) le_rfl le_rfl
      lA lA m hm

theorem ne_zero_of_special {x : Pt} (h03 : x 0 = x 3) (h36 : x 3 = x 6) {s : Fin 9}
    (hs : s ∈ specials) (hxs : x s ≠ 0) : x 0 ≠ 0 := by
  simp only [specials, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact hxs
  · rwa [h03]
  · rwa [h03, h36]

/-- Points of `C` with disjoint supports differ in `u` or in `u ∘ sh`. -/
theorem u_ne_or_ne_of_disjoint_C {x y : Pt} (hx : x ∈ C) (hy : y ∈ C)
    (hd : Disjoint (supp x) (supp y)) : u x ≠ u y ∨ u (sh x) ≠ u (sh y) := by
  obtain ⟨i, hi⟩ := hx.2.2.2
  obtain ⟨j, hj⟩ := hy.2.2.2
  set J := supp x ∩ tri j with hJdef
  have hJ : J ⊆ tri i ∩ tri j := Finset.inter_subset_inter_right hi
  have hsp : (J ∩ specials).Nonempty → tri i ∩ tri j ∩ specials ⊆ J := by
    rintro ⟨s, hs⟩
    rw [Finset.mem_inter, Finset.mem_inter] at hs
    have hx0 := ne_zero_of_special hx.2.1 hx.2.2.1 hs.2 (mem_supp.1 hs.1.1)
    have hsub := specials_subset_supp hx.2.1 hx.2.2.1 hx0
    intro v hv
    rw [Finset.mem_inter, Finset.mem_inter] at hv
    exact Finset.mem_inter.2 ⟨hsub hv.2, hv.1.2⟩
  obtain ⟨p₁, p₂, l, hc⟩ := torus_certificate i j J hJ hsp
  have hxS : supp x ⊆ tri i \ (tri j \ J) := by
    intro v hv
    refine Finset.mem_sdiff.2 ⟨hi hv, fun h => (Finset.mem_sdiff.1 h).2 ?_⟩
    exact Finset.mem_inter.2 ⟨hv, (Finset.mem_sdiff.1 h).1⟩
  have hyT : supp y ⊆ tri j \ J := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨hj hw, fun h => ?_⟩
    exact Finset.disjoint_left.1 hd (Finset.mem_inter.1 h).1 hw
  rw [u_of_tri hx hi, u_of_tri hy hj, u_sh_of_tri hx hi, u_sh_of_tri hy hj]
  exact E_pair_ne_or_ne (KS_nonneg hx.1) (KS_nonneg hy.1) (KS_sum hx.1) (KS_sum hy.1) hxS hyT
    (lift i) (lift j) _ _ p₁ p₂ l fun v hv w hw => by simpa only [diffs] using hc v hv w hw

end TopComb.Embedding.KuehnelBanchoff
