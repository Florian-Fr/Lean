module

public import TopComb.Connectivity.Glue
public import TopComb.Homotopy.LineRetract
public import Mathlib.Analysis.Convex.Contractible

/-!
# Attaching a cell that is a cone over its intersection with the rest

Let `D` be a compact subset of a normed space with a gauge `p` on it: `p` is positively homogeneous,
takes values in `[0, 1]` on `D`, vanishes on `D` only at `0`, and `c • u ∈ D` for `u ∈ D` whenever
`c ≥ 0` and `c * p u ≤ 1`. Then `D` is the cone with apex `0` over its part `{p = 1}`.

`isConnBelow_union_image_cone`: if `D` is embedded in a Hausdorff space by `q` such that `q u` lies
in the closed set `A` exactly if `p u = 1`, if `A` is `m`-connected and `{u ∈ D | p u = 1}` is
`(m - 1)`-connected, then `A ∪ q '' D` is `m`-connected.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped unitInterval ContinuousMap

namespace TopComb.MultiNecklace

/-- An injective continuous map from a compact set to a Hausdorff space has a continuous inverse on
its image. -/
theorem exists_continuousOn_leftInverse {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space Y] {D : Set E} (hD : IsCompact D) (hne : D.Nonempty) {q : E → Y}
    (hq : ContinuousOn q D) (hinj : InjOn q D) :
    ∃ k : Y → E, ContinuousOn k (q '' D) ∧ ∀ u ∈ D, k (q u) = u := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  let j : D → q '' D := fun u => ⟨q u, mem_image_of_mem q u.2⟩
  have hj : Continuous j := (continuousOn_iff_continuous_domRestrict.1 hq).subtype_mk _
  have hbij : Function.Bijective j :=
    ⟨fun u v h => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h)),
      fun ⟨_, u, hu, h⟩ => ⟨⟨u, hu⟩, Subtype.ext h⟩⟩
  let e : D ≃ₜ q '' D := hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hbij)
  refine ⟨fun y => if h : y ∈ q '' D then (e.symm ⟨y, h⟩ : E) else hne.some, ?_, fun u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun y => ?_
    change _ = dite _ _ _
    rw [dite_eq_left y.2]
    rfl
  · have h : q u ∈ q '' D := mem_image_of_mem q hu
    have h1 : e.symm ⟨q u, h⟩ = ⟨u, hu⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp only [h, ↓reduceDIte, h1]

section Cone

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {p : E → ℝ}

/-- The part `{0 < p < 1}` of a cone is homotopy equivalent to its base `{p = 1}`. -/
theorem nonempty_homotopyEquiv_cone_base (hp : Continuous p)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ u, p (c • u) = c * p u)
    (hmem : ∀ u ∈ D, ∀ c : ℝ, 0 ≤ c → c * p u ≤ 1 → c • u ∈ D) :
    Nonempty (↥{u | u ∈ D ∧ 0 < p u ∧ p u < 1} ≃ₕ ↥{u | u ∈ D ∧ p u = 1}) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_lineRetract
    (Q := {u | u ∈ D ∧ 0 < p u ∧ p u < 1}) (P := {u | u ∈ D ∧ p u = 1 / 2})
    (fun u hu => ⟨hu.1, by rw [hu.2]; norm_num, by rw [hu.2]; norm_num⟩)
    (fun u => (1 / 2 * (p u)⁻¹) • u)
    (by
      have h : ∀ u ∈ {u | u ∈ D ∧ 0 < p u ∧ p u < 1}, p u ≠ 0 := fun u hu => hu.2.1.ne'
      exact (continuousOn_const.mul (hp.continuousOn.inv₀ h)).smul continuousOn_id)
    (fun u hu => by
      have hc : 1 / 2 * (p u)⁻¹ * p u = 1 / 2 := by rw [mul_assoc, inv_mul_cancel₀ hu.2.1.ne',
        mul_one]
      have hc0 : 0 ≤ 1 / 2 * (p u)⁻¹ := by have := hu.2.1; positivity
      exact ⟨hmem u hu.1 _ hc0 (by rw [hc]; norm_num), by rw [hsmul _ hc0, hc]⟩)
    (fun u hu => by rw [hu.2]; norm_num)
    (fun u hu t ht0 ht1 => by
      have h0 := hu.2.1
      have h1 := hu.2.2
      have he : (1 - t) • u + t • (1 / 2 * (p u)⁻¹) • u = (1 - t + t * (1 / 2 * (p u)⁻¹)) • u := by
        rw [smul_smul, ← add_smul]
      have hc0 : 0 ≤ 1 - t + t * (1 / 2 * (p u)⁻¹) := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      have hc : (1 - t + t * (1 / 2 * (p u)⁻¹)) * p u = (1 - t) * p u + t * (1 / 2) := by
        field_simp
      have hlt : (1 - t) * p u + t * (1 / 2) < 1 := by nlinarith
      have hgt : 0 < (1 - t) * p u + t * (1 / 2) := by
        rcases ht0.eq_or_lt with rfl | ht
        · simpa using h0
        · have : 0 ≤ (1 - t) * p u := mul_nonneg (by linarith) h0.le
          linarith
      rw [he]
      exact ⟨hmem u hu.1 _ hc0 (hc ▸ hlt.le), by rwa [hsmul _ hc0, hc], by rwa [hsmul _ hc0, hc]⟩)
  let f : ↥{u | u ∈ D ∧ p u = 1 / 2} ≃ₜ ↥{u | u ∈ D ∧ p u = 1} :=
    { toFun := fun u => ⟨(2 : ℝ) • u.1, hmem _ u.2.1 _ zero_le_two (by rw [u.2.2]; norm_num), by
        rw [hsmul _ zero_le_two, u.2.2]; norm_num⟩
      invFun := fun u => ⟨(1 / 2 : ℝ) • u.1, hmem _ u.2.1 _ (by norm_num)
        (by rw [u.2.2]; norm_num), by rw [hsmul _ (by norm_num), u.2.2]; norm_num⟩
      left_inv := fun u => Subtype.ext (by simp [smul_smul])
      right_inv := fun u => Subtype.ext (by simp [smul_smul])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e.trans f.toHomotopyEquiv⟩

variable [TopologicalSpace Y] [T2Space Y] {q : E → Y} {A : Set Y}

/-- **Attaching a cone.** Let `D` be a compact cone with apex `0` over its part `{p = 1}`, described
by the gauge `p`, and let `q` embed `D` in a Hausdorff space such that exactly the points with
`p u = 1` go to the closed set `A`. If `A` is `m`-connected and the base `{u ∈ D | p u = 1}` is
`(m - 1)`-connected, then `A ∪ q '' D` is `m`-connected. -/
theorem isConnBelow_union_image_cone (hD : IsCompact D) (h0 : (0 : E) ∈ D) (hp : Continuous p)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ u, p (c • u) = c * p u) (hpos : ∀ u ∈ D, 0 ≤ p u)
    (hle : ∀ u ∈ D, p u ≤ 1) (hzero : ∀ u ∈ D, p u = 0 → u = 0)
    (hmem : ∀ u ∈ D, ∀ c : ℝ, 0 ≤ c → c * p u ≤ 1 → c • u ∈ D)
    (hq : ContinuousOn q D) (hinj : InjOn q D) (hA : IsClosed A)
    (hqA : ∀ u ∈ D, q u ∈ A ↔ p u = 1) {m : ℕ} (hAm : IsConnBelow (m + 1) A)
    (hL : IsConnBelow m ↥{u | u ∈ D ∧ p u = 1}) :
    IsConnBelow (m + 1) ↥(A ∪ q '' D) := by
  classical
  obtain ⟨k, hk, hkq⟩ := exists_continuousOn_leftInverse hD ⟨0, h0⟩ hq hinj
  have hp0 : p 0 = 0 := by simpa using hsmul 0 le_rfl 0
  have hq0 : q 0 ∉ A := by rw [hqA 0 h0, hp0]; norm_num
  have hDc : IsClosed (q '' D) := (hD.image_of_continuousOn hq).isClosed
  -- subsets of the image of `D` are copies of subsets of `D`
  have copy (W : Set ↥(A ∪ q '' D)) (S : Set E) (hS : S ⊆ D)
      (h1 : ∀ w ∈ W, ∃ u ∈ S, q u = w.1) (h2 : ∀ u (hu : u ∈ S),
        (⟨q u, Or.inr (mem_image_of_mem q (hS hu))⟩ : ↥(A ∪ q '' D)) ∈ W) :
      Nonempty (W ≃ₜ S) :=
    ⟨{ toFun := fun w => ⟨k w.1.1, by
          obtain ⟨u, hu, h⟩ := h1 _ w.2
          rwa [← h, hkq u (hS hu)]⟩
       invFun := fun u => ⟨⟨q u, Or.inr (mem_image_of_mem q (hS u.2))⟩, h2 u u.2⟩
       left_inv := fun w => by
          obtain ⟨u, hu, h⟩ := h1 _ w.2
          refine Subtype.ext (Subtype.ext ?_)
          change q (k w.1.1) = w.1.1
          rw [← h, hkq u (hS hu)]
       right_inv := fun u => Subtype.ext (hkq u (hS u.2))
       continuous_toFun := by
          refine Continuous.subtype_mk (hk.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun w => ?_) _
          obtain ⟨u, hu, h⟩ := h1 _ w.2
          exact ⟨u, hS hu, h⟩
       continuous_invFun := ((hq.comp_continuous continuous_subtype_val
          fun u => hS u.2).subtype_mk _).subtype_mk _ }⟩
  let U : Set ↥(A ∪ q '' D) := {x | x.1 ≠ q 0}
  let V : Set ↥(A ∪ q '' D) := {x | x.1 ∉ A}
  have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
  have hV : IsOpen V := hA.isOpen_compl.preimage continuous_subtype_val
  have hcov : U ∪ V = univ := eq_univ_of_forall fun x => by
    by_cases h : x.1 = q 0
    · exact Or.inr fun hx => hq0 (h ▸ hx)
    · exact Or.inl h
  refine isConnBelow_of_isOpen_cover hU hV hcov ?_ ?_ ?_
  · -- the complement of the apex is deformed to `A`
    let c (s : I) (u : E) : ℝ := 1 - (s : ℝ) + s * (p u)⁻¹
    have hc0 (s : I) {u : E} (hu : u ∈ D) : 0 ≤ c s u := by
      have := s.2.1; have := s.2.2; have := hpos u hu
      have : (0 : ℝ) ≤ 1 - s := by linarith
      positivity
    have hcp (s : I) {u : E} (hu : 0 < p u) : c s u * p u = (1 - s) * p u + s := by
      simp only [c]; field_simp
    have hcle (s : I) {u : E} (hu : u ∈ D) (hu0 : 0 < p u) : c s u * p u ≤ 1 := by
      rw [hcp s hu0]
      nlinarith [s.2.1, s.2.2, hle u hu]
    have hcmem (s : I) {u : E} (hu : u ∈ D) (hu0 : 0 < p u) : c s u • u ∈ D :=
      hmem u hu _ (hc0 s hu) (hcle s hu hu0)
    let h (s : I) (y : Y) : Y := if y ∈ A then y else q (c s (k y) • k y)
    have hpu {u : E} (hu : u ∈ D) (hne : q u ≠ q 0) : 0 < p u :=
      (hpos u hu).lt_of_ne fun h' => hne (by rw [hzero u hu h'.symm])
    have hD' (s : I) {u : E} (hu : u ∈ D) : h s (q u) = q (c s u • u) := by
      simp only [h]
      split_ifs with hu'
      · simp [c, (hqA u hu).1 hu']
      · rw [hkq u hu]
    have hhA (s : I) {y : Y} (hy : y ∈ A) : h s y = y := ite_eq_left hy
    have hX (s : I) (x : U) : h s x.1.1 ∈ A ∪ q '' D := by
      obtain ⟨⟨_, hy | ⟨u, hu, rfl⟩⟩, hx⟩ := x
      · exact Or.inl (by rwa [hhA s hy])
      · refine Or.inr ?_
        change h s (q u) ∈ _
        rw [hD' s hu]
        exact mem_image_of_mem q (hcmem s hu (hpu hu hx))
    have hU' (s : I) (x : U) : h s x.1.1 ≠ q 0 := by
      obtain ⟨⟨_, hy | ⟨u, hu, rfl⟩⟩, hx⟩ := x
      · rw [hhA s hy]
        exact hx
      · change h s (q u) ≠ _
        have hu0 := hpu hu hx
        rw [hD' s hu]
        intro h'
        have h1 := congrArg p (hinj (hcmem s hu hu0) h0 h')
        rw [hsmul _ (hc0 s hu), hp0, hcp s hu0] at h1
        rcases s.2.1.eq_or_lt with h2 | h2
        · rw [← h2] at h1; linarith
        · nlinarith [s.2.2]
    have hone (x : U) : h 1 x.1.1 ∈ A := by
      obtain ⟨⟨_, hy | ⟨u, hu, rfl⟩⟩, hx⟩ := x
      · rwa [hhA 1 hy]
      · change h 1 (q u) ∈ _
        have hu0 := hpu hu hx
        rw [hD' 1 hu, hqA _ (hcmem 1 hu hu0), hsmul _ (hc0 1 hu), hcp 1 hu0]
        simp
    have hcont : Continuous fun z : I × U => h z.1 z.2.1.1 := by
      have hval : Continuous fun z : I × U => z.2.1.1 := by fun_prop
      have hclA : IsClosed {z : I × U | z.2.1.1 ∈ A} := hA.preimage hval
      have hclD : IsClosed {z : I × U | z.2.1.1 ∈ q '' D} := hDc.preimage hval
      rw [← continuousOn_univ, show (univ : Set (I × U)) =
        {z : I × U | z.2.1.1 ∈ A} ∪ {z : I × U | z.2.1.1 ∈ q '' D} from
          (eq_univ_of_forall fun z => z.2.1.2).symm]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hclA hclD
      · exact hval.continuousOn.congr fun z hz => hhA z.1 hz
      · have hkc : ContinuousOn (fun z : I × U => k z.2.1.1) {z | z.2.1.1 ∈ q '' D} :=
          hk.comp hval.continuousOn fun z hz => hz
        have hpos' : ∀ z ∈ {z : I × U | z.2.1.1 ∈ q '' D}, k z.2.1.1 ∈ D ∧ 0 < p (k z.2.1.1) := by
          rintro z ⟨u, hu, hz⟩
          rw [← hz, hkq u hu]
          exact ⟨hu, hpu hu (hz ▸ z.2.2)⟩
        have hcc : ContinuousOn (fun z : I × U => c z.1 (k z.2.1.1)) {z | z.2.1.1 ∈ q '' D} := by
          have hs : Continuous fun z : I × U => (z.1 : ℝ) := by fun_prop
          exact (continuous_const.sub hs).continuousOn.add (hs.continuousOn.mul
            ((hp.comp_continuousOn hkc).inv₀ fun z hz => (hpos' z hz).2.ne'))
        refine (hq.comp (hcc.smul hkc) fun z hz =>
          hcmem z.1 (hpos' z hz).1 (hpos' z hz).2).congr ?_
        rintro z ⟨u, hu, hz⟩
        change h z.1 z.2.1.1 = q (c z.1 (k z.2.1.1) • k z.2.1.1)
        rw [← hz, hD' z.1 hu, hkq u hu]
    let f : C(U, A) := ⟨fun x => ⟨h 1 x.1.1, hone x⟩,
      (hcont.comp (Continuous.prodMk_right (1 : I))).subtype_mk _⟩
    let g : C(A, U) := ⟨fun a => ⟨⟨a, Or.inl a.2⟩, fun h' => hq0 (h' ▸ a.2)⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    let H : ContinuousMap.Homotopy (ContinuousMap.id U) (g.comp f) :=
      { toFun := fun z => ⟨⟨h z.1 z.2.1.1, hX z.1 z.2⟩, hU' z.1 z.2⟩
        continuous_toFun := (hcont.subtype_mk _).subtype_mk _
        map_zero_left := by
          rintro ⟨⟨y, hy | ⟨u, hu, rfl⟩⟩, hx⟩
          · exact Subtype.ext (Subtype.ext (hhA 0 hy))
          · refine Subtype.ext (Subtype.ext ?_)
            change h 0 (q u) = q u
            rw [hD' 0 hu]
            simp [c]
        map_one_left := fun x => rfl }
    have hfg : f.comp g = ContinuousMap.id A := ContinuousMap.ext fun a => Subtype.ext (hhA 1 a.2)
    exact (IsConnBelow.homotopyEquiv_iff
      (⟨f, g, ⟨H.symm⟩, by rw [hfg]⟩ : ↥U ≃ₕ ↥A) _).2 hAm
  · -- the complement of `A` is star-shaped
    obtain ⟨e⟩ := copy V {u | u ∈ D ∧ p u < 1} (fun u hu => hu.1)
      (by
        rintro ⟨y, hy | ⟨u, hu, rfl⟩⟩ hx
        · exact absurd hy hx
        · exact ⟨u, ⟨hu, (hle u hu).lt_of_ne fun h' => hx ((hqA u hu).2 h')⟩, rfl⟩)
      (fun u hu h' => hu.2.ne ((hqA u hu.1).1 h'))
    refine (IsConnBelow.homeomorph_iff e _).2 ?_
    have hstar : StarConvex ℝ 0 {u | u ∈ D ∧ p u < 1} := by
      refine starConvex_zero_iff.2 fun u hu c hc0 hc1 => ?_
      have h1 : c * p u ≤ p u := by nlinarith [hpos u hu.1]
      exact ⟨hmem u hu.1 c hc0 (h1.trans hu.2.le), by rw [hsmul c hc0]; exact h1.trans_lt hu.2⟩
    have := hstar.contractibleSpace ⟨0, h0, by rw [hp0]; norm_num⟩
    exact IsConnBelow.of_contractibleSpace _
  · -- the intersection is a cylinder over the base
    obtain ⟨e⟩ := copy (U ∩ V) {u | u ∈ D ∧ 0 < p u ∧ p u < 1} (fun u hu => hu.1)
      (by
        rintro ⟨y, hy | ⟨u, hu, rfl⟩⟩ hx
        · exact absurd hy hx.2
        · exact ⟨u, ⟨hu, (hpos u hu).lt_of_ne fun h' => hx.1 (by
            change q u = q 0
            rw [hzero u hu h'.symm]), (hle u hu).lt_of_ne fun h' => hx.2 ((hqA u hu).2 h')⟩, rfl⟩)
      (fun u hu => ⟨fun h' => hu.2.1.ne' (by rw [hinj hu.1 h0 h', hp0]),
        fun h' => hu.2.2.ne ((hqA u hu.1).1 h')⟩)
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_cone_base hp hsmul hmem
    exact (IsConnBelow.homotopyEquiv_iff (e.toHomotopyEquiv.trans e') _).2 hL

end Cone

end TopComb.MultiNecklace
