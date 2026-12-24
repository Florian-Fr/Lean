module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.OpenTriad

/-!
# Excision for closed cofibred triads

Let the space `Z` be the union of closed subsets `Z₁`, `Z₂`, let `z₀ ∈ Z₁ ∩ Z₂`, and let the
inclusions `Z₁ ∩ Z₂ → Z₁`, `Z₁ ∩ Z₂ → Z₂` be cofibrations. If these inclusions have the disk
lifting property in the dimensions `1, …, p` and `1, …, q`, then the inclusion of the space of
paths in `Z₂` from `Z₁ ∩ Z₂` to `z₀` into the space of paths in `Z` from `Z₁` to `z₀` has the disk
lifting property in all dimensions `n < p + q` (`TopComb.hasDiskLifting_pathInclusion_of_isClosed`).
This is the excision theorem of Blakers and Massey; there is no condition on path components.

The cofibration property enters through a deformation with a collar
(`TopComb.HasCollarDeformation`), which every closed cofibration has
(`TopComb.hasCollarDeformation_of_hasHomotopyExtensionProperty`). With its help the triad
`(Z; Z₁, Z₂)` is compared with the triad of the double mapping cylinder
`Z₁ × 0 ∪ (Z₁ ∩ Z₂) × [0, 1] ∪ Z₂ × 1 ⊆ Z × [0, 1]` (`TopComb.doubleCollar`), which has open
halves.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

/-! ### Deformations with a collar -/

/-- A deformation `h` of `X` relative to `A` together with a function `v : X → [0, 1]` which is `1`
on `A`, such that `h₁` maps the points with `v ≠ 0` into `A`. -/
def HasCollarDeformation {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ (h : C(I × X, X)) (v : C(X, I)), (∀ x, h (0, x) = x) ∧ (∀ t, ∀ x ∈ A, h (t, x) = x) ∧
    (∀ x ∈ A, v x = 1) ∧ ∀ x, v x ≠ 0 → h (1, x) ∈ A

/-- A retraction of `I × X` onto `0 × X ∪ I × A` gives a deformation with a collar. -/
theorem hasCollarDeformation_of_retraction {X : Type*} [TopologicalSpace X] {A : Set X}
    (r : C(I × X, I × X)) (hr : ∀ p, (r p).1 = 0 ∨ (r p).2 ∈ A)
    (hr' : ∀ p : I × X, p.1 = 0 ∨ p.2 ∈ A → r p = p) : HasCollarDeformation A :=
  ⟨⟨fun p ↦ (r p).2, by fun_prop⟩, ⟨fun x ↦ (r (1, x)).1, by fun_prop⟩,
    fun x ↦ congrArg Prod.snd (hr' (0, x) (.inl rfl)),
    fun t x hx ↦ congrArg Prod.snd (hr' (t, x) (.inr hx)),
    fun x hx ↦ congrArg Prod.fst (hr' (1, x) (.inr hx)),
    fun x hx ↦ (hr (1, x)).resolve_left hx⟩

/-- A closed subset with the homotopy extension property has a deformation with a collar. -/
theorem hasCollarDeformation_of_hasHomotopyExtensionProperty {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) (h : HasHomotopyExtensionProperty A) :
    HasCollarDeformation A := by
  let T : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}
  obtain ⟨R, hR0, hRA⟩ := h.exists_extension_of_isClosed hA (Y := T)
    ⟨fun x ↦ ⟨(0, x), .inl rfl⟩, by fun_prop⟩ ⟨fun p ↦ ⟨(p.1, p.2.1), .inr p.2.2⟩, by fun_prop⟩
    fun _ ↦ rfl
  refine hasCollarDeformation_of_retraction ⟨fun p ↦ (R p).1, by fun_prop⟩ (fun p ↦ (R p).2) ?_
  rintro ⟨t, x⟩ (h | h)
  · obtain rfl : t = 0 := h
    exact congrArg Subtype.val (hR0 x)
  · exact congrArg Subtype.val (hRA t ⟨x, h⟩)

/-! ### Collared triads -/

variable {Z : Type*} [TopologicalSpace Z] {Z₁ Z₂ : Set Z} {z₀ : Z}

/-- A deformation of `Z` which preserves `Z₁` and `Z₂` and fixes the points of `Z₁ ∩ Z₂`, together
with a height function `Z → [0, 1]` which is `< 1` on `Z₁` and `> 0` on `Z₂`, such that at time `1`
the points of `Z₁` of height `> 0` and the points of `Z₂` of height `< 1` are mapped into
`Z₁ ∩ Z₂`. -/
structure CollaredTriad (Z₁ Z₂ : Set Z) where
  /-- The deformation. -/
  deform : C(I × Z, Z)
  /-- The height function. -/
  height : C(Z, I)
  deform_zero : ∀ z, deform (0, z) = z
  deform_of_mem : ∀ t, ∀ z ∈ Z₁ ∩ Z₂, deform (t, z) = z
  deform_left : ∀ t, ∀ z ∈ Z₁, deform (t, z) ∈ Z₁
  deform_right : ∀ t, ∀ z ∈ Z₂, deform (t, z) ∈ Z₂
  height_left : ∀ z ∈ Z₁, height z ≠ 1
  height_right : ∀ z ∈ Z₂, height z ≠ 0
  deform_left_mem : ∀ z ∈ Z₁, height z ≠ 0 → deform (1, z) ∈ Z₂
  deform_right_mem : ∀ z ∈ Z₂, height z ≠ 1 → deform (1, z) ∈ Z₁

/-- A continuous function on the union of two closed sets, given on both sets. -/
theorem exists_glue_isClosed {T W : Type*} [TopologicalSpace T] [TopologicalSpace W] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ) (f : C(A, W)) (g : C(B, W))
    (hfg : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : C(T, W), (∀ x (h : x ∈ A), F x = f ⟨x, h⟩) ∧ ∀ x (h : x ∈ B), F x = g ⟨x, h⟩ := by
  classical
  have hB' : ∀ x, x ∉ A → x ∈ B := fun x hx ↦ (hcov.symm.subset (mem_univ x)).resolve_left hx
  let F : T → W := fun x ↦ if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, hB' x h⟩
  have h1 : ∀ x (h : x ∈ A), F x = f ⟨x, h⟩ := fun x h ↦ dite_eq_left h
  have h2 : ∀ x (h : x ∈ B), F x = g ⟨x, h⟩ := fun x h ↦ by
    by_cases ha : x ∈ A
    · rw [h1 x ha, hfg x ha h]
    · exact dite_eq_right ha
  refine ⟨⟨F, ?_⟩, h1, h2⟩
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · refine continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x ↦ ?_)
    exact (h1 x x.2).symm
  · refine continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun x ↦ ?_)
    exact (h2 x x.2).symm

/-- Closed subsets which cover `Z` and in which the intersection has a deformation with a collar
form a collared triad. -/
theorem nonempty_collaredTriad (hc₁ : IsClosed Z₁) (hc₂ : IsClosed Z₂) (hcov : Z₁ ∪ Z₂ = univ)
    (h₁ : HasCollarDeformation ((↑) ⁻¹' Z₂ : Set Z₁))
    (h₂ : HasCollarDeformation ((↑) ⁻¹' Z₁ : Set Z₂)) : Nonempty (CollaredTriad Z₁ Z₂) := by
  obtain ⟨h, v, h0, hA, hv, hvA⟩ := h₁
  obtain ⟨k, w, k0, kA, kw, kwA⟩ := h₂
  obtain ⟨H, hH₁, hH₂⟩ := exists_glue_isClosed (T := I × Z) (W := Z)
    (hc₁.preimage continuous_snd) (hc₂.preimage continuous_snd)
    (by rw [← preimage_union, hcov, preimage_univ])
    ⟨fun p ↦ (h (p.1.1, ⟨p.1.2, p.2⟩) : Z), by fun_prop⟩
    ⟨fun p ↦ (k (p.1.1, ⟨p.1.2, p.2⟩) : Z), by fun_prop⟩ fun p ha hb ↦ by
      change (h (p.1, ⟨p.2, ha⟩) : Z) = k (p.1, ⟨p.2, hb⟩)
      rw [hA p.1 ⟨p.2, ha⟩ hb, kA p.1 ⟨p.2, hb⟩ ha]
  have hH₁' : ∀ t z (hz : z ∈ Z₁), H (t, z) = h (t, ⟨z, hz⟩) := fun t z hz ↦ hH₁ (t, z) hz
  have hH₂' : ∀ t z (hz : z ∈ Z₂), H (t, z) = k (t, ⟨z, hz⟩) := fun t z hz ↦ hH₂ (t, z) hz
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  obtain ⟨l, hl₁, hl₂⟩ := exists_glue_isClosed (T := Z) (W := I) hc₁ hc₂ hcov
    ⟨fun z ↦ half * v z, by fun_prop⟩ ⟨fun z ↦ σ (half * w z), by fun_prop⟩ fun z ha hb ↦ by
      change half * v ⟨z, ha⟩ = σ (half * w ⟨z, hb⟩)
      rw [hv ⟨z, ha⟩ hb, kw ⟨z, hb⟩ ha]
      refine Subtype.ext ?_
      simp only [mul_one, coe_symm_eq, hhalf]
      norm_num
  have hl₁' : ∀ z (hz : z ∈ Z₁), l z = half * v ⟨z, hz⟩ := hl₁
  have hl₂' : ∀ z (hz : z ∈ Z₂), l z = σ (half * w ⟨z, hz⟩) := hl₂
  have hne : ∀ t : I, half * t ≠ 1 := fun t ht ↦ by
    have h1 := congrArg Subtype.val ht
    simp only [Icc.coe_mul, hhalf, Icc.coe_one] at h1
    linarith [t.2.2]
  refine ⟨{ deform := H, height := l, deform_zero := fun z ↦ ?_, deform_of_mem := fun t z hz ↦ ?_,
            deform_left := fun t z hz ↦ ?_, deform_right := fun t z hz ↦ ?_,
            height_left := fun z hz ↦ ?_, height_right := fun z hz ↦ ?_,
            deform_left_mem := fun z hz hne' ↦ ?_, deform_right_mem := fun z hz hne' ↦ ?_ }⟩
  · rcases hcov.symm.subset (mem_univ z) with hz | hz
    · rw [hH₁' 0 z hz, h0]
    · rw [hH₂' 0 z hz, k0]
  · rw [hH₁' t z hz.1, hA t ⟨z, hz.1⟩ hz.2]
  · rw [hH₁' t z hz]
    exact Subtype.coe_prop _
  · rw [hH₂' t z hz]
    exact Subtype.coe_prop _
  · rw [hl₁' z hz]
    exact hne _
  · rw [hl₂' z hz]
    exact fun h ↦ hne (w ⟨z, hz⟩) (symm_eq_zero.1 h)
  · rw [hH₁' 1 z hz]
    refine hvA ⟨z, hz⟩ fun h ↦ hne' ?_
    rw [hl₁' z hz, h, mul_zero]
  · rw [hH₂' 1 z hz]
    refine kwA ⟨z, hz⟩ fun h ↦ hne' ?_
    rw [hl₂' z hz, h, mul_zero, symm_zero]

/-! ### The double mapping cylinder of a triad -/

variable (Z₁ Z₂) in
/-- The double mapping cylinder `Z₁ × 0 ∪ (Z₁ ∩ Z₂) × [0, 1] ∪ Z₂ × 1`, as a subspace of
`Z × [0, 1]`. -/
def doubleCollar : Set (Z × I) :=
  {p | (p.1 ∈ Z₁ ∨ p.2 ≠ 0) ∧ (p.1 ∈ Z₂ ∨ p.2 ≠ 1) ∧ (p.1 ∈ Z₁ ∩ Z₂ ∨ p.2 = 0 ∨ p.2 = 1)}

variable (Z₁ Z₂) in
/-- The part of height `< 1` of the double mapping cylinder. -/
def collarLeft : Set (doubleCollar Z₁ Z₂) := {p | p.1.2 ≠ 1}

variable (Z₁ Z₂) in
/-- The part of height `> 0` of the double mapping cylinder. -/
def collarRight : Set (doubleCollar Z₁ Z₂) := {p | p.1.2 ≠ 0}

theorem isOpen_collarLeft : IsOpen (collarLeft Z₁ Z₂) :=
  isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)

theorem isOpen_collarRight : IsOpen (collarRight Z₁ Z₂) :=
  isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)

omit [TopologicalSpace Z] in
theorem collarLeft_union_collarRight : collarLeft Z₁ Z₂ ∪ collarRight Z₁ Z₂ = univ :=
  eq_univ_of_forall fun p ↦ by
    by_cases h : p.1.2 = 1
    · exact .inr fun h0 ↦ zero_ne_one (h0.symm.trans h)
    · exact .inl h

omit [TopologicalSpace Z] in
theorem fst_mem_of_mem_collarLeft {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarLeft Z₁ Z₂) :
    p.1.1 ∈ Z₁ := by
  rcases p.2.2.2 with h | h | h
  · exact h.1
  · exact p.2.1.resolve_right fun h' ↦ h' h
  · exact (hp h).elim

omit [TopologicalSpace Z] in
theorem fst_mem_of_mem_collarRight {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarRight Z₁ Z₂) :
    p.1.1 ∈ Z₂ := by
  rcases p.2.2.2 with h | h | h
  · exact h.2
  · exact (hp h).elim
  · exact p.2.2.1.resolve_right fun h' ↦ h' h

/-- The projection of the double mapping cylinder to `Z`. -/
def collarProj : C(doubleCollar Z₁ Z₂, Z) := ⟨fun p ↦ p.1.1, by fun_prop⟩

namespace CollaredTriad

variable (c : CollaredTriad Z₁ Z₂)

/-- A point of `Z` is moved by the deformation at time `1` into the double mapping cylinder. -/
theorem lift_mem (hcov : Z₁ ∪ Z₂ = univ) (z : Z) :
    (c.deform (1, z), c.height z) ∈ doubleCollar Z₁ Z₂ := by
  rcases hcov.symm.subset (mem_univ z) with hz | hz
  · refine ⟨.inl (c.deform_left 1 z hz), .inr (c.height_left z hz), ?_⟩
    by_cases h : c.height z = 0
    · exact .inr (.inl h)
    · exact .inl ⟨c.deform_left 1 z hz, c.deform_left_mem z hz h⟩
  · refine ⟨.inr (c.height_right z hz), .inl (c.deform_right 1 z hz), ?_⟩
    by_cases h : c.height z = 1
    · exact .inr (.inr h)
    · exact .inl ⟨c.deform_right_mem z hz h, c.deform_right 1 z hz⟩

/-- The map `z ↦ (h₁(z), height z)` from `Z` to the double mapping cylinder. -/
def lift (hcov : Z₁ ∪ Z₂ = univ) : C(Z, doubleCollar Z₁ Z₂) :=
  ⟨fun z ↦ ⟨(c.deform (1, z), c.height z), c.lift_mem hcov z⟩, by fun_prop⟩

/-- The deformation of `Z`, applied to the first coordinate of the double mapping cylinder. -/
def firstMove : C(I × doubleCollar Z₁ Z₂, doubleCollar Z₁ Z₂) :=
  ⟨fun p ↦ ⟨(c.deform (p.1, p.2.1.1), p.2.1.2), p.2.2.1.imp (c.deform_left _ _) id,
    p.2.2.2.1.imp (c.deform_right _ _) id,
    p.2.2.2.2.imp (fun h ↦ by rwa [c.deform_of_mem _ _ h]) id⟩, by fun_prop⟩

/-- The interpolation between two heights. -/
def heightSegment (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * a + s * b, convex_Icc (0 : ℝ) 1 a.2 b.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩

theorem continuous_heightSegment :
    Continuous fun p : I × (I × I) ↦ heightSegment p.1 p.2.1 p.2.2 :=
  Continuous.subtype_mk (by fun_prop) _

theorem heightSegment_zero (a b : I) : heightSegment 0 a b = a :=
  Subtype.ext (by simp [heightSegment])

theorem heightSegment_one (a b : I) : heightSegment 1 a b = b :=
  Subtype.ext (by simp [heightSegment])

theorem heightSegment_ne_one {a b : I} (s : I) (ha : a ≠ 1) (hb : b ≠ 1) :
    heightSegment s a b ≠ 1 := fun h ↦ by
  have ha' : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 fun h ↦ ha (Subtype.ext h)
  have hb' : (b : ℝ) < 1 := lt_of_le_of_ne b.2.2 fun h ↦ hb (Subtype.ext h)
  have := convex_Iio (𝕜 := ℝ) (1 : ℝ) ha' hb' (by linarith [s.2.2] : 0 ≤ 1 - (s : ℝ)) s.2.1
    (by ring)
  exact absurd (congrArg Subtype.val h) (ne_of_lt this)

theorem heightSegment_ne_zero {a b : I} (s : I) (ha : a ≠ 0) (hb : b ≠ 0) :
    heightSegment s a b ≠ 0 := fun h ↦ by
  have ha' : 0 < (a : ℝ) := lt_of_le_of_ne a.2.1 fun h ↦ ha (Subtype.ext h.symm)
  have hb' : 0 < (b : ℝ) := lt_of_le_of_ne b.2.1 fun h ↦ hb (Subtype.ext h.symm)
  have := convex_Ioi (𝕜 := ℝ) (0 : ℝ) ha' hb' (by linarith [s.2.2] : 0 ≤ 1 - (s : ℝ)) s.2.1
    (by ring)
  exact absurd (congrArg Subtype.val h) (ne_of_gt this)

theorem secondMove_mem (s : I) (p : doubleCollar Z₁ Z₂) :
    (c.deform (1, p.1.1), heightSegment s p.1.2 (c.height p.1.1)) ∈ doubleCollar Z₁ Z₂ := by
  rcases p.2.2.2 with h | h | h
  · rw [c.deform_of_mem 1 _ h]
    exact ⟨.inl h.1, .inl h.2, .inl h⟩
  · have hz : p.1.1 ∈ Z₁ := p.2.1.resolve_right fun h' ↦ h' h
    by_cases h0 : c.height p.1.1 = 0
    · have : heightSegment s p.1.2 (c.height p.1.1) = 0 := by
        rw [h, h0]
        exact Subtype.ext (by simp [heightSegment])
      rw [this]
      exact ⟨.inl (c.deform_left 1 _ hz), .inr zero_ne_one, .inr (.inl rfl)⟩
    · have h1 : c.deform (1, p.1.1) ∈ Z₁ ∩ Z₂ :=
        ⟨c.deform_left 1 _ hz, c.deform_left_mem _ hz h0⟩
      exact ⟨.inl h1.1, .inl h1.2, .inl h1⟩
  · have hz : p.1.1 ∈ Z₂ := p.2.2.1.resolve_right fun h' ↦ h' h
    by_cases h0 : c.height p.1.1 = 1
    · have : heightSegment s p.1.2 (c.height p.1.1) = 1 := by
        rw [h, h0]
        exact Subtype.ext (by simp [heightSegment])
      rw [this]
      exact ⟨.inr one_ne_zero, .inl (c.deform_right 1 _ hz), .inr (.inr rfl)⟩
    · have h1 : c.deform (1, p.1.1) ∈ Z₁ ∩ Z₂ :=
        ⟨c.deform_right_mem _ hz h0, c.deform_right 1 _ hz⟩
      exact ⟨.inl h1.1, .inl h1.2, .inl h1⟩

/-- The deformation of the double mapping cylinder which adjusts the heights. -/
def secondMove : C(I × doubleCollar Z₁ Z₂, doubleCollar Z₁ Z₂) :=
  ⟨fun p ↦ ⟨(c.deform (1, p.2.1.1), heightSegment p.1 p.2.1.2 (c.height p.2.1.1)),
    c.secondMove_mem p.1 p.2⟩, by
      have := continuous_heightSegment.comp (by fun_prop :
        Continuous fun p : I × doubleCollar Z₁ Z₂ ↦ (p.1, (p.2.1.2, c.height p.2.1.1)))
      exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop) this) _⟩

theorem firstMove_left (s : I) {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarLeft Z₁ Z₂) :
    c.firstMove (s, p) ∈ collarLeft Z₁ Z₂ := hp

theorem firstMove_right (s : I) {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarRight Z₁ Z₂) :
    c.firstMove (s, p) ∈ collarRight Z₁ Z₂ := hp

theorem secondMove_left (s : I) {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarLeft Z₁ Z₂) :
    c.secondMove (s, p) ∈ collarLeft Z₁ Z₂ :=
  heightSegment_ne_one s hp (c.height_left _ (fst_mem_of_mem_collarLeft hp))

theorem secondMove_right (s : I) {p : doubleCollar Z₁ Z₂} (hp : p ∈ collarRight Z₁ Z₂) :
    c.secondMove (s, p) ∈ collarRight Z₁ Z₂ :=
  heightSegment_ne_zero s hp (c.height_right _ (fst_mem_of_mem_collarRight hp))

/-- The double mapping cylinder is deformed through itself, preserving both halves, to the image
of `Z`. -/
def collarHomotopy (hcov : Z₁ ∪ Z₂ = univ) :
    (ContinuousMap.id (doubleCollar Z₁ Z₂)).Homotopy ((c.lift hcov).comp collarProj) :=
  ContinuousMap.Homotopy.trans (f₁ := ⟨fun p ↦ c.firstMove (1, p), by fun_prop⟩)
    ⟨c.firstMove, fun p ↦ Subtype.ext (Prod.ext (c.deform_zero _) rfl), fun _ ↦ rfl⟩
    ⟨c.secondMove, fun p ↦ Subtype.ext (Prod.ext rfl (heightSegment_zero _ _)),
      fun p ↦ Subtype.ext (Prod.ext rfl (heightSegment_one _ _))⟩

theorem collarHomotopy_left (hcov : Z₁ ∪ Z₂ = univ) (s : I) {p : doubleCollar Z₁ Z₂}
    (hp : p ∈ collarLeft Z₁ Z₂) : c.collarHomotopy hcov (s, p) ∈ collarLeft Z₁ Z₂ := by
  rw [collarHomotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [c.firstMove_left _ hp, c.secondMove_left _ hp]

theorem collarHomotopy_right (hcov : Z₁ ∪ Z₂ = univ) (s : I) {p : doubleCollar Z₁ Z₂}
    (hp : p ∈ collarRight Z₁ Z₂) : c.collarHomotopy hcov (s, p) ∈ collarRight Z₁ Z₂ := by
  rw [collarHomotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [c.firstMove_right _ hp, c.secondMove_right _ hp]

include c in
/-- The disk lifting property of `Z₁ ∩ Z₂ → Z₁` passes to the lower half of the double mapping
cylinder. -/
theorem hasDiskLifting_collarLeft (hcov : Z₁ ∪ Z₂ = univ) {k : ℕ}
    (h : HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₂ : Set Z₁)) k) :
    HasDiskLifting (ContinuousMap.subtypeVal
      ((↑) ⁻¹' collarRight Z₁ Z₂ : Set (collarLeft Z₁ Z₂))) k := by
  let j : C(collarLeft Z₁ Z₂, Z₁) :=
    ⟨fun p ↦ ⟨p.1.1.1, fst_mem_of_mem_collarLeft p.2⟩, by fun_prop⟩
  let i : C(((↑) ⁻¹' collarRight Z₁ Z₂ : Set (collarLeft Z₁ Z₂)), ((↑) ⁻¹' Z₂ : Set Z₁)) :=
    ⟨fun p ↦ ⟨j p.1, fst_mem_of_mem_collarRight p.2⟩, by fun_prop⟩
  let s : C(Z₁, collarLeft Z₁ Z₂) :=
    ⟨fun z ↦ ⟨c.lift hcov z, c.height_left z z.2⟩, by fun_prop⟩
  let r : C(((↑) ⁻¹' Z₂ : Set Z₁), ((↑) ⁻¹' collarRight Z₁ Z₂ : Set (collarLeft Z₁ Z₂))) :=
    ⟨fun z ↦ ⟨s z.1, c.height_right _ z.2⟩, by fun_prop⟩
  let K : C(I × collarLeft Z₁ Z₂, collarLeft Z₁ Z₂) :=
    ⟨fun p ↦ ⟨c.collarHomotopy hcov (p.1, p.2.1), c.collarHomotopy_left hcov p.1 p.2.2⟩,
      by fun_prop⟩
  exact h.of_homotopyRetract i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    ⟨⟨fun p ↦ ⟨K (p.1, p.2.1), c.collarHomotopy_right hcov p.1 p.2.2⟩, by fun_prop⟩,
      fun p ↦ Subtype.ext (Subtype.ext ((c.collarHomotopy hcov).apply_zero _)),
      fun p ↦ Subtype.ext (Subtype.ext ((c.collarHomotopy hcov).apply_one _))⟩
    ⟨K, fun p ↦ Subtype.ext ((c.collarHomotopy hcov).apply_zero _),
      fun p ↦ Subtype.ext ((c.collarHomotopy hcov).apply_one _)⟩ fun _ _ ↦ rfl

include c in
/-- The disk lifting property of `Z₁ ∩ Z₂ → Z₂` passes to the upper half of the double mapping
cylinder. -/
theorem hasDiskLifting_collarRight (hcov : Z₁ ∪ Z₂ = univ) {k : ℕ}
    (h : HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₁ : Set Z₂)) k) :
    HasDiskLifting (ContinuousMap.subtypeVal
      ((↑) ⁻¹' collarLeft Z₁ Z₂ : Set (collarRight Z₁ Z₂))) k := by
  let j : C(collarRight Z₁ Z₂, Z₂) :=
    ⟨fun p ↦ ⟨p.1.1.1, fst_mem_of_mem_collarRight p.2⟩, by fun_prop⟩
  let i : C(((↑) ⁻¹' collarLeft Z₁ Z₂ : Set (collarRight Z₁ Z₂)), ((↑) ⁻¹' Z₁ : Set Z₂)) :=
    ⟨fun p ↦ ⟨j p.1, fst_mem_of_mem_collarLeft p.2⟩, by fun_prop⟩
  let s : C(Z₂, collarRight Z₁ Z₂) :=
    ⟨fun z ↦ ⟨c.lift hcov z, c.height_right z z.2⟩, by fun_prop⟩
  let r : C(((↑) ⁻¹' Z₁ : Set Z₂), ((↑) ⁻¹' collarLeft Z₁ Z₂ : Set (collarRight Z₁ Z₂))) :=
    ⟨fun z ↦ ⟨s z.1, c.height_left _ z.2⟩, by fun_prop⟩
  let K : C(I × collarRight Z₁ Z₂, collarRight Z₁ Z₂) :=
    ⟨fun p ↦ ⟨c.collarHomotopy hcov (p.1, p.2.1), c.collarHomotopy_right hcov p.1 p.2.2⟩,
      by fun_prop⟩
  exact h.of_homotopyRetract i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    ⟨⟨fun p ↦ ⟨K (p.1, p.2.1), c.collarHomotopy_left hcov p.1 p.2.2⟩, by fun_prop⟩,
      fun p ↦ Subtype.ext (Subtype.ext ((c.collarHomotopy hcov).apply_zero _)),
      fun p ↦ Subtype.ext (Subtype.ext ((c.collarHomotopy hcov).apply_one _))⟩
    ⟨K, fun p ↦ Subtype.ext ((c.collarHomotopy hcov).apply_zero _),
      fun p ↦ Subtype.ext ((c.collarHomotopy hcov).apply_one _)⟩ fun _ _ ↦ rfl

end CollaredTriad

/-- A continuous family of maps `(X, A, B) → (Y, A', B')` induces a continuous family of maps of
the spaces of paths. -/
def pathsFromToFamily {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] (F : C(T × X, Y)) {A B : Set X} {A' B' : Set Y}
    (hA : ∀ t, ∀ x ∈ A, F (t, x) ∈ A') (hB : ∀ t, ∀ x ∈ B, F (t, x) ∈ B') :
    C(T × PathsFromTo A B, PathsFromTo A' B') :=
  pathsCurry ⟨fun p ↦ F (p.2.1, p.2.2.1 p.1), F.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_pathsFromTo_eval (continuous_snd.comp continuous_snd) continuous_fst))⟩
    (fun p ↦ hA _ _ p.2.2.1) fun p ↦ hB _ _ p.2.2.2

@[simp]
theorem pathsFromToFamily_apply {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] (F : C(T × X, Y)) {A B : Set X} {A' B' : Set Y}
    (hA : ∀ t, ∀ x ∈ A, F (t, x) ∈ A') (hB : ∀ t, ∀ x ∈ B, F (t, x) ∈ B') (t : T)
    (w : PathsFromTo A B) (s : I) :
    (pathsFromToFamily F hA hB (t, w)).1 s = F (t, w.1 s) := rfl

/-- **Excision for collared triads.** Let `Z = Z₁ ∪ Z₂` be a collared triad, let `z₀ ∈ Z₁ ∩ Z₂`, and
let the inclusions of `Z₁ ∩ Z₂` into `Z₁` and `Z₂` have the disk lifting property in the dimensions
`1, …, p` and `1, …, q`. Then the inclusion of the space of paths in `Z₂` from `Z₁ ∩ Z₂` to `z₀`
into the space of paths in `Z` from `Z₁` to `z₀` has the disk lifting property in every dimension
`n < p + q`. -/
theorem CollaredTriad.hasDiskLifting_pathInclusion (c : CollaredTriad Z₁ Z₂)
    (hcov : Z₁ ∪ Z₂ = univ) (h₁ : z₀ ∈ Z₁) (h₂ : z₀ ∈ Z₂) {p q n : ℕ}
    (hp : ∀ k, 1 ≤ k → k ≤ p → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₂ : Set Z₁)) k)
    (hq : ∀ k, 1 ≤ k → k ≤ q → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₁ : Set Z₂)) k)
    (hn : n < p + q) : HasDiskLifting (pathInclusion Z₁ Z₂ h₂) n := by
  let m₀ : doubleCollar Z₁ Z₂ := c.lift hcov z₀
  have hm₁ : m₀ ∈ collarLeft Z₁ Z₂ := c.height_left z₀ h₁
  have hm₂ : m₀ ∈ collarRight Z₁ Z₂ := c.height_right z₀ h₂
  have hfix : ∀ t, c.deform (t, z₀) = z₀ := fun t ↦ c.deform_of_mem t z₀ ⟨h₁, h₂⟩
  have hO := hasDiskLifting_pathInclusion_of_isOpen isOpen_collarLeft isOpen_collarRight
    collarLeft_union_collarRight hm₁ hm₂
    (fun k hk hk' ↦ c.hasDiskLifting_collarLeft hcov (hp k hk hk'))
    (fun k hk hk' ↦ c.hasDiskLifting_collarRight hcov (hq k hk hk')) hn
  let l₂ : C(Z₂, collarRight Z₁ Z₂) :=
    ⟨fun z ↦ ⟨c.lift hcov z, c.height_right z z.2⟩, by fun_prop⟩
  let p₂ : C(collarRight Z₁ Z₂, Z₂) :=
    ⟨fun z ↦ ⟨collarProj z.1, fst_mem_of_mem_collarRight z.2⟩, by fun_prop⟩
  let D₂ : C(I × Z₂, Z₂) := ⟨fun z ↦ ⟨c.deform (z.1, z.2), c.deform_right _ _ z.2.2⟩, by fun_prop⟩
  let i : C(PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)},
      PathsFromTo ((↑) ⁻¹' collarLeft Z₁ Z₂ : Set (collarRight Z₁ Z₂))
        {(⟨m₀, hm₂⟩ : collarRight Z₁ Z₂)}) :=
    pathsFromToMap l₂ (fun z hz ↦ c.height_left z hz) fun z hz ↦ by
      obtain rfl : z = ⟨z₀, h₂⟩ := hz
      rfl
  let j : C(PathsFromTo Z₁ {z₀}, PathsFromTo (collarLeft Z₁ Z₂) {m₀}) :=
    pathsFromToMap (c.lift hcov) (fun z hz ↦ c.height_left z hz) fun z hz ↦ by
      obtain rfl : z = z₀ := hz
      rfl
  let r : C(PathsFromTo ((↑) ⁻¹' collarLeft Z₁ Z₂ : Set (collarRight Z₁ Z₂))
        {(⟨m₀, hm₂⟩ : collarRight Z₁ Z₂)},
      PathsFromTo ((↑) ⁻¹' Z₁ : Set Z₂) {(⟨z₀, h₂⟩ : Z₂)}) :=
    pathsFromToMap p₂ (fun z hz ↦ fst_mem_of_mem_collarLeft hz) fun z hz ↦ by
      obtain rfl : z = ⟨m₀, hm₂⟩ := hz
      exact Subtype.ext (hfix 1)
  let s : C(PathsFromTo (collarLeft Z₁ Z₂) {m₀}, PathsFromTo Z₁ {z₀}) :=
    pathsFromToMap collarProj (fun z hz ↦ fst_mem_of_mem_collarLeft hz) fun z hz ↦ by
      obtain rfl : z = m₀ := hz
      exact hfix 1
  refine hO.of_homotopyRetract i j r s (fun _ ↦ rfl) (fun _ ↦ rfl)
    ⟨pathsFromToFamily D₂ (fun t z hz ↦ c.deform_left t z hz) fun t z hz ↦ ?_,
      fun w ↦ pathsFromTo_ext fun t ↦ Subtype.ext (c.deform_zero _), fun _ ↦ rfl⟩
    ⟨pathsFromToFamily c.deform c.deform_left fun t z hz ↦ ?_,
      fun w ↦ pathsFromTo_ext fun t ↦ c.deform_zero _, fun _ ↦ rfl⟩ fun _ _ ↦ rfl
  · obtain rfl : z = ⟨z₀, h₂⟩ := hz
    exact Subtype.ext (hfix t)
  · obtain rfl : z = z₀ := hz
    exact hfix t

/-- **The excision theorem of Blakers and Massey for closed triads.** Let `Z` be the union of closed
subsets `Z₁`, `Z₂`, let the inclusions of `Z₁ ∩ Z₂` into `Z₁` and into `Z₂` be cofibrations which
have the disk lifting property in the dimensions `1, …, p` and `1, …, q`, and let `z₀ ∈ Z₁ ∩ Z₂`.
Then the inclusion of the space of paths in `Z₂` from `Z₁ ∩ Z₂` to `z₀` into the space of paths in
`Z` from `Z₁` to `z₀` has the disk lifting property in every dimension `n < p + q`. -/
theorem hasDiskLifting_pathInclusion_of_isClosed (hc₁ : IsClosed Z₁) (hc₂ : IsClosed Z₂)
    (hcov : Z₁ ∪ Z₂ = univ) (hh₁ : HasCollarDeformation ((↑) ⁻¹' Z₂ : Set Z₁))
    (hh₂ : HasCollarDeformation ((↑) ⁻¹' Z₁ : Set Z₂)) (h₁ : z₀ ∈ Z₁) (h₂ : z₀ ∈ Z₂) {p q n : ℕ}
    (hp : ∀ k, 1 ≤ k → k ≤ p → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₂ : Set Z₁)) k)
    (hq : ∀ k, 1 ≤ k → k ≤ q → HasDiskLifting (ContinuousMap.subtypeVal ((↑) ⁻¹' Z₁ : Set Z₂)) k)
    (hn : n < p + q) : HasDiskLifting (pathInclusion Z₁ Z₂ h₂) n :=
  (nonempty_collaredTriad hc₁ hc₂ hcov hh₁ hh₂).some.hasDiskLifting_pathInclusion hcov h₁ h₂ hp hq
    hn

end TopComb
