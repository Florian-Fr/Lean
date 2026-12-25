module

public import TopComb.GCW.HopfTheoremLie.Gluing
public import TopComb.GCW.RelSubcomplex

/-!
# Attaching one orbit type relative to an invariant subspace

Let `G` be a compact group, `A` an invariant subspace of a `G`-space `X` and `𝔉` a closed family of
subgroups. We extend `G`-maps from `A ∪ X(𝔉)` to `A ∪ X(𝔉 ∪ (H))` as in T. tom Dieck,
*Transformation Groups*, I(7.4), where only the points outside `A` matter. This is used for the
relative form of the equivariant Hopf theorem in A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, Remark 5.5.

* `TopComb.isotropyTypesOff`: the isotropy groups of the points of `X ∖ A`.
* `TopComb.exists_glue_fixedPoints_of_invariant`: a `G`-map on a closed invariant subspace `S` and a
  `WH`-map on `X^H` that agree on `S^H` have a common extension to `S ∪ G X^H`, if the points of
  `X^H ∖ S` have the isotropy group `H`.
* `TopComb.IsGHomotopyOnSet.exists_union_fixedPoints`: extension of homotopies.
* `TopComb.RelGCWComplex.isSubcomplex_union_isotropyIn`: for a relative `G`-complex `(X, A)` the set
  `A ∪ X(𝔉)` is a subcomplex.
* `TopComb.isotropyTypesOff_induction`: induction over the orbit types of `X ∖ A`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]

variable (G) in
/-- The set `Iso(X ∖ A)` of the isotropy groups of the points of `X` outside `A`. -/
def isotropyTypesOff (A : Set X) : Set (Subgroup G) :=
  {H | ∃ x ∉ A, MulAction.stabilizer G x = H}

theorem isotropyTypesOff_subset (A : Set X) : isotropyTypesOff G A ⊆ isotropyTypes G X :=
  fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩

theorem isotropyTypesOff_empty : isotropyTypesOff G (∅ : Set X) = isotropyTypes G X :=
  Subset.antisymm (isotropyTypesOff_subset ∅) fun _ ⟨x, hx⟩ ↦ ⟨x, notMem_empty x, hx⟩

/-! ### Induction over the orbit types -/

section Induction

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Induction over the orbit types of `X ∖ A`** for an invariant subspace `A`. A property of
subspaces of `X` which holds for `A`, and holds for `A ∪ X(𝔉 ∪ (H))` if it holds for `A ∪ X(𝔉)`,
where `H` is the isotropy group of a point of `X ∖ A`, `H` is outside the closed family `𝔉`, and all
larger subgroups belong to `𝔉`, holds for `X`. -/
theorem isotropyTypesOff_induction {A : Set X} (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (hiso : ∀ H ∈ isotropyTypesOff G A, IsClosed (H : Set G))
    (hfin : (orbitTypeOf G '' Aᶜ).Finite) {P : Set X → Prop} (h0 : P A)
    (step : ∀ (𝔉 : Set (Subgroup G)) (H : Subgroup G), IsClosedFamily 𝔉 →
      H ∈ isotropyTypesOff G A → H ∉ 𝔉 → (∀ L, H < L → L ∈ 𝔉) → P (A ∪ isotropyIn 𝔉) →
      P (A ∪ isotropyIn (addClass 𝔉 H))) : P univ := by
  let Z : SubMulAction G X := ⟨Aᶜ, fun g x hx h ↦ hx (by simpa using hA g⁻¹ _ h)⟩
  have hst (z : Z) : MulAction.stabilizer G z = MulAction.stabilizer G (z : X) :=
    SubMulAction.stabilizer_of_subMul z
  have hot (z : Z) : orbitTypeOf G z = orbitTypeOf G (z : X) := congrArg OrbitType.mk (hst z)
  have hi (𝔉 : Set (Subgroup G)) :
      A ∪ (↑) '' (isotropyIn (X := Z) 𝔉) = A ∪ isotropyIn (X := X) 𝔉 := by
    ext x
    refine or_congr_right' fun hx ↦ ⟨?_, fun h ↦ ⟨⟨x, hx⟩, ?_, rfl⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact (congrArg (· ∈ 𝔉) (hst z)).mp hz
    · exact (congrArg (· ∈ 𝔉) (hst ⟨x, hx⟩)).mpr h
  have hiso' {H : Subgroup G} (h : H ∈ isotropyTypes G Z) : H ∈ isotropyTypesOff G A := by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, z.2, (hst z).symm.trans hz⟩
  have key : P (A ∪ (↑) '' (univ : Set Z)) := by
    refine isotropyIn_induction (X := Z) (P := fun S ↦ P (A ∪ (↑) '' S))
      (fun H hH ↦ hiso H (hiso' hH)) (hfin.subset ?_) isClosedFamily_empty ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨z, z.2, (hot z).symm⟩
    · have : isotropyIn (X := Z) (∅ : Set (Subgroup G)) = ∅ := rfl
      rwa [this, image_empty, union_empty]
    · intro 𝔉 H h𝔉 _ hH hH1 hH2 hP
      rw [hi] at hP ⊢
      exact step 𝔉 H h𝔉 (hiso' hH) hH1 hH2 hP
  convert key
  refine (eq_univ_of_forall fun x ↦ ?_).symm
  by_cases hx : x ∈ A
  · exact .inl hx
  · exact .inr ⟨⟨x, hx⟩, mem_univ _, rfl⟩

end Induction

/-! ### Gluing -/

variable (X) in
/-- The set `G X^H` of the points which are fixed by a conjugate of `H`. -/
def translatesOfFixed (H : Subgroup G) : Set X := {x | ∃ g : G, g⁻¹ • x ∈ MulAction.fixedPoints H X}

/-- `A ∪ X(𝔉 ∪ (H)) = (A ∪ X(𝔉)) ∪ G X^H`. -/
theorem union_isotropyIn_addClass {𝔉 : Set (Subgroup G)} {H : Subgroup G} (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (A : Set X) :
    A ∪ isotropyIn (X := X) (addClass 𝔉 H) = A ∪ isotropyIn 𝔉 ∪ translatesOfFixed X H := by
  rw [union_assoc]
  exact congrArg (A ∪ ·) (ext (mem_isotropyIn_addClass_iff h𝔉 hH'))

/-- `S = A ∪ X(𝔉)` meets `X^H` in `(A ∪ X^{>H})^H`, if `𝔉` contains the subgroups larger than `H`
and not `H`. -/
theorem preimage_union_isotropyIn {𝔉 : Set (Subgroup G)} {H : Subgroup G} (hH : H ∉ 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (A : Set X) :
    ((↑) ⁻¹' (A ∪ isotropyIn (X := X) 𝔉) : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' (A ∪ fixedAbove H X) := by
  rw [← isotropyIn_inter_fixedPoints hH hH']
  ext x
  exact or_congr_right ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul G X] [ContinuousSMul G Y] {S : Set X} {H : Subgroup G}

/-- **Gluing over one orbit type** (tom Dieck I(7.4)) for a compact group `G`. Let `S` be a closed
invariant subspace of `X` such that the points of `X^H ∖ S` have the isotropy group `H`. Let `φ` be
a `G`-map on `S` and `ψ` a `WH`-map on `X^H` which agree on `S^H`, both with a parameter in `T`.
They have a common extension to a `G`-map on `S ∪ G X^H`. -/
theorem exists_glue_fixedPoints_of_invariant [IsTopologicalGroup G] {T : Type} [TopologicalSpace T]
    (hS : IsClosed S) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)
    (hst : ∀ x ∈ MulAction.fixedPoints H X, x ∉ S → MulAction.stabilizer G x = H)
    (hF : IsClosed (MulAction.fixedPoints H X))
    (φ : T × X → Y) (hφ : ContinuousOn φ (univ ×ˢ S))
    (hφG : ∀ (g : G) t, ∀ x ∈ S, φ (t, g • x) = g • φ (t, x))
    (ψ : C(T × MulAction.fixedPoints H X, MulAction.fixedPoints H Y))
    (hψ : ∀ (w : NormalizerQuotient H) t x, ψ (t, w • x) = w • ψ (t, x))
    (hφψ : ∀ t (x : MulAction.fixedPoints H X), (x : X) ∈ S → φ (t, x) = ψ (t, x)) :
    ∃ F : T × X → Y, ContinuousOn F (univ ×ˢ (S ∪ translatesOfFixed X H)) ∧
      (∀ (g : G) t, ∀ x ∈ S ∪ translatesOfFixed X H, F (t, g • x) = g • F (t, x)) ∧
      (∀ t, ∀ x ∈ S, F (t, x) = φ (t, x)) ∧
      ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := by
  classical
  have hSi (g : G) (x : X) : g • x ∈ S ↔ x ∈ S :=
    ⟨fun h ↦ by simpa using hSG g⁻¹ _ h, hSG g x⟩
  let F : T × X → Y := fun p ↦
    if p.2 ∈ S then φ p
    else if h : ∃ g : G, g⁻¹ • p.2 ∈ MulAction.fixedPoints H X then
      h.choose • (ψ (p.1, ⟨_, h.choose_spec⟩) : Y)
    else φ p
  have hF1 : ∀ t, ∀ x ∈ S, F (t, x) = φ (t, x) := fun t x hx ↦ ite_eq_left hx
  have hF2 : ∀ (g : G) t (y : MulAction.fixedPoints H X),
      F (t, g • (y : X)) = g • (ψ (t, y) : Y) := by
    intro g t y
    by_cases hy : (y : X) ∈ S
    · rw [hF1 _ _ (hSG g _ hy), hφG g t _ hy, hφψ t y hy]
    · have h1 : g • (y : X) ∉ S := fun h ↦ hy ((hSi g _).1 h)
      have h2 : ∃ g' : G, g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X :=
        ⟨g, by rw [inv_smul_smul]; exact y.2⟩
      have h3 : F (t, g • (y : X)) = h2.choose • (ψ (t, ⟨_, h2.choose_spec⟩) : Y) :=
        (ite_eq_right h1).trans (dite_eq_left h2)
      rw [h3]
      suffices h : ∀ (g' : G) (h4 : g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X),
          g' • (ψ (t, ⟨_, h4⟩) : Y) = g • (ψ (t, y) : Y) from h _ h2.choose_spec
      intro g' h4
      have e1 := hst _ y.2 hy
      have e2 := hst _ h4 fun h ↦ h1 ((hSi _ _).1 h)
      have hn : g'⁻¹ * g ∈ Subgroup.normalizer (H : Set G) := by
        rw [smul_smul] at e2
        refine Subgroup.mem_normalizer_iff.2 fun h ↦ ?_
        conv_lhs => rw [← e1, MulAction.mem_stabilizer_iff]
        conv_rhs => rw [← e2, MulAction.mem_stabilizer_iff, ← mul_smul, inv_mul_cancel_right,
          mul_smul (g'⁻¹ * g) h, smul_left_cancel_iff]
      have h5 := congrArg Subtype.val
        (hψ ((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) t y)
      have h6 : (((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • y) =
          (⟨_, h4⟩ : MulAction.fixedPoints H X) := Subtype.ext (mul_smul _ _ _)
      rw [h6] at h5
      rw [h5]
      change g' • (g'⁻¹ * g) • (ψ (t, y) : Y) = _
      rw [mul_smul, smul_inv_smul]
  have hF3 : ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := fun t x ↦ by
    have := hF2 1 t x
    rwa [one_smul, one_smul] at this
  refine ⟨F, ?_, ?_, hF1, hF3⟩
  · let m : G × T × MulAction.fixedPoints H X → T × X := fun p ↦ (p.2.1, p.1 • (p.2.2 : X))
    have hm : IsClosedMap m := isClosedMap_smul_fixedPoints X H hF T
    have hFm : Continuous (F ∘ m) := by
      rw [show F ∘ m = fun p ↦ p.1 • (ψ p.2 : Y) from funext fun p ↦ hF2 p.1 p.2.1 p.2.2]
      fun_prop
    have hr : (univ ×ˢ translatesOfFixed X H : Set (T × X)) = range m := by
      ext p
      refine (and_iff_right (mem_univ _)).trans ⟨?_, ?_⟩
      · rintro ⟨g, hg⟩
        exact ⟨(g, p.1, ⟨_, hg⟩), Prod.ext rfl (smul_inv_smul g p.2)⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.1, by
          change q.1⁻¹ • q.1 • (q.2.2 : X) ∈ _
          rw [inv_smul_smul]
          exact q.2.2.2⟩
    rw [prod_union, hr]
    refine ContinuousOn.union_of_isClosed (hφ.congr fun p hp ↦ hF1 p.1 p.2 hp.2) ?_
      (isClosed_univ.prod hS) hm.isClosed_range
    refine (continuousOn_iff_isClosed).2 fun C hC ↦
      ⟨m '' ((F ∘ m) ⁻¹' C), hm _ (hC.preimage hFm), ?_⟩
    ext p
    constructor
    · rintro ⟨hp, q, rfl⟩
      exact ⟨⟨q, hp, rfl⟩, q, rfl⟩
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨hq, hp⟩
  · rintro g t x (h | ⟨g', h⟩)
    · rw [hF1 _ _ h, hF1 _ _ (hSG g _ h), hφG g t x h]
    · have h1 := hF2 g' t ⟨_, h⟩
      have h2 := hF2 (g * g') t ⟨_, h⟩
      rw [mul_smul, smul_inv_smul] at h2
      rw [smul_inv_smul] at h1
      rw [h2, h1, mul_smul]

/-! ### Homotopies on an invariant subspace -/

variable {f₀ f₁ : GMap G X Y}

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- A `G`-homotopy between the restrictions of `f₀` and `f₁` to a subspace `S`. -/
structure IsGHomotopyOnSet (f₀ f₁ : GMap G X Y) (S : Set X) (h : I × X → Y) : Prop where
  continuousOn : ContinuousOn h (univ ×ˢ S)
  map_smul : ∀ (g : G) t, ∀ x ∈ S, h (t, g • x) = g • h (t, x)
  map_zero : ∀ x ∈ S, h (0, x) = f₀.1 x
  map_one : ∀ x ∈ S, h (1, x) = f₁.1 x

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
theorem IsGHomotopyOnSet.mem_fixedPoints {h : I × X → Y} (hh : IsGHomotopyOnSet f₀ f₁ S h) (t : I)
    {x : X} (hx : x ∈ S) (hx' : x ∈ MulAction.fixedPoints H X) :
    h (t, x) ∈ MulAction.fixedPoints H Y := by
  intro l
  have h1 := hh.map_smul l t x hx
  rw [show (l : G) • x = x from hx' l] at h1
  exact h1.symm

/-- **Extension of homotopies over one orbit type.** Let `S` be a closed invariant subspace such
that the points of `X^H ∖ S` have the isotropy group `H`. A `G`-homotopy on `S` extends to
`S ∪ G X^H` if its restriction to `S^H` extends to a `WH`-homotopy on `X^H`. -/
theorem IsGHomotopyOnSet.exists_union_fixedPoints [IsTopologicalGroup G]
    (hS : IsClosed S) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)
    (hst : ∀ x ∈ MulAction.fixedPoints H X, x ∉ S → MulAction.stabilizer G x = H)
    (hF : IsClosed (MulAction.fixedPoints H X)) {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₀ f₁ S h)
    (hex : ∀ h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y,
      ContinuousOn h' (univ ×ˢ ((↑) ⁻¹' S)) →
      (∀ (w : NormalizerQuotient H) t, ∀ x ∈ ((↑) ⁻¹' S : Set _), h' (t, w • x) = w • h' (t, x)) →
      (∀ x ∈ ((↑) ⁻¹' S : Set _), h' (0, x) = f₀.fixed H x) →
      (∀ x ∈ ((↑) ⁻¹' S : Set _), h' (1, x) = f₁.fixed H x) →
      (∀ t, ∀ x : MulAction.fixedPoints H X, (x : X) ∈ S → (h' (t, x) : Y) = h (t, x)) →
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f₀.fixed H x) ∧ (∀ x, F (1, x) = f₁.fixed H x) ∧
        ∀ t, ∀ x ∈ ((↑) ⁻¹' S : Set _), F (t, x) = h' (t, x)) :
    ∃ h', IsGHomotopyOnSet f₀ f₁ (S ∪ translatesOfFixed X H) h' ∧
      ∀ t, ∀ x ∈ S, h' (t, x) = h (t, x) := by
  classical
  let h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ S then ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H p.2
  have hv (t : I) (x : MulAction.fixedPoints H X) (hx : (x : X) ∈ S) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left hx)
  obtain ⟨F, hF', hF0, hF1, hFh⟩ := hex h' (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (hh.continuousOn.comp (f := fun p : I × MulAction.fixedPoints H X ↦ (p.1, (p.2 : X)))
        (by fun_prop) fun p hp ↦ hp).congr fun p hp ↦ hv p.1 p.2 hp.2) (by
      intro w t x hx
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hv t _ (hSG (n : G) _ hx)).trans ?_)
      exact (hh.map_smul n t x hx).trans (congrArg _ (hv t x hx).symm))
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans (hh.map_zero x hx)))
    (fun x hx ↦ Subtype.ext ((hv 1 x hx).trans (hh.map_one x hx))) hv
  obtain ⟨E, hEc, hEG, hEh, hEF⟩ := exists_glue_fixedPoints_of_invariant hS hSG hst
    hF h hh.continuousOn hh.map_smul F hF'
    fun t x hx ↦ (hv t x hx).symm.trans (congrArg Subtype.val (hFh t x hx).symm)
  have hE (t : I) (f : GMap G X Y) (hf : ∀ x ∈ S, h (t, x) = f.1 x)
      (hf' : ∀ x, F (t, x) = f.fixed H x) (x : X) (hx : x ∈ S ∪ translatesOfFixed X H) :
      E (t, x) = f.1 x := by
    rcases hx with hx' | ⟨g, hg⟩
    · exact (hEh t x hx').trans (hf x hx')
    · have h1 : g⁻¹ • x ∈ S ∪ translatesOfFixed X H := .inr ⟨1, by rwa [inv_one, one_smul]⟩
      have h2 := hEG g t _ h1
      have h3 : E (t, g⁻¹ • x) = f.1 (g⁻¹ • x) :=
        (hEF t ⟨_, hg⟩).trans (congrArg Subtype.val (hf' ⟨_, hg⟩))
      rw [h3, ← f.2, smul_inv_smul] at h2
      exact h2
  exact ⟨E, ⟨hEc, hEG, hE 0 f₀ hh.map_zero hF0, hE 1 f₁ hh.map_one hF1⟩, hEh⟩

/-! ### Subcomplexes -/

omit [CompactSpace G] [ContinuousSMul G X] in
/-- **The subcomplex `A ∪ X(𝔉)`** of a relative `G`-complex `(X, A)`, for a closed family `𝔉`
(compare tom Dieck II(1.12)). -/
theorem RelGCWComplex.isSubcomplex_union_isotropyIn {A : Set X}
    (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) :
    K.IsSubcomplex (A ∪ isotropyIn 𝔉) A where
  subset := subset_univ _
  inter_base := inter_eq_right.2 subset_union_left
  isClosed_base := K.isClosed_base
  smul_mem g x hx := hx.imp (K.smul_mem_base g) (mem_isotropyIn_smul_iff h𝔉 g x).2
  closedCell_subset n j hj := by
    obtain ⟨y, hy, hyA⟩ := hj
    have hy' : y ∈ isotropyIn (X := X) 𝔉 :=
      hyA.resolve_left (disjoint_left.1 (K.disjoint_openCell_base n j) hy)
    obtain ⟨g, x, hx, rfl⟩ := hy
    have h1 := (mem_isotropyIn_smul_iff h𝔉 g _).1 hy'
    -- the isotropy group of the cell lies in `𝔉`
    have hH : K.isotropy n j ∈ 𝔉 := by
      refine h𝔉.mono _ h1 _ fun l hl ↦ ?_
      have hl' : l • (K.cells n).charMap j x = (1 : G) • (K.cells n).charMap j x := by
        rw [one_smul]
        exact hl
      obtain ⟨-, -, h3⟩ := (K.cells n).injective hx hx hl'
      simpa using inv_mem h3
    rintro _ ⟨⟨g', x'⟩, rfl⟩
    exact .inr ((mem_isotropyIn_smul_iff h𝔉 g' _).2 (h𝔉.mono _ hH _ fun l hl ↦
      (K.cells n).smul_charMap j l hl x'))

end TopComb
