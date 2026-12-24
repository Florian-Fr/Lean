module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.Gram
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.KnotSpaceCollar
public import Mathlib.Analysis.Complex.Tietze

/-!
# The `U(n)`- and `Sp(n)`-spaces of families of Gram matrices

Let `K` be `ℂ` or `ℍ`, `n = r + 2`, `E = ℝ ⊕ K` and let `C = {(r, w) | |w| ≤ r} ⊆ ℝ × E` be the cone
of Gram matrices of pairs of vectors of `Kⁿ`. A map `S : X → C` defines the `U_n(K)`-space

  `W(S) = {(x, M) | M ∈ Kⁿ × Kⁿ, γ(M) = S(x)}`

over `X` (`TopComb.UnitaryKnot.GramSpace`, `TopComb.UnitaryKnot.gramSpaceOver`). Let `j : B → X` be
the inclusion of the boundary and `A ⊆ B`. The orbit structure of Exercise V.6 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 294, is `U_n/U_n` on
`A`, `U_n/U_{n-1}` on `B - A` and `U_n/U_{n-2}` off `B` (`TopComb.UnitaryKnot.knotStructure`). It is
the orbit structure of `W(S)` when `S` is a Gram family for `A ⊆ B`
(`TopComb.UnitaryKnot.IsGramFamily`): `r = 0` on `A`, `|w| = r > 0` on `B - A` and `|w| < r` off
`B`. The angle of such a family is the map `w/r : B - A → S(E)` (`TopComb.UnitaryKnot.gramAngle`).
Every map `B - A → S(E)` is an angle (`TopComb.UnitaryKnot.exists_isGramFamily`).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix unitInterval

namespace TopComb

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ} {X : Type} [TopologicalSpace X]

/-! ### The space `W(S)` -/

variable (r) in
/-- The map `X → (Kⁿ × Kⁿ)/U_n(K)` of a family of Gram matrices. -/
def gramOrbitMap (S : C(X, gramCone K)) : C(X, orbitRel.Quotient (Un K r) (Pair K r)) :=
  ⟨fun x => (gramHomeomorph K r).symm (S x),
    (gramHomeomorph K r).symm.continuous.comp S.continuous⟩

variable (r) in
/-- **The `U_n(K)`-space `W(S)`** of a family `S : X → C` of Gram matrices: the pairs `(x, M)` with
`γ(M) = S(x)`. -/
abbrev GramSpace (S : C(X, gramCone K)) : Type :=
  Pullback (gramOrbitMap r S)

namespace GramSpace

variable {S : C(X, gramCone K)}

theorem pairGram_snd (p : GramSpace r S) :
    pairGram (Pullback.snd _ p) = S (Pullback.fst _ p) := by
  have h := congrArg (fun q => (gramHomeomorph K r q : ℝ × ESpace K)) (Pullback.apply_fst p)
  simp only [gramOrbitMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- The point `(x, M)` of `W(S)`. -/
def mk (x : X) (M : Pair K r) (h : pairGram M = S x) : GramSpace r S :=
  Pullback.mk x M (by
    apply (gramHomeomorph K r).injective
    refine Subtype.ext ?_
    simp only [gramOrbitMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    exact h.symm)

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {f : Z → X} {M : Z → Pair K r}
    (hf : Continuous f) (hM : Continuous M) (h : ∀ z, pairGram (M z) = S (f z)) :
    Continuous fun z => (mk (f z) (M z) (h z) : GramSpace r S) :=
  (hf.prodMk hM).subtype_mk _

instance [T2Space X] : T2Space (GramSpace r S) :=
  inferInstanceAs (T2Space (Subtype fun _ : X × (Vec K r × Vec K r) => _))

end GramSpace

/-- **`W(S)` as a `U_n(K)`-space over `X`**, with the orbit types of the Gram matrices `S(x)`. -/
def gramSpaceOver {τ : X → OrbitType (Un K r)} (S : C(X, gramCone K))
    (hτ : ∀ x, τ x = coneStructure r (S x : ℝ × ESpace K)) : SpaceOver τ (GramSpace r S) where
  homeo := Pullback.orbitHomeomorph _
  orbitStructure_homeo q := by
    rw [Pullback.orbitStructure_eq, orbitStructure_eq_coneStructure, hτ]
    exact congrArg (fun p : gramCone K => coneStructure r (p : ℝ × ESpace K))
      ((gramHomeomorph K r).apply_symm_apply _).symm

theorem gramSpaceOver_proj {τ : X → OrbitType (Un K r)} {S : C(X, gramCone K)}
    (hτ : ∀ x, τ x = coneStructure r (S x : ℝ × ESpace K)) (p : GramSpace r S) :
    (gramSpaceOver S hτ).proj p = Pullback.fst _ p :=
  rfl

/-! ### Families of Gram matrices -/

variable {B : Type} [TopologicalSpace B] {j : C(B, X)} {A : Set B} {S S' : C(X, gramCone K)}

open Classical in
variable (K r) in
/-- **The orbit structure of Exercise V.6** (Bredon, *Introduction to Compact Transformation
Groups*, p. 294): `U_n/U_n` on `A`, `U_n/U_{n-1}` on `B - A` and `U_n/U_{n-2}` off `B`, for the
inclusion `j : B → X`. -/
def knotStructure (j : C(B, X)) (A : Set B) (x : X) : OrbitType (Un K r) :=
  if x ∈ j '' A then OrbitType.mk ⊤
  else if x ∈ range j then OrbitType.mk (stabOne K r)
  else OrbitType.mk (stabTwo K r)

/-- **A family of Gram matrices `(r, w)` with the strata `A ⊆ B`**: `r = 0` on `A`, `|w| = r > 0`
on `B - A` and `|w| < r` off `B`. -/
structure IsGramFamily (j : C(B, X)) (A : Set B) (S : C(X, gramCone K)) : Prop where
  zero : ∀ b ∈ A, (S (j b)).1.1 = 0
  pos : ∀ b ∉ A, 0 < (S (j b)).1.1
  boundary : ∀ b, ‖(S (j b)).1.2‖ = (S (j b)).1.1
  interior : ∀ x ∉ range j, ‖(S x).1.2‖ < (S x).1.1

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
/-- The orbit type of `W(S)` for a Gram family `S`. -/
theorem IsGramFamily.knotStructure_eq (h : IsGramFamily j A S) (x : X) :
    knotStructure K r j A x = coneStructure r (S x : ℝ × ESpace K) := by
  unfold knotStructure
  split_ifs with h₁ h₂
  · obtain ⟨b, hb, rfl⟩ := h₁
    rw [coneStructure_zero (h.zero b hb)]
  · obtain ⟨b, rfl⟩ := h₂
    rw [coneStructure_boundary (h.pos b fun hb => h₁ ⟨b, hb, rfl⟩) (h.boundary b)]
  · rw [coneStructure_interior (h.interior x h₂)]

/-- **The space of a Gram family** as a space over `X` with the orbit structure of Exercise V.6. -/
abbrev IsGramFamily.spaceOver (h : IsGramFamily j A S) :
    SpaceOver (knotStructure K r j A) (GramSpace r S) :=
  gramSpaceOver S h.knotStructure_eq

variable (K) in
/-- The unit sphere of `E = ℝ ⊕ K`, of dimension `d`. -/
abbrev ESphere : Type := sphere (0 : ESpace K) 1

/-- **The angle `w/r : B - A → S(E)`** of a family of Gram matrices. -/
def gramAngle (h : IsGramFamily j A S) : C(↥Aᶜ, ESphere K) where
  toFun b := ⟨(S (j b)).1.1⁻¹ • (S (j b)).1.2, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (h.pos b b.2).le, h.boundary b,
      inv_mul_cancel₀ (h.pos b b.2).ne'])⟩
  continuous_toFun := by
    have h₁ : Continuous fun b : ↥Aᶜ => (S (j b)).1 :=
      continuous_subtype_val.comp (S.continuous.comp (j.continuous.comp continuous_subtype_val))
    exact (((continuous_fst.comp h₁).inv₀ fun b => (h.pos b b.2).ne').smul
      (continuous_snd.comp h₁)).subtype_mk _

omit [StarRing K] [UnitaryScalars K] in
theorem coe_gramAngle (h : IsGramFamily j A S) (b : ↥Aᶜ) :
    (gramAngle h b : ESpace K) = (S (j b)).1.1⁻¹ • (S (j b)).1.2 :=
  rfl

omit [StarRing K] [UnitaryScalars K] in
theorem IsGramFamily.eq_smul_angle (h : IsGramFamily j A S) (b : ↥Aᶜ) :
    (S (j b) : ℝ × ESpace K) = ((S (j b)).1.1, (S (j b)).1.1 • (gramAngle h b : ESpace K)) := by
  refine Prod.ext rfl ?_
  rw [coe_gramAngle, smul_smul, mul_inv_cancel₀ (h.pos b b.2).ne', one_smul]

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
/-- **Families pulled back along maps preserving the strata.** -/
theorem IsGramFamily.comap (h : IsGramFamily j A S) {T B' : Type} [TopologicalSpace T]
    [TopologicalSpace B'] {j' : C(B', T)} {A' : Set B'} (f : C(T, X)) (β : C(B', B))
    (hf : ∀ b, f (j' b) = j (β b)) (hA : ∀ b, b ∈ A' ↔ β b ∈ A)
    (hB : ∀ t, f t ∈ range j → t ∈ range j') : IsGramFamily j' A' (S.comp f) where
  zero b hb := by
    change (S (f _)).1.1 = 0
    rw [hf]
    exact h.zero _ ((hA b).1 hb)
  pos b hb := by
    change 0 < (S (f _)).1.1
    rw [hf]
    exact h.pos _ fun h' => hb ((hA b).2 h')
  boundary b := by
    change ‖(S (f _)).1.2‖ = (S (f _)).1.1
    rw [hf]
    exact h.boundary _
  interior t ht := h.interior _ fun h' => ht (hB t h')

/-- **Every map `B - A → S(E)` is the angle of a family of Gram matrices**, for closed subsets
`A ⊆ B` of a metrizable space. -/
theorem exists_isGramFamily [MetrizableSpace X] (hj : IsClosedEmbedding j) (hA : IsClosed A)
    (g : C(↥Aᶜ, ESphere K)) : ∃ (S : C(X, gramCone K)) (h : IsGramFamily j A S),
      gramAngle h = g := by
  classical
  have hA' : IsClosed (j '' A) := hj.isClosedMap _ hA
  have hmem : ∀ b, j b ∈ j '' A ↔ b ∈ A := fun b => hj.injective.mem_set_image
  obtain ⟨α, hα⟩ := BoundaryCollar.exists_eq_zero_iff hA'
  obtain ⟨β, hβ⟩ := BoundaryCollar.exists_eq_zero_iff hj.isClosed_range
  -- extend `g` over `X - A`, with values in the ball
  let i : ↥Aᶜ → ↥(j '' A)ᶜ := fun b => ⟨j b, fun h => b.2 ((hmem b).1 h)⟩
  have hi : IsClosedEmbedding i := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      (hj.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have : range i = Subtype.val ⁻¹' range j := by
      ext x
      refine ⟨fun ⟨y, hy⟩ => hy ▸ mem_range_self _, fun ⟨b, hb⟩ => ⟨⟨b, fun h => x.2 ?_⟩, ?_⟩⟩
      · rw [← hb]
        exact (hmem b).2 h
      · exact Subtype.ext hb
    rw [this]
    exact hj.isClosed_range.preimage continuous_subtype_val
  obtain ⟨w, hw₁, hw⟩ : ∃ w : C(↥(j '' A)ᶜ, ESpace K), (∀ x, ‖w x‖ ≤ 1) ∧ ∀ x, w (i x) = g x := by
    let g' : C(↥Aᶜ, closedBall (0 : ESpace K) 1) :=
      ⟨fun x => ⟨g x, sphere_subset_closedBall (g x).2⟩, by fun_prop⟩
    obtain ⟨G, hG⟩ := g'.exists_extension hi
    exact ⟨⟨fun x => (G x).1, by fun_prop⟩, fun x => mem_closedBall_zero_iff.1 (G x).2,
      fun x => congrArg Subtype.val (ContinuousMap.congr_fun hG x)⟩
  let q : X → ℝ := fun x => (α x : ℝ) / (1 + β x)
  have hβ1 : ∀ x, 0 < 1 + (β x : ℝ) := fun x => add_pos_of_pos_of_nonneg one_pos (β x).2.1
  have hq : ∀ x, 0 ≤ q x := fun x => div_nonneg (α x).2.1 (hβ1 x).le
  have hqα : ∀ x, q x ≤ α x := fun x => div_le_self (α x).2.1 (by linarith [(β x).2.1])
  have hqc : Continuous q := Continuous.div (by fun_prop) (by fun_prop) fun x => (hβ1 x).ne'
  let W : X → ESpace K := fun x => if h : x ∈ j '' A then 0 else q x • w ⟨x, h⟩
  have hW₀ : ∀ x ∈ j '' A, W x = 0 := fun x h => dite_eq_left h
  have hW₁ : ∀ x (h : x ∉ j '' A), W x = q x • w ⟨x, h⟩ := fun x h => dite_eq_right h
  have hWn : ∀ x, ‖W x‖ ≤ q x := fun x => by
    by_cases h : x ∈ j '' A
    · rw [hW₀ x h, norm_zero]
      exact hq x
    · rw [hW₁ x h, norm_smul, Real.norm_of_nonneg (hq x)]
      exact mul_le_of_le_one_right (hq x) (hw₁ _)
  have hαc : Continuous fun x => (α x : ℝ) := by fun_prop
  have hWc : Continuous W := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x ∈ j '' A
    · rw [ContinuousAt, hW₀ x h]
      refine squeeze_zero_norm (fun y => (hWn y).trans (hqα y)) ?_
      have := hαc.tendsto x
      rwa [(hα x).2 h, Icc.coe_zero] at this
    · refine ContinuousOn.continuousAt (s := (j '' A)ᶜ) ?_ (hA'.isOpen_compl.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((hqc.comp continuous_subtype_val).smul w.continuous).congr fun y => (hW₁ y y.2).symm
  have hαpos : ∀ x ∉ j '' A, 0 < (α x : ℝ) := fun x h =>
    lt_of_le_of_ne (α x).2.1 fun h' => h ((hα x).1 (Subtype.ext h'.symm))
  let S : C(X, gramCone K) := ⟨fun x => ⟨(α x, W x), (hWn x).trans (hqα x)⟩,
    (hαc.prodMk hWc).subtype_mk _⟩
  have hWB : ∀ b : ↥Aᶜ, W (j b) = (α (j b) : ℝ) • (g b : ESpace K) := fun b => by
    have h0 : (β (j b) : ℝ) = 0 := congrArg Subtype.val ((hβ _).2 (mem_range_self _))
    rw [hW₁ (j b) fun h => b.2 ((hmem b).1 h), ← hw b]
    change ((α (j b) : ℝ) / (1 + β (j b))) • _ = _
    rw [h0, add_zero, div_one]
  have hS : IsGramFamily j A S :=
    { zero := fun b hb => congrArg Subtype.val ((hα _).2 ((hmem b).2 hb))
      pos := fun b hb => hαpos _ fun h => hb ((hmem b).1 h)
      boundary := fun b => by
        change ‖W (j b)‖ = α (j b)
        by_cases h : b ∈ A
        · rw [hW₀ _ ((hmem b).2 h), norm_zero, (hα _).2 ((hmem b).2 h), Icc.coe_zero]
        · rw [hWB ⟨b, h⟩, norm_smul, mem_sphere_zero_iff_norm.1 (g ⟨b, h⟩).2, mul_one,
            Real.norm_of_nonneg (α _).2.1]
      interior := fun x hx => by
        have h : x ∉ j '' A := fun h => hx (image_subset_range _ _ h)
        have h1 : 0 < (β x : ℝ) :=
          lt_of_le_of_ne (β x).2.1 fun h' => hx ((hβ x).1 (Subtype.ext h'.symm))
        exact (hWn x).trans_lt (div_lt_self (hαpos x h) (by linarith)) }
  refine ⟨S, hS, ContinuousMap.ext fun b => Subtype.ext ?_⟩
  rw [coe_gramAngle]
  change (α (j b) : ℝ)⁻¹ • W (j b) = _
  rw [hWB b, smul_smul, inv_mul_cancel₀ (hαpos _ fun h => b.2 ((hmem b).1 h)).ne', one_smul]

end UnitaryKnot

end TopComb
