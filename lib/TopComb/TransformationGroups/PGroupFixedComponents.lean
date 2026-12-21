module

public import TopComb.Cech.SmithNeighborhoods
public import TopComb.Cech.ClcInfinity
public import TopComb.TransformationGroups.OddOrderFixed
public import TopComb.TransformationGroups.OnePointAction
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

/-!
# Components of fixed sets of `p`-groups meet a compact set: Theorem IV.10.4

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.10.4 (pp. 220–221): for a
compact Lie group `G` acting locally smoothly on an orientable `n`-manifold `M` of finite type
there is a compact set `K ⊆ M` meeting every component of the fixed set `M^P` of every finite
`p`-group `P ⊆ G`, for all primes `p` at once.

The proof works in `M⁺` with a sequence `M⁺ = C₀ ⊇ C₁ ⊇ ⋯` of compact invariant neighborhoods of
`∞` such that `Ȟ*(Cₖ, ∞; 𝔽_p) → Ȟ*(Cₖ₊₁, ∞; 𝔽_p)` vanishes for all `k` and `p`
(`Cech.exists_smul_subset_subsetRestrict_eq_zero`, Lemma IV.10.1 and Corollary IV.10.2). For a
closed set `F ⊆ M` write `F⁺ = F ∪ {∞} ⊆ M⁺` (`TopComb.onePointInsert`).

* `Cech.cohomologyMap_eq_zero_of_eq_comp`: a map that factors through a map inducing zero in
  cohomology induces zero.
* `TopComb.onePointRetract`, `TopComb.continuousOn_onePointRetract`: for `E ⊆ W ⊆ M` with `E`
  closed and relatively open in `W`, the retraction `W⁺ → E⁺` sending `W − E` to `∞`.
* `TopComb.subsetRestrict_inter_fixedPoints_onePoint_eq_zero`: **Lemma IV.10.3** for a group of
  prime order acting on a locally Euclidean space (`Cech.restrict_inter_fixedPoints_eq_zero` with
  the vanishing of `Ȟ^{>n}` of compact subsets of `M⁺`).
* `TopComb.subsetRestrict_onePointInsert_fixedPoints_eq_zero`: the step of the book, Lemma IV.10.3
  for a normal subgroup `H ⊴ G` of index `p`: if the restrictions `Ȟ*(Cₐ ∩ F_H⁺) →
  Ȟ*(C_b ∩ F_H⁺)` vanish for `b ≥ a + L`, where `F_H` is a `G`-invariant closed set of `M^H`, then
  the restrictions `Ȟ*(Cₐ ∩ F⁺) → Ȟ*(C_b ∩ F⁺)` vanish for `b ≥ a + (n + 1) L` and every
  closed set `F` of `F_H ∩ M^G` that is open in `M^G`.
* `TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero`: by induction along a
  normal series with factors of order `p`, for a finite `p`-group `P` acting locally smoothly on
  `M` and the component `F` of `M^P` through a point, of dimension `r`, the restrictions
  `Ȟ*(Cₐ ∩ F⁺) → Ȟ*(C_b ∩ F⁺)` vanish for `b ≥ a + (n + 1)^(n − r)`. The steps at which the
  dimension does not drop do not change the component.
* `TopComb.exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty`: **Theorem IV.10.4**.
  If `F ⊆ C_{(n+1)ⁿ}`, the identity of `Ȟʳ(F⁺, ∞; 𝔽_p)` vanishes, while this group is `𝔽_p` as `F`
  is orientable for `p` odd (Theorem IV.2.1) and `𝔽₂`-orientable for `p = 2`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction Filter
open scoped Pointwise OnePoint

namespace TopComb

universe u v w

/-! ### Factoring maps -/

section Factor

/-- **A map factoring through a zero map induces zero**: if `f = h ∘ k ∘ l` and `k` induces zero on
`Ȟⁿ`, so does `f`. -/
theorem Cech.cohomologyMap_eq_zero_of_eq_comp {X₁ X₂ X₃ X₄ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace X₄] {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (n : ℕ) {l : X₁ → X₂} {k : X₂ → X₃} {h : X₃ → X₄} {f : X₁ → X₄}
    {A₁ : Set X₁} {A₂ : Set X₂} {A₃ : Set X₃} {A₄ : Set X₄} (hl : Continuous l)
    (hk : Continuous k) (hh : Continuous h) (hf : Continuous f) (hA₁ : A₁ ⊆ l ⁻¹' A₂)
    (hA₂ : A₂ ⊆ k ⁻¹' A₃) (hA₃ : A₃ ⊆ h ⁻¹' A₄) (hA : A₁ ⊆ f ⁻¹' A₄) (hfe : f = h ∘ k ∘ l)
    (hk0 : Cech.cohomologyMap (G := PUnit.{1}) .rel M n hk (fun _ _ => rfl) hA₂ = 0) :
    Cech.cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hA = 0 := by
  subst hfe
  have c₁ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (hf := hk.comp hl) (hfe := fun _ _ => rfl) (hg := hh) (hge := fun _ _ => rfl) (hgf := hf)
    (hgfe := fun _ _ => rfl) (hAB := fun _ hx => hA₂ (hA₁ hx)) (hBC := hA₃) (hAC := hA)
  have c₂ := Cech.cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (hf := hl) (hfe := fun _ _ => rfl) (hg := hk) (hge := fun _ _ => rfl) (hgf := hk.comp hl)
    (hgfe := fun _ _ => rfl) (hAB := hA₁) (hBC := hA₂) (hAC := fun _ hx => hA₂ (hA₁ hx))
  rw [c₁, c₂, hk0, Limits.zero_comp, Limits.comp_zero]

end Factor

/-! ### Closed sets with the point at infinity -/

section Insert

variable {X : Type*}

/-- **The set `F⁺ = F ∪ {∞}`** of the one-point compactification `X⁺`. -/
def onePointInsert (F : Set X) : Set (OnePoint X) :=
  insert ∞ (((↑) : X → OnePoint X) '' F)

theorem infty_mem_onePointInsert (F : Set X) : (∞ : OnePoint X) ∈ onePointInsert F :=
  mem_insert _ _

theorem coe_mem_onePointInsert {F : Set X} {x : X} :
    (x : OnePoint X) ∈ onePointInsert F ↔ x ∈ F := by
  simp [onePointInsert]

theorem onePointInsert_mono {F F' : Set X} (h : F ⊆ F') : onePointInsert F ⊆ onePointInsert F' :=
  insert_subset_insert (image_mono h)

theorem onePointInsert_univ : onePointInsert (univ : Set X) = univ := by
  refine eq_univ_of_forall fun z => ?_
  induction z using OnePoint.rec with
  | infty => exact infty_mem_onePointInsert _
  | coe x => exact coe_mem_onePointInsert.2 (mem_univ x)

theorem compl_onePointInsert (F : Set X) :
    (onePointInsert F)ᶜ = ((↑) : X → OnePoint X) '' Fᶜ := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [infty_mem_onePointInsert]
  | coe x => simp [coe_mem_onePointInsert]

theorem isClosed_onePointInsert [TopologicalSpace X] {F : Set X} (hF : IsClosed F) :
    IsClosed (onePointInsert F) := by
  rw [← isOpen_compl_iff, compl_onePointInsert]
  exact OnePoint.isOpen_image_coe.2 hF.isOpen_compl

theorem onePointInsert_inter (F F' : Set X) :
    onePointInsert (F ∩ F') = onePointInsert F ∩ onePointInsert F' := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [infty_mem_onePointInsert]
  | coe x => simp [coe_mem_onePointInsert]

open scoped Classical in
/-- **The retraction `W⁺ → E⁺`** for `E ⊆ W`: the identity on `E⁺`, and `∞` elsewhere. -/
def onePointRetract (E : Set X) (z : OnePoint X) : OnePoint X :=
  if z ∈ onePointInsert E then z else ∞

theorem onePointRetract_of_mem {E : Set X} {z : OnePoint X} (hz : z ∈ onePointInsert E) :
    onePointRetract E z = z :=
  ite_eq_left hz

theorem onePointRetract_mem (E : Set X) (z : OnePoint X) :
    onePointRetract E z ∈ onePointInsert E := by
  unfold onePointRetract
  split_ifs with h
  exacts [h, infty_mem_onePointInsert E]

theorem onePointRetract_infty (E : Set X) : onePointRetract E ∞ = ∞ :=
  onePointRetract_of_mem (infty_mem_onePointInsert E)

theorem onePointRetract_mem_of_mem {E : Set X} {S : Set (OnePoint X)} (hS : ∞ ∈ S) {z : OnePoint X}
    (hz : z ∈ S) : onePointRetract E z ∈ S := by
  unfold onePointRetract
  split_ifs
  exacts [hz, hS]

/-- **The retraction is continuous on `W⁺`** if `E` is closed and every point of `E` has a
neighborhood `O` with `W ∩ O ⊆ E`. -/
theorem continuousOn_onePointRetract [TopologicalSpace X] {E W : Set X} (hEc : IsClosed E)
    (hEo : ∀ x ∈ E, ∃ O ∈ 𝓝 x, W ∩ O ⊆ E) :
    ContinuousOn (onePointRetract E) (onePointInsert W) := by
  intro z _
  induction z using OnePoint.rec with
  | infty =>
    rw [ContinuousWithinAt, onePointRetract_infty]
    intro U hU
    refine mem_nhdsWithin_of_mem_nhds (mem_of_superset hU fun y hy => ?_)
    exact onePointRetract_mem_of_mem (mem_of_mem_nhds hU) hy
  | coe x =>
    have hopen : ∀ {O : Set X}, O ∈ 𝓝 x → ((↑) : X → OnePoint X) '' O ∈ 𝓝 (x : OnePoint X) :=
      fun hO => OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hO
    by_cases hx : x ∈ E
    · obtain ⟨O, hO, hWO⟩ := hEo x hx
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_
        (onePointRetract_of_mem (coe_mem_onePointInsert.2 hx))
      filter_upwards [inter_mem_nhdsWithin (onePointInsert W) (hopen hO)] with y hy
      obtain ⟨hyW, ⟨y', hy', rfl⟩⟩ := hy
      exact onePointRetract_of_mem (coe_mem_onePointInsert.2
        (hWO ⟨coe_mem_onePointInsert.1 hyW, hy'⟩))
    · have hval : onePointRetract E (x : OnePoint X) = ∞ := by
        exact ite_eq_right (fun h => hx (coe_mem_onePointInsert.1 h))
      refine (continuousWithinAt_const (b := (∞ : OnePoint X))).congr_of_eventuallyEq ?_ hval
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen (hEc.isOpen_compl.mem_nhds hx))] with
        y hy
      obtain ⟨y', hy', rfl⟩ := hy
      exact ite_eq_right (fun h => hy' (coe_mem_onePointInsert.1 h))

end Insert

/-! ### One step of the normal series -/

section Step

variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] {n : ℕ}
  (hdim : HasCoveringDimLE (OnePoint M) n) {p : ℕ} [Fact p.Prime] {C : ℕ → Set (OnePoint M)}
  (hCc : ∀ k, IsClosed (C k)) (hCi : ∀ k, ∞ ∈ C k) (hanti : Antitone C) {G : Type w} [Group G]
  [Finite G] [MulAction G M] [ContinuousConstSMul G M] (hCG : ∀ (c : G) k, c • C k ⊆ C k)
  {H : Subgroup G} [H.Normal] (hH : H.index = p) {FH F : Set M} (hFHc : IsClosed FH)
  (hFHG : ∀ c : G, ∀ z ∈ FH, c • z ∈ FH) (hFHH : FH ⊆ fixedPoints H M) (hFc : IsClosed F)
  (hFsub : F ⊆ FH ∩ fixedPoints G M) (hFo : ∀ x ∈ F, ∃ O ∈ 𝓝 x, fixedPoints G M ∩ O ⊆ F)

include hdim hCc hCi hanti hCG hH hFHc hFHG hFHH hFc hFsub hFo in
/-- **The step of Theorem IV.10.4** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.10.4, p. 221): Lemma IV.10.3 for the action of `G/H ≅ ℤ_p` on `(M⁺)^H`. Let
`C₀ ⊇ C₁ ⊇ ⋯` be closed `G`-invariant sets of `M⁺` containing `∞`, where `dim M⁺ ≤ n`, let
`F_H ⊆ M^H` be closed and `G`-invariant, and let the restrictions `Ȟ*(Cₐ ∩ F_H⁺, ∞; 𝔽_p) →
Ȟ*(C_b ∩ F_H⁺, ∞; 𝔽_p)` vanish for `b ≥ a + L`. Then for every closed set `F ⊆ F_H ∩ M^G` that
is open in `M^G`, the restrictions `Ȟ*(Cₐ ∩ F⁺) → Ȟ*(C_b ∩ F⁺)` vanish for
`b ≥ a + (n + 1) L`. -/
theorem subsetRestrict_onePointInsert_fixedPoints_eq_zero {L : ℕ}
    (hz : ∀ a b, a + L ≤ b → ∀ i (h : C b ∩ onePointInsert FH ⊆ C a ∩ onePointInsert FH),
      Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i h = 0)
    (a b : ℕ) (hab : a + (n + 1) * L ≤ b) (i : ℕ)
    (h : C b ∩ onePointInsert F ⊆ C a ∩ onePointInsert F) :
    Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i h = 0 := by
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  set Y := fixedPoints H (OnePoint M)
  have hYc : IsClosed Y := TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hYc.isCompact
  have hFHY : ∀ z ∈ onePointInsert FH, z ∈ Y := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact Cech.infty_mem_fixedPoints_onePoint
    | coe x => exact Cech.coe_mem_fixedPoints_onePoint.2 (hFHH (coe_mem_onePointInsert.1 hz))
  have hFG : ∀ z ∈ onePointInsert F, z ∈ fixedPoints G (OnePoint M) := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact Cech.infty_mem_fixedPoints_onePoint
    | coe x => exact Cech.coe_mem_fixedPoints_onePoint.2 (hFsub (coe_mem_onePointInsert.1 hz)).2
  have hFHinv : ∀ (c : G), ∀ z ∈ onePointInsert FH, c • z ∈ onePointInsert FH := fun c z hz => by
    induction z using OnePoint.rec with
    | infty => rw [onePoint_smul_infty]; exact infty_mem_onePointInsert FH
    | coe x =>
      rw [onePoint_smul_coe]
      exact coe_mem_onePointInsert.2 (hFHG c x (coe_mem_onePointInsert.1 hz))
  -- `G/H` is cyclic of order `p`
  have hQ : Nat.card (G ⧸ H) = p := hH
  have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hQ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ H)
  -- the sets `Dₖ = (C_{a + k L} ∩ F_H⁺)` of `(M⁺)^H`
  let D : ℕ → Set Y := fun k => Subtype.val ⁻¹' (C (a + k * L) ∩ onePointInsert FH)
  have hDc : ∀ k, IsClosed (D k) := fun k =>
    ((hCc _).inter (isClosed_onePointInsert hFHc)).preimage continuous_subtype_val
  have hDinv : ∀ k (q : G ⧸ H), q • D k ⊆ D k := by
    rintro k q _ ⟨y, hy, rfl⟩
    induction q using QuotientGroup.induction_on with | H c => ?_
    exact ⟨hCG c _ ⟨y.1, hy.1, rfl⟩, hFHinv c y.1 hy.2⟩
  have hDmono : ∀ k, D (k + 1) ⊆ D k := fun k y hy =>
    ⟨hanti (by rw [add_mul, one_mul, ← add_assoc]; exact Nat.le_add_right _ _) hy.1, hy.2⟩
  have hA : ∀ q : G ⧸ H, q • (Subtype.val ⁻¹' {∞} : Set Y) ⊆ Subtype.val ⁻¹' {∞} := by
    rintro q _ ⟨y, hy, rfl⟩
    induction q using QuotientGroup.induction_on with | H c => ?_
    change c • (y : OnePoint M) = ∞
    rw [show (y : OnePoint M) = ∞ from hy, onePoint_smul_infty]
  have hAc : IsClosed (Subtype.val ⁻¹' {∞} : Set Y) := isClosed_singleton.preimage
    continuous_subtype_val
  -- the restrictions `Dₖ → Dₖ₊₁` vanish
  have hzero : ∀ k ≤ n, ∀ j, Cech.subsetRestrict (Subtype.val ⁻¹' {∞} : Set Y) 𝔽 j
      (hDmono k) = 0 := by
    intro k _ j
    refine Cech.cohomologyMap_eq_zero_of_eq_comp 𝔽 j
      (l := fun y : ↥(D (k + 1)) => (⟨y.1.1, y.2⟩ : ↥(C (a + (k + 1) * L) ∩ onePointInsert FH)))
      (k := inclusion (inter_subset_inter_left _ (hanti (show a + k * L ≤ a + (k + 1) * L by
        rw [add_mul, one_mul, ← add_assoc]; exact Nat.le_add_right _ _))))
      (h := fun z : ↥(C (a + k * L) ∩ onePointInsert FH) => (⟨⟨z.1, hFHY z.1 z.2.2⟩, z.2⟩ : ↥(D k)))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      (continuous_inclusion _) ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      (continuous_inclusion _) (A₂ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
      (A₃ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
      (A₁ := Subtype.val ⁻¹' (Subtype.val ⁻¹' ({∞} : Set (OnePoint M))))
      (A₄ := Subtype.val ⁻¹' (Subtype.val ⁻¹' ({∞} : Set (OnePoint M))))
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) rfl ?_
    exact hz _ _ (by rw [add_mul, one_mul, ← add_assoc]) j _
  -- vanishing above the dimension
  have hvan : ∀ j, n < j → Subsingleton
      (Cech.cohomology PUnit.{1} (D 0) (Subtype.val ⁻¹' (Subtype.val ⁻¹' {∞})) 𝔽 j) := by
    intro j hj
    have : CompactSpace (D 0) := isCompact_iff_compactSpace.mp (hDc 0).isCompact
    have hd : HasCoveringDimLE (D 0) n := (hDc 0).hasCoveringDimLE (hYc.hasCoveringDimLE hdim)
    exact Cech.subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hd)
      _ 𝔽 hj
  have hle : D (n + 1) ∩ fixedPoints (G ⧸ H) Y ⊆ D 0 ∩ fixedPoints (G ⧸ H) Y :=
    fun y hy => ⟨⟨hanti (by rw [zero_mul, add_zero]; exact Nat.le_add_right _ _) hy.1.1,
      hy.1.2⟩, hy.2⟩
  have H0 := Cech.restrict_inter_fixedPoints_eq_zero hA hAc 𝔽 hQ hg D hDc hDinv hDmono n hzero
    hvan hle i
  -- the retraction `(F_H ∩ M^G)⁺ → F⁺`
  have hρ := continuousOn_onePointRetract (W := FH ∩ fixedPoints G M) hFc fun x hx => by
    obtain ⟨O, hO, hOF⟩ := hFo x hx
    exact ⟨O, hO, fun y hy => hOF ⟨hy.1.2, hy.2⟩⟩
  have hW : ∀ y : ↥(D 0 ∩ fixedPoints (G ⧸ H) Y),
      (y : OnePoint M) ∈ onePointInsert (FH ∩ fixedPoints G M) := fun y => by
    have h₁ : (y.1.1 : OnePoint M) ∈ onePointInsert FH := y.2.1.2
    have h₂ := (mem_fixedPoints_quotient_iff H y.1).1 y.2.2
    rw [onePointInsert_inter]
    refine ⟨h₁, ?_⟩
    induction hy : (y.1.1 : OnePoint M) using OnePoint.rec with
    | infty => exact infty_mem_onePointInsert _
    | coe x => exact coe_mem_onePointInsert.2 (Cech.coe_mem_fixedPoints_onePoint.1 (hy ▸ h₂))
  refine Cech.cohomologyMap_eq_zero_of_eq_comp 𝔽 i
    (l := fun z : ↥(C b ∩ onePointInsert F) => (⟨⟨z.1, hFHY z.1
      (onePointInsert_mono (fun x hx => (hFsub hx).1) z.2.2)⟩,
      ⟨hanti (by omega) z.2.1, onePointInsert_mono (fun x hx => (hFsub hx).1) z.2.2⟩,
      (mem_fixedPoints_quotient_iff H _).2 (hFG z.1 z.2.2)⟩ :
        ↥(D (n + 1) ∩ fixedPoints (G ⧸ H) Y)))
    (k := inclusion hle)
    (h := fun y : ↥(D 0 ∩ fixedPoints (G ⧸ H) Y) => (⟨onePointRetract F y.1.1,
      ⟨onePointRetract_mem_of_mem (hCi a) (hanti (show a ≤ a + 0 * L by omega) y.2.1.1),
        onePointRetract_mem F _⟩⟩ : ↥(C a ∩ onePointInsert F)))
    (((continuous_subtype_val.subtype_mk _).subtype_mk _))
    (continuous_inclusion _)
    ((hρ.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) hW).subtype_mk _)
    (continuous_inclusion h) (A₂ := Subtype.val ⁻¹' (Subtype.val ⁻¹' ({∞} : Set (OnePoint M))))
    (A₃ := Subtype.val ⁻¹' (Subtype.val ⁻¹' ({∞} : Set (OnePoint M))))
    (A₁ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
    (A₄ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M))) (fun _ hx => hx) (fun _ hx => hx)
    (fun y hy => by
      change onePointRetract F y.1.1 = ∞
      rw [show (y.1.1 : OnePoint M) = ∞ from hy, onePointRetract_infty])
    (fun _ hx => hx) ?_ H0
  funext z
  exact Subtype.ext (onePointRetract_of_mem z.2.2).symm

end Step

/-! ### Lemma IV.10.3 on manifolds -/

section Lemma3

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n : ℕ}

/-- **Lemma IV.10.3** (Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.10.3,
pp. 219–220). Let a group `G` of prime order `p` act on a second countable Hausdorff space `M`
that is locally Euclidean of dimension `n`, and let `C₀ ⊇ C₁ ⊇ ⋯` be compact invariant subsets
of `M⁺` such that the restrictions `Ȟ*(Cₖ, ∞; 𝔽_p) → Ȟ*(Cₖ₊₁, ∞; 𝔽_p)` vanish for `k ≤ n`. Then
the restriction `Ȟ*(C₀ ∩ (M⁺)^G, ∞; 𝔽_p) → Ȟ*(C_{n+1} ∩ (M⁺)^G, ∞; 𝔽_p)` vanishes. -/
theorem subsetRestrict_inter_fixedPoints_onePoint_eq_zero (hMe : Cech.IsLocallyEuclidean n M)
    {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) (C : ℕ → Set (OnePoint M)) (hCc : ∀ k, IsCompact (C k))
    (hinv : ∀ k (c : G), c • C k ⊆ C k) (hmono : ∀ k, C (k + 1) ⊆ C k)
    (hzero : ∀ k ≤ n, ∀ j,
      Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) j (hmono k) = 0)
    (hle : C (n + 1) ∩ fixedPoints G (OnePoint M) ⊆ C 0 ∩ fixedPoints G (OnePoint M))
    (j : ℕ) : Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) j hle = 0 := by
  have := hMe.locallyCompactSpace
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  have := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine Cech.restrict_inter_fixedPoints_eq_zero (A := {∞}) (fun c => ?_) isClosed_singleton
    (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg C (fun k => (hCc k).isClosed) hinv hmono n hzero
    (fun i hi => ?_) hle j
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.1 hz]
    rfl
  · have : CompactSpace ↥(C 0) := isCompact_iff_compactSpace.1 (hCc 0)
    have hdim : CoveringDimLE ↥(C 0) n := coveringDimLE_iff_hasCoveringDimLE.2
      ((hCc 0).isClosed.hasCoveringDimLE (coveringDimLE_iff_hasCoveringDimLE.1
        hMe.coveringDimLE_onePoint))
    exact Cech.subsingleton_cohomology_of_coveringDimLE hdim _ _ hi

end Lemma3

/-! ### Components of fixed sets -/

section Components

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

/-- **Components of a fixed set are closed** in a Hausdorff space. -/
theorem isClosed_connectedComponentIn_fixedPoints [T2Space X] [ContinuousConstSMul Γ X] (x : X) :
    IsClosed (connectedComponentIn (fixedPoints Γ X) x) := by
  by_cases hx : x ∈ fixedPoints Γ X
  · rw [connectedComponentIn_eq_image hx]
    exact (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := Γ)
      (X := X)).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- **Components of the fixed set of a locally smooth action are open in the fixed set**: every
point `y` of the component `F` of `X^Γ` through `x` has a neighborhood `O` with
`X^Γ ∩ O ⊆ F`. -/
theorem IsLocallySmooth.exists_nhds_inter_fixedPoints_subset [TopologicalSpace Γ]
    (hX : IsLocallySmooth Γ X) {x : X} (hx : x ∈ fixedPoints Γ X) :
    ∀ y ∈ connectedComponentIn (fixedPoints Γ X) x, ∃ O ∈ 𝓝 y,
      fixedPoints Γ X ∩ O ⊆ connectedComponentIn (fixedPoints Γ X) x := by
  obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 (hX.isOpen_connectedComponent_fixedPoints ⟨x, hx⟩)
  rw [connectedComponentIn_eq_image hx]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨t, ht.mem_nhds ?_, fun z hz => ⟨⟨z, hz.1⟩, ?_, rfl⟩⟩
  · have : w ∈ Subtype.val ⁻¹' t := hteq ▸ hw
    exact this
  · have : (⟨z, hz.1⟩ : fixedPoints Γ X) ∈ Subtype.val ⁻¹' t := hz.2
    rwa [hteq] at this

/-- **The dimension of a component of a fixed set** (Bredon, p. 175): for an action with linear
fixed cells and a clopen connected set `N` that is locally Euclidean of dimension `n`, the
component of `X^Γ` through a point of `N` is locally Euclidean of some dimension `r ≤ n`, and it is
all of `N` if `r = n`. -/
theorem HasLinearFixedCells.exists_isLocallyEuclidean_connectedComponent [T2Space X]
    [ContinuousConstSMul Γ X] (hX : HasLinearFixedCells Γ X) {N : Set X} (hNc : IsClopen N)
    (hNp : IsPreconnected N) {n : ℕ} (hNe : Cech.IsLocallyEuclidean n N) (x : fixedPoints Γ X)
    (hx : (x : X) ∈ N) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponent x) ∧
      (r = n → range (fun z : connectedComponent x => (z : X)) = N) := by
  have hcells : ∀ z : fixedPoints Γ X, ∃ k V, Cech.IsOpenCell k V ∧ z ∈ V := fun z => by
    obtain ⟨U, m, r, -, hzU, -, -, ho, ⟨f⟩, -⟩ := hX.exists_cell z.2
    exact ⟨r, _, ⟨ho, ⟨f⟩⟩, hzU⟩
  obtain ⟨U, m, r, hUo, hxU, -, ⟨eU⟩, hU'o, ⟨eU'⟩, hrm, -⟩ := hX.exists_cell x.2
  obtain ⟨-, hmn⟩ := Cech.IsOpenCell.subset_and_eq_of_isClopen hNc hNe ⟨hUo, ⟨eU⟩⟩ hxU hx
  have hU'c : Cech.IsOpenCell r (Subtype.val ⁻¹' U : Set (fixedPoints Γ X)) := ⟨hU'o, ⟨eU'⟩⟩
  obtain ⟨-, hFe⟩ := Cech.isLocallyEuclidean_connectedComponent hcells hU'c
    (show x ∈ (Subtype.val ⁻¹' U : Set (fixedPoints Γ X)) from hxU)
  refine ⟨r, hmn ▸ hrm, hFe, fun hrn => ?_⟩
  subst hrn
  exact Cech.range_connectedComponent_fixedPoints hX hNc hNp hNe x hx hFe

end Components

/-! ### Finite `p`-groups -/

section PGroup

variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] {n : ℕ} (hMe : Cech.IsLocallyEuclidean n M) {p : ℕ} [Fact p.Prime]
  {C : ℕ → Set (OnePoint M)} (hCc : ∀ k, IsClosed (C k)) (hCi : ∀ k, ∞ ∈ C k)
  (hanti : Antitone C)
  (hz : ∀ k i, Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i
    (hanti (Nat.le_succ k)) = 0)

include hMe hCc hCi hz in
/-- The induction of `TopComb.exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero`,
over the order of the group. -/
theorem exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero_aux (k : ℕ) :
    ∀ (G : Type w) [Group G] [TopologicalSpace G] [Finite G], Nat.card G = k → IsPGroup p G →
      TopologicalGroup.IsFiniteDimRealLieGroup G → ∀ [MulAction G M] [ContinuousSMul G M],
      IsLocallySmooth G M → (∀ (c : G) j, c • C j ⊆ C j) → ∀ x ∈ fixedPoints G M,
      ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) x) ∧
        ∀ a b, a + (n + 1) ^ (n - r) ≤ b → ∀ i
          (h : C b ∩ onePointInsert (connectedComponentIn (fixedPoints G M) x) ⊆
            C a ∩ onePointInsert (connectedComponentIn (fixedPoints G M) x)),
          Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i h = 0 := by
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  have hdim : HasCoveringDimLE (OnePoint M) n :=
    coveringDimLE_iff_hasCoveringDimLE.1 (Cech.IsLocallyEuclidean.coveringDimLE_onePoint hMe)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G _ _ _ hk hP hG _ _ hM hCG x hx
  have : ContinuousConstSMul G M := inferInstance
  rcases subsingleton_or_nontrivial G with _ | _
  · -- the trivial group: the component of `x` in `M`
    have hfix : fixedPoints G M = univ :=
      eq_univ_of_forall fun z c => by rw [Subsingleton.elim c 1, one_smul]
    rw [hfix, connectedComponentIn_univ]
    have hFo : IsOpen (connectedComponent x) :=
      isOpen_connectedComponent_of_forall_exists (fun z => by
        obtain ⟨U, hU, hzU⟩ := hMe z
        exact ⟨U, hU.isOpen, hzU, hU.isPreconnected⟩) x
    refine ⟨n, le_rfl, hMe.subtype hFo, fun a b hab i h => ?_⟩
    rw [Nat.sub_self, pow_zero] at hab
    have hρ := continuousOn_onePointRetract (W := univ) isClosed_connectedComponent
      fun y hy => ⟨_, hFo.mem_nhds hy, inter_subset_right⟩
    rw [onePointInsert_univ] at hρ
    refine Cech.cohomologyMap_eq_zero_of_eq_comp 𝔽 i
      (l := fun z : ↥(C b ∩ onePointInsert (connectedComponent x)) =>
        (⟨z.1, hanti hab z.2.1⟩ : ↥(C (a + 1))))
      (k := inclusion (hanti (Nat.le_succ a)))
      (h := fun y : ↥(C a) => (⟨onePointRetract (connectedComponent x) y.1,
        onePointRetract_mem_of_mem (hCi a) y.2, onePointRetract_mem _ _⟩ :
          ↥(C a ∩ onePointInsert (connectedComponent x))))
      (continuous_subtype_val.subtype_mk _) (continuous_inclusion _)
      ((hρ.comp_continuous continuous_subtype_val fun _ => mem_univ _).subtype_mk _)
      (continuous_inclusion h)
      (A₁ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
      (A₂ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
      (A₃ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
      (A₄ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M))) (fun _ hx => hx) (fun _ hx => hx)
      (fun y hy => by
        change onePointRetract _ y.1 = ∞
        rw [show (y.1 : OnePoint M) = ∞ from hy, onePointRetract_infty])
      (fun _ hx => hx) ?_ (hz a i)
    funext z
    exact Subtype.ext (onePointRetract_of_mem z.2.2).symm
  · -- a normal subgroup `H` of index `p`
    have : Group.IsNilpotent G := IsPGroup.isNilpotent hP
    obtain ⟨H, hHn, hHp⟩ := exists_normal_index_prime (G := G)
    obtain ⟨e, he⟩ := hP.exists_card_eq
    have hHidx : H.index = p := (Nat.prime_dvd_prime_iff_eq hHp Fact.out).1
      (hHp.dvd_of_dvd_pow (he ▸ H.index_dvd_card))
    have hcard : Nat.card H * H.index = k := hk ▸ H.card_mul_index
    have hlt : Nat.card H < k := by
      rw [← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hHp.one_lt
    have := hG.t2Space
    have := hG.isTopologicalGroup
    have hHc : IsClosed (H : Set G) := (Set.toFinite _).isClosed
    have hMH : IsLocallySmooth H M := hM.subgroup hG H hHc
    have hx' : x ∈ fixedPoints H M := fun c => hx c
    obtain ⟨r', hr', hFHe, hFHz⟩ := ih _ hlt H rfl (hP.to_subgroup H)
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hHc) hMH (fun c j => hCG c j) x hx'
    set FH := connectedComponentIn (fixedPoints H M) x
    set FG := connectedComponentIn (fixedPoints G M) x
    -- the action of `G/H` on `M^H`
    let y : fixedPoints H M := ⟨x, hx'⟩
    have hN'c : IsClopen (connectedComponent y) :=
      ⟨isClosed_connectedComponent, hMH.isOpen_connectedComponent_fixedPoints y⟩
    have hN'e : Cech.IsLocallyEuclidean r' (connectedComponent y) :=
      hFHe.homeomorph (connectedComponentHomeomorph hx').symm
    let x' : fixedPoints (G ⧸ H) (fixedPoints H M) := ⟨y, (mem_fixedPoints_quotient_iff H y).2 hx⟩
    obtain ⟨r, hrr, hFe', hreq⟩ :=
      (hM.hasLinearFixedCells_quotient H).exists_isLocallyEuclidean_connectedComponent hN'c
        isPreconnected_connectedComponent hN'e x' mem_connectedComponent
    let ψ := Cech.fixedPointsQuotientHomeomorph M H
    have hC : ψ '' connectedComponent x' = connectedComponent (⟨x, hx⟩ : fixedPoints G M) := by
      rw [Cech.image_connectedComponent_homeomorph]
      rfl
    let φ : connectedComponent x' ≃ₜ FG :=
      ((ψ.image _).trans (Homeomorph.setCongr hC)).trans (connectedComponentHomeomorph hx)
    have hFGe : Cech.IsLocallyEuclidean r FG := hFe'.homeomorph φ
    have hFGeq : FG = (fun z : fixedPoints (G ⧸ H) (fixedPoints H M) => (z.1.1 : M)) ''
        connectedComponent x' := by
      change connectedComponentIn (fixedPoints G M) x = _
      rw [connectedComponentIn_eq_image hx, ← hC, image_image]
      rfl
    have hFHeq : FH = Subtype.val '' connectedComponent y := connectedComponentIn_eq_image hx'
    rcases hrr.lt_or_eq with hrlt | hreq'
    · -- the dimension drops: Lemma IV.10.3 for `G/H` on `(M⁺)^H`
      refine ⟨r, hrr.trans hr', hFGe, fun a b hab i h => ?_⟩
      have hFHG : ∀ c : G, ∀ z ∈ FH, c • z ∈ FH := by
        intro c z hz
        rw [hFHeq] at hz ⊢
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨(c : G ⧸ H) • w, Cech.smul_mem_of_isClopen hN'c isPreconnected_connectedComponent
          x'.2 mem_connectedComponent (c : G ⧸ H) hw, rfl⟩
      have hle : (n + 1) * (n + 1) ^ (n - r') ≤ (n + 1) ^ (n - r) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      exact subsetRestrict_onePointInsert_fixedPoints_eq_zero hdim hCc hCi hanti hCG hHidx
        (isClosed_connectedComponentIn_fixedPoints x) hFHG (connectedComponentIn_subset _ _)
        (isClosed_connectedComponentIn_fixedPoints x)
        (fun z hz => ⟨connectedComponentIn_mono x
          (show fixedPoints G M ⊆ fixedPoints H M from fun w hw c => hw c) hz,
          connectedComponentIn_subset _ _ hz⟩)
        (hM.exists_nhds_inter_fixedPoints_subset hx) hFHz a b (le_trans (by omega) hab) i h
    · -- the dimension does not drop: the component is that of `M^H`
      have hFGH : FG = FH := by
        rw [hFGeq, hFHeq, ← hreq hreq', ← image_univ, image_image, image_univ]
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w, hw⟩, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨w.1, w.2, rfl⟩
      refine ⟨r, hrr.trans hr', hFGe, ?_⟩
      rw [hFGH, hreq']
      exact hFHz

include hMe hCc hCi hz in
/-- **Restrictions along the fixed components of a `p`-group vanish** (Bredon, *Introduction to
Compact Transformation Groups*, proof of Theorem IV.10.4, p. 221). Let a finite `p`-group `G`
act locally smoothly on `M`, keeping the closed sets `C₀ ⊇ C₁ ⊇ ⋯` of `M⁺` containing `∞`
invariant, with `Ȟ*(Cₖ, ∞; 𝔽_p) → Ȟ*(Cₖ₊₁, ∞; 𝔽_p)` zero for all `k`. For `x ∈ M^G`, the
component `F` of `M^G` through `x` is locally Euclidean of some dimension `r ≤ n`, and the
restrictions `Ȟ*(Cₐ ∩ F⁺, ∞; 𝔽_p) → Ȟ*(C_b ∩ F⁺, ∞; 𝔽_p)` vanish for `b ≥ a + (n + 1)^(n − r)`.
-/
theorem exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero (G : Type w) [Group G]
    [TopologicalSpace G] [Finite G] (hp : IsPGroup p G)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) (hCG : ∀ (c : G) j, c • C j ⊆ C j) {x : M}
    (hx : x ∈ fixedPoints G M) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) x) ∧
      ∀ a b, a + (n + 1) ^ (n - r) ≤ b → ∀ i
        (h : C b ∩ onePointInsert (connectedComponentIn (fixedPoints G M) x) ⊆
          C a ∩ onePointInsert (connectedComponentIn (fixedPoints G M) x)),
        Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i h = 0 :=
  exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero_aux hMe hCc hCi hanti hz _ G rfl
    hp hG hM hCG x hx

end PGroup

/-! ### Theorem IV.10.4 -/

section Main

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {n : ℕ}

omit [SecondCountableTopology M] in
/-- **`F⁺` is the one-point compactification of `F`**: for a closed set `F` of a locally compact
Hausdorff space `M`, `F ∪ {∞} ⊆ M⁺` is homeomorphic to `F⁺`. -/
def onePointInsertHomeomorph [LocallyCompactSpace M] {F : Set M} (hF : IsClosed F) :
    OnePoint F ≃ₜ onePointInsert F :=
  have : CompactSpace (onePointInsert F) :=
    isCompact_iff_compactSpace.mp (isClosed_onePointInsert hF).isCompact
  OnePoint.equivOfIsEmbeddingOfRangeEq ⟨∞, infty_mem_onePointInsert F⟩
    (fun z : F => ⟨(z.1 : OnePoint M), coe_mem_onePointInsert.2 z.2⟩)
    ((IsEmbedding.subtypeVal.of_comp_iff).1
      (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)) (by
      ext ⟨z, hz⟩
      induction z using OnePoint.rec with
      | infty =>
        refine iff_of_false ?_ (by simp)
        rintro ⟨y, hy⟩
        exact OnePoint.coe_ne_infty _ (congrArg Subtype.val hy)
      | coe z =>
        refine iff_of_true ⟨⟨z, coe_mem_onePointInsert.1 hz⟩, rfl⟩ ?_
        simp only [mem_compl_iff, mem_singleton_iff, Subtype.mk.injEq]
        exact OnePoint.coe_ne_infty z)

omit [SecondCountableTopology M] in
theorem onePointInsertHomeomorph_infty [LocallyCompactSpace M] {F : Set M} (hF : IsClosed F) :
    onePointInsertHomeomorph hF ∞ = ⟨∞, infty_mem_onePointInsert F⟩ :=
  rfl

omit [SecondCountableTopology M] in
/-- **The top group of `F⁺` cannot be killed by restrictions**: if `F ⊆ M` is closed and nonempty
with `Ȟʳ(F⁺, ∞; 𝔽_p) ≅ 𝔽_p`, and `C ⊆ C'` are sets of `M⁺` containing `F⁺`, then the restriction
`Ȟʳ(C' ∩ F⁺, ∞; 𝔽_p) → Ȟʳ(C ∩ F⁺, ∞; 𝔽_p)` is nonzero. -/
theorem subsetRestrict_onePointInsert_ne_zero [LocallyCompactSpace M] {p : ℕ} [Fact p.Prime]
    {F : Set M} (hF : IsClosed F) {r : ℕ}
    (e : Cech.cohomology PUnit.{1} (OnePoint F) {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) r ≃ₗ[ZMod p]
      ZMod p) {C C' : Set (OnePoint M)} (hFC : onePointInsert F ⊆ C)
    (h : C ∩ onePointInsert F ⊆ C' ∩ onePointInsert F) :
    Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) r h ≠ 0 := by
  intro h0
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  set Φ := onePointInsertHomeomorph hF
  have hid := Cech.cohomologyMap_eq_zero_of_eq_comp 𝔽 r
    (l := fun w : OnePoint F => (⟨(Φ w).1, hFC (Φ w).2, (Φ w).2⟩ : ↥(C ∩ onePointInsert F)))
    (k := inclusion h) (h := fun z : ↥(C' ∩ onePointInsert F) => Φ.symm ⟨z.1, z.2.2⟩)
    (f := id) ((continuous_subtype_val.comp Φ.continuous).subtype_mk _) (continuous_inclusion h)
    (Φ.symm.continuous.comp ((continuous_subtype_val.subtype_mk _)))
    continuous_id (A₁ := {∞}) (A₂ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M)))
    (A₃ := Subtype.val ⁻¹' ({∞} : Set (OnePoint M))) (A₄ := {∞})
    (fun w hw => by
      rw [mem_singleton_iff.1 hw]
      rfl)
    (fun _ hx => hx)
    (fun z hz => by
      have hz' : (⟨z.1, z.2.2⟩ : onePointInsert F) = Φ ∞ := Subtype.ext hz
      change Φ.symm ⟨z.1, z.2.2⟩ = ∞
      rw [hz', Φ.symm_apply_apply])
    (fun _ hx => hx) (funext fun w => (Φ.symm_apply_apply w).symm) h0
  have hid' := (Cech.cohomologyMap_id (G := PUnit.{1}) (k := .rel) (M := 𝔽) (n := r)
    continuous_id (fun _ _ => rfl)
    (fun _ hx => hx : ({∞} : Set (OnePoint F)) ⊆ id ⁻¹' {∞})).symm.trans hid
  have h1 := congrArg (fun φ => φ.hom (e.symm 1)) hid'
  simp only [ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

/-- **Theorem IV.10.4** (Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.10.4,
p. 220): let a compact Lie group `G` act locally smoothly on a Hausdorff, second countable space
`M` that is locally Euclidean of dimension `n`, `ℤ`-orientable and of finite type
(`Cech.IsFiniteType`). Then there is a compact set `K ⊆ M` meeting every component of the fixed
set `M^P` of every finite `p`-group `P ⊆ G`, for all primes `p`. -/
theorem exists_isCompact_inter_connectedComponentIn_fixedPoints_nonempty
    (hMe : Cech.IsLocallyEuclidean n M) (ho : Cech.IsOrientable ℤ n M)
    (hft : Cech.IsFiniteType M) {G : Type w} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) :
    ∃ K : Set M, IsCompact K ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G) [Finite P],
      IsPGroup p P → ∀ x ∈ fixedPoints P M,
        (K ∩ connectedComponentIn (fixedPoints P M) x).Nonempty := by
  have := hMe.locallyCompactSpace
  -- the neighborhoods `M⁺ = C₀ ⊇ C₁ ⊇ ⋯` of Lemma IV.10.1 and Corollary IV.10.2
  have step : ∀ D : Set (OnePoint M), IsCompact D → D ∈ 𝓝 (∞ : OnePoint M) →
      ∃ D', D' ⊆ D ∧ IsCompact D' ∧ D' ∈ 𝓝 (∞ : OnePoint M) ∧ (∀ g : G, g • D' ⊆ D') ∧
        ∀ (p : ℕ) [Fact p.Prime] (i : ℕ) (h : D' ⊆ D),
          Cech.subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i h = 0 := by
    intro D hD hDi
    obtain ⟨D', hD'D, hD', hD'i, hinv, -, hzp⟩ :=
      Cech.exists_smul_subset_subsetRestrict_eq_zero (G := G) hMe hft hD hDi
    exact ⟨D', hD'D, hD', hD'i, hinv, fun p _ i _ => (hzp p i).2⟩
  choose! f hfsub hfc hfi hfinv hfz using step
  let C : ℕ → Set (OnePoint M) := fun k =>
    Nat.rec (motive := fun _ => Set (OnePoint M)) univ (fun _ D => f D) k
  have hC : ∀ k, IsCompact (C k) ∧ C k ∈ 𝓝 (∞ : OnePoint M) ∧ ∀ g : G, g • C k ⊆ C k := by
    intro k
    induction k with
    | zero => exact ⟨isCompact_univ, univ_mem, fun _ => subset_univ _⟩
    | succ k ih => exact ⟨hfc _ ih.1 ih.2.1, hfi _ ih.1 ih.2.1, hfinv _ ih.1 ih.2.1⟩
  have hanti : Antitone C := antitone_nat_of_succ_le fun k => hfsub _ (hC k).1 (hC k).2.1
  set L := (n + 1) ^ n
  -- the compact set `K = M − C_L`
  refine ⟨(↑) ⁻¹' (interior (C L))ᶜ, ?_, fun p _ P _ hP x hx => ?_⟩
  · have hS : (interior (C L))ᶜ ⊆ range ((↑) : M → OnePoint M) := fun z hz => by
      induction z using OnePoint.rec with
      | infty => exact absurd (mem_interior_iff_mem_nhds.2 (hC L).2.1) hz
      | coe y => exact ⟨y, rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hS]
    exact isOpen_interior.isClosed_compl.isCompact
  by_contra hne
  set F := connectedComponentIn (fixedPoints P M) x
  have hFC : onePointInsert F ⊆ C L := fun z hz => by
    induction z using OnePoint.rec with
    | infty => exact mem_of_mem_nhds (hC L).2.1
    | coe y =>
      by_contra hy
      exact hne ⟨y, fun hy' => hy (interior_subset hy'), coe_mem_onePointInsert.1 hz⟩
  have := hG.t2Space
  have hPc : IsClosed (P : Set G) := (Set.toFinite _).isClosed
  have hMP : IsLocallySmooth P M := hM.subgroup hG P hPc
  obtain ⟨r, hrn, hFe, hFz⟩ := exists_subsetRestrict_connectedComponentIn_fixedPoints_eq_zero
    hMe (fun k => (hC k).1.isClosed) (fun k => mem_of_mem_nhds (hC k).2.1) hanti
    (fun k i => hfz _ (hC k).1 (hC k).2.1 p i _) P hP
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG P hPc) hMP
    (fun c j => (hC j).2.2 c) hx
  have hFc : IsClosed F := isClosed_connectedComponentIn_fixedPoints x
  have hz0 := hFz 0 L (by
    rw [zero_add]
    exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.sub_le n r)) r
    (fun z hz => ⟨mem_univ z, hz.2⟩)
  -- `Ȟʳ(F⁺, ∞; 𝔽_p) ≅ 𝔽_p`
  have : Nonempty F := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have : PreconnectedSpace F :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  obtain ⟨e⟩ : Nonempty (Cech.cohomology PUnit.{1} (OnePoint F) {∞}
      (Smith.fieldCoeff.{0, u} (ZMod p)) r ≃ₗ[ZMod p] ZMod p) := by
    rcases eq_or_ne p 2 with rfl | hp2
    · exact (Cech.isOrientable_zmod_two hFe).nonempty_linearEquiv hFe
    · have hNo : IsOpen (connectedComponent x) :=
        isOpen_connectedComponent_of_forall_exists (fun z => by
          obtain ⟨U, hU, hzU⟩ := hMe z
          exact ⟨U, hU.isOpen, hzU, hU.isPreconnected⟩) x
      have : Group.IsNilpotent P := IsPGroup.isNilpotent hP
      obtain ⟨e, he⟩ := hP.exists_card_eq
      have hodd : Odd (Nat.card P) := he ▸ ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
      obtain ⟨r', -, hFe', hFo⟩ := exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
        ⟨isClosed_connectedComponent, hNo⟩ isPreconnected_connectedComponent (hMe.subtype hNo)
        (ho.subtype hNo) hodd (isFiniteDimRealLieGroup_subgroup_of_isClosed hG P hPc) hMP hx
        mem_connectedComponent
      obtain rfl := hFe'.eq hFe
      exact hFo.nonempty_linearEquiv_zmod p hFe'
  exact subsetRestrict_onePointInsert_ne_zero hFc e hFC
    (fun z hz => ⟨mem_univ z, hz.2⟩) (by
      have := hz0
      exact this)

end Main

end TopComb
