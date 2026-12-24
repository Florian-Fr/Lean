module

public import TopComb.EquivariantHomotopy.LefschetzIndex.TraceFormula
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The class of a neighbourhood retraction

Let `X` be a compact subset of a finite-dimensional real normed space `E`, `U` an open neighbourhood
of `X` and `r : U → X` a retraction. The map `u ↦ (u, r u)` sends the fundamental class of
`(U, U ∖ X)` to a class `η` of `(E, E ∖ X) × X`. This file shows that the slant endomorphisms given
by `η` are the identity (`TopComb.PairHomology.slant_retractionClass`), and derives the
**Lefschetz–Hopf formula** for the local index of `φ ∘ r`, for a self-map `φ` of `X`:

* `TopComb.PairHomology.map_subRetraction_eq`: the map `u ↦ u - φ (r u)` sends the fundamental
  class of `(U, U ∖ X)` to `∑ₛ (-1)ˢ tr (φ_* | H_s(X; k))` times the generator of
  `Hₙ(E, E ∖ 0; k)`.
-/

@[expose] public section

noncomputable section

open Set Metric unitInterval

namespace TopComb.PairHomology

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X U : Set E}

/-- The map `u ↦ (u, r u)`. -/
def graphMap (r : C(U, X)) : C(U, E × X) := ⟨fun u ↦ (u, r u), by fun_prop⟩

omit [NormedSpace ℝ E] in
theorem graphMap_mem (r : C(U, X)) :
    ∀ u ∈ (Subtype.val ⁻¹' Xᶜ : Set U), graphMap r u ∈ (Prod.fst ⁻¹' Xᶜ : Set (E × X)) :=
  fun _ h ↦ h

/-- The map `u ↦ u - φ (r u)`. -/
def subRetraction (r : C(U, X)) (φ : C(X, X)) : C(U, E) := ⟨fun u ↦ u - φ (r u), by fun_prop⟩

omit [NormedSpace ℝ E] in
theorem subRetraction_mem (r : C(U, X)) (φ : C(X, X)) :
    ∀ u ∈ (Subtype.val ⁻¹' Xᶜ : Set U), subRetraction r φ u ∈ ({0}ᶜ : Set E) :=
  fun _ hu h ↦ hu (sub_eq_zero.1 h ▸ (φ (r _)).2)

/-- The map `(u, x) ↦ (u - x, r u)`. -/
def shearRetraction (r : C(U, X)) : C(U × X, E × X) := ⟨fun p ↦ (p.1 - p.2, r p.1), by fun_prop⟩

/-- The map `(u, x) ↦ (u - x, x)`. -/
def shearSecond (U X : Set E) : C(U × X, E × X) := ⟨fun p ↦ (p.1 - p.2, p.2), by fun_prop⟩

/-- The pairs `(u, x)` with `u ≠ x`. -/
def offDiag (U X : Set E) : Set (U × X) := {p | (p.1 : E) = p.2}ᶜ

omit [NormedSpace ℝ E] in
theorem shearRetraction_mem (r : C(U, X)) :
    ∀ p ∈ offDiag U X, shearRetraction r p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set E) : Set (E × X)) :=
  fun _ hp h ↦ hp (sub_eq_zero.1 h)

omit [NormedSpace ℝ E] in
theorem shearSecond_mem :
    ∀ p ∈ offDiag U X, shearSecond U X p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set E) : Set (E × X)) :=
  fun _ hp h ↦ hp (sub_eq_zero.1 h)

/-- Near the diagonal, `(u, x) ↦ (u - x, r u)` is homotopic to `(u, x) ↦ (u - x, x)`. -/
theorem map_shearRetraction (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X))
    (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) {m : ℕ} (w : Rel k (U × X) (offDiag U X) m) :
    map k (shearRetraction r) (shearRetraction_mem r) m w =
      map k (shearSecond U X) shearSecond_mem m w := by
  obtain ⟨ε, hε, hεU⟩ := hX.exists_thickening_subset_open hU hXU
  let N : Set (U × X) := {p | dist (p.1 : E) p.2 < ε}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have hK : IsClosed {p : U × X | (p.1 : E) = p.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hKN : {p : U × X | (p.1 : E) = p.2} ⊆ N := fun p (hp : (p.1 : E) = p.2) ↦ by
    simp [N, hp, hε]
  obtain ⟨w, rfl⟩ := (bijective_map_of_excision k hN hK hKN m).2 w
  have hseg (t : I) (p : N) : (1 - (t : ℝ)) • (p.1.1 : E) + (t : ℝ) • (p.1.2 : E) ∈ U := by
    refine hεU (mem_thickening_iff.2 ⟨p.1.2, p.1.2.2, ?_⟩)
    have h := (convex_ball (p.1.2 : E) ε) (mem_ball.2 p.2) (mem_ball_self hε)
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    exact mem_ball.1 h
  let H : ((shearRetraction r).comp (ContinuousMap.subtypeVal N)).Homotopy
      ((shearSecond U X).comp (ContinuousMap.subtypeVal N)) :=
    { toFun q := ((q.2.1.1 : E) - q.2.1.2,
        r ⟨(1 - (q.1 : ℝ)) • (q.2.1.1 : E) + (q.1 : ℝ) • (q.2.1.2 : E), hseg q.1 q.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left p := by
        refine Prod.ext rfl (congrArg r (Subtype.ext ?_))
        simp
      map_one_left p := by
        refine Prod.ext rfl ((hr _ ?_).trans (Subtype.ext ?_)) <;> simp [shearSecond] }
  have h1 := map_map k (f := ContinuousMap.subtypeVal N) (A := Subtype.val ⁻¹' offDiag U X)
    (B := offDiag U X) (fun _ h ↦ h) (shearRetraction_mem r) w
  have h2 := map_map k (f := ContinuousMap.subtypeVal N) (A := Subtype.val ⁻¹' offDiag U X)
    (B := offDiag U X) (fun _ h ↦ h) shearSecond_mem w
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine LinearMap.congr_fun (map_eq_of_homotopy k _ _ H ?_ m) w
  exact fun t p hp h ↦ hp (sub_eq_zero.1 h)

/-- The map `(u, x) ↦ (u - x, x)` on `E × X`. -/
def shear (X : Set E) : C(E × X, E × X) := ⟨fun p ↦ (p.1 - p.2, p.2), by fun_prop⟩

omit [NormedSpace ℝ E] in
theorem shear_mem {B : Set E} (hB : X ⊆ B) : ∀ p ∈ (Prod.fst ⁻¹' Bᶜ : Set (E × X)),
    shear X p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set E) : Set (E × X)) :=
  fun p hp h ↦ hp (sub_eq_zero.1 h ▸ hB p.2.2)

omit [NormedSpace ℝ E] in
theorem id_mem_compl_zero {R : ℝ} (hR : 0 ≤ R) :
    ∀ x ∈ (closedBall (0 : E) R)ᶜ, ContinuousMap.id E x ∈ ({0}ᶜ : Set E) :=
  fun x hx h ↦ hx (by obtain rfl : x = 0 := h; simpa using hR)

/-- On `(E, E ∖ B) × X`, for a ball `B` which contains `X`, the map `(u, x) ↦ (u - x, x)` is
homotopic to the identity. -/
theorem map_shear {R : ℝ} (hR : 0 ≤ R) (hX : X ⊆ closedBall 0 R) {p q m : ℕ} (h : p + q = m)
    (a : Rel k E (closedBall 0 R)ᶜ p) (y : Abs k X q) :
    map k (shear X) (shear_mem hX) m (cross k (closedBall (0 : E) R)ᶜ X h a y) =
      cross k ({0}ᶜ : Set E) X h (map k (ContinuousMap.id E) (id_mem_compl_zero hR) p a) y := by
  have h1 := map_cross k h (ContinuousMap.id E) (id_mem_compl_zero hR) (ContinuousMap.id X) a y
  rw [ContinuousMap.singularHomologyMap_id] at h1
  rw [← h1]
  let H : (shear X).Homotopy ((ContinuousMap.id E).prodMap (ContinuousMap.id X)) :=
    { toFun q := (q.2.1 - (1 - (q.1 : ℝ)) • (q.2.2 : E), q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left p := by simp [shear]
      map_one_left p := by simp }
  refine LinearMap.congr_fun (map_eq_of_homotopy k _ _ H ?_ m) _
  rintro t ⟨u, x⟩ hu h0
  have h2 : u = (1 - (t : ℝ)) • (x : E) := sub_eq_zero.1 h0
  refine hu (h2 ▸ ?_)
  have h3 : ‖(x : E)‖ ≤ R := by simpa using hX x.2
  have h4 : ‖(1 - (t : ℝ)) • (x : E)‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    nlinarith [t.2.1, t.2.2, norm_nonneg (x : E)]
  simpa using h4

omit [NormedSpace ℝ E] in
theorem subtypeVal_mem :
    ∀ u ∈ (Subtype.val ⁻¹' Xᶜ : Set U), ContinuousMap.subtypeVal U u ∈ Xᶜ :=
  fun _ h ↦ h

omit [NormedSpace ℝ E] in
theorem id_mem_compl {B : Set E} (hB : X ⊆ B) : ∀ u ∈ Bᶜ, ContinuousMap.id E u ∈ Xᶜ :=
  fun _ h h' ↦ h (hB h')

/-- A class of `(U, U ∖ X)` is the localization of a class `a` of `(E, E ∖ B)`, if both have the
same image in the homology of `(E, E ∖ X)`. -/
def IsLocalization {R : ℝ} (hX : X ⊆ closedBall 0 R) {n : ℕ} (a : Rel k E (closedBall 0 R)ᶜ n)
    (w : Rel k U (Subtype.val ⁻¹' Xᶜ) n) : Prop :=
  map k (ContinuousMap.subtypeVal U) subtypeVal_mem n w =
    map k (ContinuousMap.id E) (id_mem_compl hX) n a

omit [NormedSpace ℝ E] in
theorem exists_isLocalization (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) {R : ℝ}
    (hR : X ⊆ closedBall 0 R) {n : ℕ} (a : Rel k E (closedBall 0 R)ᶜ n) :
    ∃ w : Rel k U (Subtype.val ⁻¹' Xᶜ) n, IsLocalization k hR a w :=
  (bijective_map_of_excision k hU hX.isClosed hXU n).2 _

/-- **The triangle identity**: the slant map sends `η × y` to `o × y`, where `η` is the class of
the retraction `r`. -/
theorem map_slantMap_retractionClass (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X))
    (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) {R : ℝ} (hR₀ : 0 ≤ R) (hR : X ⊆ closedBall 0 R)
    {n s m : ℕ} (h : n + s = m) (a : Rel k E (closedBall 0 R)ᶜ n)
    (w : Rel k U (Subtype.val ⁻¹' Xᶜ) n) (hw : IsLocalization k hR a w) (y : Abs k X s) :
    map k (slantMap X) (slantMap_mem X) m (cross k (Prod.fst ⁻¹' Xᶜ) X h
        (map k (graphMap r) (graphMap_mem r) n w) y) =
      cross k ({0}ᶜ : Set E) X h (map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a) y := by
  have hoff : ∀ p ∈ (Prod.fst ⁻¹' (Subtype.val ⁻¹' Xᶜ) : Set (U × X)),
      ContinuousMap.id _ p ∈ offDiag U X :=
    fun p hp (h' : (p.1 : E) = p.2) ↦ hp (by simp [h'])
  -- both sides come from `w × y`
  have h1 := map_cross k h (graphMap r) (graphMap_mem r) (ContinuousMap.id X) w y
  rw [ContinuousMap.singularHomologyMap_id] at h1
  have h2 := map_cross k h (ContinuousMap.subtypeVal U) (subtypeVal_mem (X := X))
    (ContinuousMap.id X) w y
  have h3 := map_cross k h (ContinuousMap.id E) (id_mem_compl hR) (ContinuousMap.id X) a y
  rw [ContinuousMap.singularHomologyMap_id] at h2 h3
  rw [show map k (ContinuousMap.subtypeVal U) subtypeVal_mem n w = _ from hw, ← h3] at h2
  rw [← map_shear k hR₀ hR h a y, ← h1, map_map]
  have h4 := map_map k hoff (shearRetraction_mem r) (cross k (Subtype.val ⁻¹' Xᶜ) X h w y)
  have h5 := map_map k hoff (shearSecond_mem (U := U) (X := X))
    (cross k (Subtype.val ⁻¹' Xᶜ) X h w y)
  have h6 := h4.symm.trans ((map_shearRetraction k hX hU hXU r hr _).trans h5)
  have h7 := congrArg (map k (shear X) (shear_mem subset_rfl) m) h2
  rw [map_map, map_map] at h7
  exact h6.trans h7

/-- The slant endomorphisms given by the class of a retraction are the identity. -/
theorem slant_retractionClass (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X))
    (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) {R : ℝ} (hR₀ : 0 ≤ R) (hR : X ⊆ closedBall 0 R)
    {n : ℕ} (a : Rel k E (closedBall 0 R)ᶜ n)
    (w : Rel k U (Subtype.val ⁻¹' Xᶜ) n) (hw : IsLocalization k hR a w)
    (ho : map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a ≠ 0) (s : ℕ) :
    slant k ho s (map k (graphMap r) (graphMap_mem r) n w) = LinearMap.id := by
  ext y
  rw [slant_apply, map_slantMap_retractionClass k hX hU hXU r hr hR₀ hR rfl a w hw, divide_cross]
  rfl

/-- **The Lefschetz–Hopf formula** for `φ ∘ r`: the map `u ↦ u - φ (r u)` sends the localization of
`a` at `X` to `∑ₛ (-1)ˢ tr (φ_* | H_s(X; k))` times the localization of `a` at `0`. -/
theorem map_subRetraction_eq (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U) (r : C(U, X))
    (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) {R : ℝ} (hR₀ : 0 ≤ R) (hR : X ⊆ closedBall 0 R)
    (hX' : Xᶜ.Nonempty) {n : ℕ} (a : Rel k E (closedBall 0 R)ᶜ n)
    (w : Rel k U (Subtype.val ⁻¹' Xᶜ) n) (hw : IsLocalization k hR a w)
    (ho : map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a ≠ 0)
    (hspan : ∀ z : Rel k E ({0}ᶜ : Set E) n,
      ∃ t : k, z = t • map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a)
    (hz : ∀ m, m ≠ n → Subsingleton (Rel k E ({0}ᶜ : Set E) m))
    [∀ s, Module.Finite k (Abs k X s)] (φ : C(X, X)) :
    map k (subRetraction r φ) (subRetraction_mem r φ) n w =
      (∑ s ∈ Finset.range (n + 1), (-1 : k) ^ s *
        LinearMap.trace k _ (ContinuousMap.singularHomologyMap k s φ)) •
          map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a := by
  have h1 := map_diff_eq_sum_trace k hX' ho hspan hz φ (map k (graphMap r) (graphMap_mem r) n w)
  rw [map_map, map_map] at h1
  simp only [slant_retractionClass k hX hU hXU r hr hR₀ hR a w hw ho] at h1
  exact h1

/-- The homology of a compact subset with a neighbourhood retraction vanishes above the dimension
of the ambient space. -/
theorem subsingleton_abs_of_retraction (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
    (r : C(U, X)) (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : X ⊆ closedBall 0 R) (hX' : Xᶜ.Nonempty) {n : ℕ} (a : Rel k E (closedBall 0 R)ᶜ n)
    (ho : map k (ContinuousMap.id E) (id_mem_compl_zero hR₀) n a ≠ 0)
    (hz : ∀ m, m ≠ n → Subsingleton (Rel k E ({0}ᶜ : Set E) m)) {s : ℕ} (hs : n < s) :
    Subsingleton (Abs k X s) := by
  obtain ⟨w, hw⟩ := exists_isLocalization k hX hU hXU hR a
  exact subsingleton_of_slant_eq k hX' ho hz hs _
    (slant_retractionClass k hX hU hXU r hr hR₀ hR a w hw ho s)

end TopComb.PairHomology
