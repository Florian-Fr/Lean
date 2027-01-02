import SphericalRips.RipsMarkLadderChase
import SphericalRips.RipsModelDeg5Five
import SphericalRips.RipsCircRight

/-!
# The absolute comparisons of the marked ladders (circle side)

Manuscript, Section `sec:marked`, proof of Theorem `thm:marked` (the squares comparing the
subspaces `M⁰_p` of the pairs `(M_p, M⁰_p)`). Here `T_p = C_p(u_p)` (`TP p`, `p` labels on the
circle), `M_p = SO(3) ×_K T_p` (`MP p`) and `M⁰_p ⊆ M_p` the image of `SO(3) ×_K C^{(p)}_p(u_p)`
(`M0P p`, the laws with no pair-covering set of `p` points).

* `aFive : A → M⁰₅`, the triangle map through `C^{(5)}_5(u₅)`: an isomorphism on homology
  (`bijective_aFive`; the circle of regular triangle laws, `orbit_five_hequiv`), over the triangle
  map of `T₅` (`val_comp_aFive`).
* `mSeven : M₅ → M⁰₇`, `mNine : M₇ → M⁰₉` (instances of `mOf`), the bundle maps of
  `C_{p-2}(u_{p-2}) ↪ C_p(u_{p-2}) ↪ C^{(p)}_p(u_p)` for `p = 7, 9` (padding and
  `prop:circle`(1)): isomorphisms on homology (`bijective_mOf`, `bijective_mSeven`,
  `bijective_mNine`), compatible with the triangle maps (`mOf_triangle`, `mSeven_triangle`,
  `mNine_triangle`).

Bundle maps of `K`-maps that are homology isomorphisms are homology isomorphisms on the associated
bundles by the comparison of the fibrations over `S²` (`ModelDeg5.isIso_hs_bunMap`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw

/-! ### Homology isomorphisms -/

theorem bijective_hs_of_hequiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    Function.Bijective (hs (TopCat.ofHom e.toFun) k).hom :=
  ConcreteCategory.bijective_of_isIso (hsIsoOfHEq e k).hom

theorem bijective_hs_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) : Function.Bijective (hs (TopCat.ofHom ⟨e, e.continuous⟩) k).hom :=
  ConcreteCategory.bijective_of_isIso (hsIso e k).hom

theorem bijective_hs_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a : C(X, Y)} {b : C(Y, Z)} {k : ℕ}
    (ha : Function.Bijective (hs (TopCat.ofHom a) k).hom)
    (hb : Function.Bijective (hs (TopCat.ofHom b) k).hom) :
    Function.Bijective (hs (TopCat.ofHom (b.comp a)) k).hom := by
  rw [← hs_comp]
  exact hb.comp ha

theorem bijective_hs_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a : C(X, Y)} {b : C(Y, Z)} {k : ℕ}
    (hab : Function.Bijective (hs (TopCat.ofHom (b.comp a)) k).hom)
    (hb : Function.Bijective (hs (TopCat.ofHom b) k).hom) :
    Function.Bijective (hs (TopCat.ofHom a) k).hom := by
  rw [← hs_comp] at hab
  refine ⟨fun x y h => hab.1 ?_, fun y => ?_⟩
  · change (hs (TopCat.ofHom b) k).hom ((hs (TopCat.ofHom a) k).hom x) =
      (hs (TopCat.ofHom b) k).hom ((hs (TopCat.ofHom a) k).hom y)
    rw [h]
  obtain ⟨x, hx⟩ := hab.2 ((hs (TopCat.ofHom b) k).hom y)
  exact ⟨x, hb.1 hx⟩

/-- The corestriction of a continuous map to a set containing its image. -/
def coRes {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {S : Set Y}
    (hS : ∀ x, f x ∈ S) : C(X, S) :=
  ⟨fun x => ⟨f x, hS x⟩, f.continuous.subtype_mk _⟩

/-- A map into the range of an embedding `j` is a homology isomorphism when its composite
with `j⁻¹` is. -/
theorem bijective_hs_coRes {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {j : C(Y, Z)} (hj : IsEmbedding j) (f : C(X, Y)) (k : ℕ)
    (hf : Function.Bijective (hs (TopCat.ofHom f) k).hom) :
    Function.Bijective
      (hs (TopCat.ofHom (coRes (j.comp f) (S := Set.range j) fun x => ⟨f x, rfl⟩)) k).hom := by
  have e : coRes (j.comp f) (S := Set.range j) (fun x => ⟨f x, rfl⟩) =
      (⟨hj.toHomeomorph, hj.toHomeomorph.continuous⟩ : C(Y, Set.range j)).comp f := by
    ext x; rfl
  rw [e]
  exact bijective_hs_comp hf (bijective_hs_of_homeo hj.toHomeomorph k)

/-! ### The spaces -/

/-- `T_p = C_p(u_p)`. -/
abbrev TP (p : ℕ) : Type := TLaw 2 p (-cos (uP p))

/-- `T⁰_p = C^{(p)}_p(u_p)`. -/
abbrev T0P (p : ℕ) : Type := BLaw 2 p (-cos (uP p)) (NoPairCov p)

/-- `M_p = SO(3) ×_K T_p`. -/
abbrev MP (p : ℕ) : Type := Bun (TP p)

theorem forgetC_kSmul_T0 (p : ℕ) (k : K) (t : T0P p) : forgetC (k • t) = k • forgetC t :=
  forgetC_kSmul k t

/-- `M⁰_p ⊆ M_p`, the image of `SO(3) ×_K T⁰_p`. -/
abbrev M0P (p : ℕ) : Set (MP p) := Set.range (Bun.map (forgetC : C(T0P p, TP p))
  (forgetC_kSmul_T0 p))

theorem isEmbedding_forgetC_T0 {p : ℕ} (hp : 3 ≤ p) : IsEmbedding (forgetC : C(T0P p, TP p)) :=
  (isClosedEmbedding_forgetC (bandParam_uP (by omega))
    (cAdm_noPairCov (bandParam_uP (by omega)) p).cClosed).isEmbedding

/-- The regular triangle law of `T_p`. -/
abbrev triP (p : ℕ) (hp : 3 ≤ p) : TP p := triBase hp (half_le_neg_cos_uP hp)

theorem triP_fixed (p : ℕ) (hp : 3 ≤ p) : ∀ c ∈ C3, c • triP p hp = triP p hp :=
  fun _ hc => triBase_fixed _ _ hc

/-! ### Bundle maps -/

variable {T T' : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]
  [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T']

/-- A `K`-map which is a homotopy equivalence induces homology isomorphisms of the associated
bundles. -/
theorem bijective_hs_bunMap [Nonempty T] [Nonempty T'] (f : C(T', T))
    (hf : ∀ (k : K) t, f (k • t) = k • f t) (hf' : ∃ e : ContinuousMap.HomotopyEquiv T' T,
      e.toFun = f) (k : ℕ) : Function.Bijective (hs (TopCat.ofHom (Bun.map f hf)) k).hom := by
  obtain ⟨e, he⟩ := hf'
  have := ModelDeg5.isIso_hs_bunMap f hf k fun q _ => by
    subst he; exact inferInstanceAs (IsIso (hsIsoOfHEq e q).hom)
  exact ConcreteCategory.bijective_of_isIso _

/-- The bundle map into the image of an embedding of `K`-spaces. -/
def bunCorner (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t) (hemb : IsEmbedding ι) :
    C(Bun T', Set.range (Bun.map ι hι)) :=
  ⟨ModelDeg5.bunRangeHomeo ι hι hemb, (ModelDeg5.bunRangeHomeo ι hι hemb).continuous⟩

theorem bijective_bunCorner (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t)
    (hemb : IsEmbedding ι) (k : ℕ) :
    Function.Bijective (hs (TopCat.ofHom (bunCorner ι hι hemb)) k).hom :=
  bijective_hs_of_homeo (ModelDeg5.bunRangeHomeo ι hι hemb) k

theorem val_bunCorner (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t)
    (hemb : IsEmbedding ι) (x : Bun T') : (bunCorner ι hι hemb x : Bun T) = Bun.map ι hι x := rfl

theorem bunMap_mk_eq {f f' : C(T', T)} (hf : ∀ (k : K) t, f (k • t) = k • f t)
    (hf' : ∀ (k : K) t, f' (k • t) = k • f' t) (h : f = f') : Bun.map f hf = Bun.map f' hf' := by
  subst h; rfl

theorem orbitC3_mk (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀) (k : K) :
    orbitC3 t₀ h₀ (QuotientGroup.mk k) = k • t₀ := rfl

/-! ### `A → M⁰₅` -/

/-- The triangle circle in `T⁰₅`: `[k] ↦ k · t₀`. -/
def orbFive : C(K ⧸ C3, T0P 5) :=
  (circIncl (p := 5) le_rfl 5).comp (triIncl (N := 5) (by norm_num) (half_le_neg_cos_uP le_rfl))

theorem orbFive_smul (k : K) (x : K ⧸ C3) : orbFive (k • x) = k • orbFive x := by
  induction x using QuotientGroup.induction_on with
  | H l =>
    simp only [orbFive, ContinuousMap.comp_apply]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, triIncl_mul, circIncl_kSmul]

theorem hequiv_orbFive : ∃ e : ContinuousMap.HomotopyEquiv (K ⧸ C3) (T0P 5), e.toFun = orbFive :=
  orbit_five_hequiv (N := 5) (by norm_num) (half_le_neg_cos_uP le_rfl)

/-- **`A → M⁰₅`**: the bundle map of the triangle circle of `T⁰₅`. -/
def aFive : C(Amark, M0P 5) :=
  (bunCorner forgetC (forgetC_kSmul_T0 5) (isEmbedding_forgetC_T0 (by norm_num))).comp
    (Bun.map orbFive orbFive_smul)

theorem bijective_aFive (k : ℕ) : Function.Bijective (hs (TopCat.ofHom aFive) k).hom := by
  have : Nonempty (K ⧸ C3) := ⟨QuotientGroup.mk 1⟩
  have : Nonempty (T0P 5) := ⟨orbFive (QuotientGroup.mk 1)⟩
  exact bijective_hs_comp (bijective_hs_bunMap _ _ hequiv_orbFive k) (bijective_bunCorner _ _ _ k)

theorem forgetC_orbFive (x : K ⧸ C3) :
    forgetC (orbFive x) = orbitC3 (triP 5 (by norm_num)) (triP_fixed 5 (by norm_num)) x := by
  induction x using QuotientGroup.induction_on with
  | H l =>
    simp only [orbFive, ContinuousMap.comp_apply]
    rw [forgetC_circIncl, ← ContinuousMap.comp_apply (BLaw.mono _), mono_comp_triIncl,
      triIncl_eq_smul, orbitC3_mk]

/-- **`A → M⁰₅ ⊆ M₅` is the triangle map of `T₅`.** -/
theorem val_comp_aFive :
    (valMap (M0P 5)).comp aFive =
      triangleMap (triP 5 (by norm_num)) (triP_fixed 5 (by norm_num)) := by
  ext x
  induction x using Bun.ind with
  | h g c =>
    rw [ContinuousMap.comp_apply, valMap, ContinuousMap.coe_mk, aFive, ContinuousMap.comp_apply,
      val_bunCorner, Bun.map_mk, Bun.map_mk, triangleMap, Bun.map_mk, forgetC_orbFive]

/-! ### `M_{p-2} → M⁰_p` -/

section Step

variable {q p : ℕ}

/-- The bundle map `M_q → M⁰_p` of a `K`-map `f : T_q → T⁰_p`. -/
def mOf (hp : 3 ≤ p) (f : C(TP q, T0P p)) (hf : ∀ (k : K) t, f (k • t) = k • f t) :
    C(MP q, M0P p) :=
  (bunCorner forgetC (forgetC_kSmul_T0 p) (isEmbedding_forgetC_T0 hp)).comp (Bun.map f hf)

theorem bijective_mOf (hp : 3 ≤ p) (hq : 3 ≤ q) (f : C(TP q, T0P p))
    (hf : ∀ (k : K) t, f (k • t) = k • f t)
    (he : ∃ e : ContinuousMap.HomotopyEquiv (TP q) (T0P p), e.toFun = f) (k : ℕ) :
    Function.Bijective (hs (TopCat.ofHom (mOf hp f hf)) k).hom := by
  have : Nonempty (TP q) := ⟨triP q hq⟩
  have : Nonempty (T0P p) := ⟨f (triP q hq)⟩
  exact bijective_hs_comp (bijective_hs_bunMap _ _ he k) (bijective_bunCorner _ _ _ k)

theorem mOf_triangle (hp : 3 ≤ p) (hq : 3 ≤ q) (f : C(TP q, T0P p))
    (hf : ∀ (k : K) t, f (k • t) = k • f t) (ht : forgetC (f (triP q hq)) = triP p hp) :
    ((valMap (M0P p)).comp (mOf hp f hf)).comp (triangleMap (triP q hq) (triP_fixed q hq)) =
      triangleMap (triP p hp) (triP_fixed p hp) := by
  ext x
  induction x using Bun.ind with
  | h g c =>
    induction c using QuotientGroup.induction_on with
    | H l =>
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, valMap, ContinuousMap.coe_mk, mOf,
        ContinuousMap.comp_apply, val_bunCorner, triangleMap, Bun.map_mk, Bun.map_mk, Bun.map_mk,
        triangleMap, Bun.map_mk, orbitC3_mk, orbitC3_mk, hf, forgetC_kSmul, ht]

end Step

theorem padIter_kSmul {N : ℕ} {α : ℝ} (hα : BandParam 2 α) (j : ℕ) (k : K)
    (t : BLaw 2 N α fun _ => True) : padIter hα j (k • t) = k • padIter hα j t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change BLaw.pad hα (padIter hα j (k • t)) = k • BLaw.pad hα (padIter hα j t)
    rw [ih, pad_kSmul]

theorem padIter_two_triBase {N : ℕ} {α : ℝ} (hα : BandParam 2 α) (hN : 3 ≤ N)
    (h : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α) :
    padIter hα 2 (triBase hN h) = triBase (N := N + 2) (by omega) h := by
  have h1 := congrArg (fun f => f (QuotientGroup.mk 1)) (pad_comp_triIncl hN h hα)
  have h2 := congrArg (fun f => f (QuotientGroup.mk 1))
    (pad_comp_triIncl (N := N + 1) (by omega) h hα)
  simp only [ContinuousMap.comp_apply] at h1 h2
  change BLaw.pad hα (BLaw.pad hα (triIncl hN h (QuotientGroup.mk 1))) = _
  rw [h1, h2]
  rfl

/-- `T₅ → T⁰₇`: padding by two labels, then `C₇(u₅) ↪ C^{(7)}_7(u₇)`. -/
def fSeven : C(TP 5, T0P 7) :=
  (circIncl (p := 7) (by norm_num) 7).comp
    (padIter (N := 5) (bandParam_uP (p := 5) (by norm_num)) 2)

/-- `T₇ → T⁰₉`: padding by two labels, then `C₉(u₇) ↪ C^{(9)}_9(u₉)`. -/
def fNine : C(TP 7, T0P 9) :=
  (circIncl (p := 9) (by norm_num) 9).comp
    (padIter (N := 7) (bandParam_uP (p := 7) (by norm_num)) 2)

theorem mono_triBase {N : ℕ} {α α' : ℝ} (hN : 3 ≤ N) (h : 1 / (((1 : ℕ) : ℝ) + 1) ≤ α)
    (hαα : α ≤ α') : BLaw.mono hαα (triBase hN h) = triBase hN (h.trans hαα) := by
  have h1 := congrArg (fun f => f (QuotientGroup.mk 1)) (mono_comp_triIncl hN h hαα)
  simp only [ContinuousMap.comp_apply] at h1
  exact h1

theorem fSeven_smul (k : K) (t : TP 5) : fSeven (k • t) = k • fSeven t := by
  simp only [fSeven, ContinuousMap.comp_apply]
  rw [padIter_kSmul, circIncl_kSmul]

theorem fNine_smul (k : K) (t : TP 7) : fNine (k • t) = k • fNine t := by
  simp only [fNine, ContinuousMap.comp_apply]
  rw [padIter_kSmul, circIncl_kSmul]

theorem hequiv_fSeven : ∃ e : ContinuousMap.HomotopyEquiv (TP 5) (T0P 7), e.toFun = fSeven :=
  hequiv_comp (circle_padIter (p := 5) (by decide) (by norm_num) le_rfl _ 2)
    (circle_incl_hequiv (p := 7) (by decide) (by norm_num) (by norm_num))

theorem hequiv_fNine : ∃ e : ContinuousMap.HomotopyEquiv (TP 7) (T0P 9), e.toFun = fNine :=
  hequiv_comp (circle_padIter (p := 7) (by decide) (by norm_num) le_rfl _ 2)
    (circle_incl_hequiv (p := 9) (by decide) (by norm_num) (by norm_num))

theorem fSeven_tri : forgetC (fSeven (triP 5 (by norm_num))) = triP 7 (by norm_num) := by
  simp only [fSeven, ContinuousMap.comp_apply]
  rw [forgetC_circIncl, padIter_two_triBase, mono_triBase]

theorem fNine_tri : forgetC (fNine (triP 7 (by norm_num))) = triP 9 (by norm_num) := by
  simp only [fNine, ContinuousMap.comp_apply]
  rw [forgetC_circIncl, padIter_two_triBase, mono_triBase]

/-- **`M₅ → M⁰₇`.** -/
def mSeven : C(MP 5, M0P 7) := mOf (by norm_num) fSeven fSeven_smul

/-- **`M₇ → M⁰₉`.** -/
def mNine : C(MP 7, M0P 9) := mOf (by norm_num) fNine fNine_smul

theorem bijective_mSeven (k : ℕ) : Function.Bijective (hs (TopCat.ofHom mSeven) k).hom :=
  bijective_mOf _ (by norm_num) _ _ hequiv_fSeven k

theorem bijective_mNine (k : ℕ) : Function.Bijective (hs (TopCat.ofHom mNine) k).hom :=
  bijective_mOf _ (by norm_num) _ _ hequiv_fNine k

theorem mSeven_triangle :
    ((valMap (M0P 7)).comp mSeven).comp (triangleMap (triP 5 (by norm_num))
      (triP_fixed 5 (by norm_num))) =
      triangleMap (triP 7 (by norm_num)) (triP_fixed 7 (by norm_num)) :=
  mOf_triangle _ _ _ _ fSeven_tri

theorem mNine_triangle :
    ((valMap (M0P 9)).comp mNine).comp (triangleMap (triP 7 (by norm_num))
      (triP_fixed 7 (by norm_num))) =
      triangleMap (triP 9 (by norm_num)) (triP_fixed 9 (by norm_num)) :=
  mOf_triangle _ _ _ _ fNine_tri

end SphericalRips.MarkLadder
