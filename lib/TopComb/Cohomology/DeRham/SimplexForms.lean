module

public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import TopComb.Cohomology.DeRham.AcyclicModels
public import TauCeti.Analysis.Calculus.DifferentialForm.Simplex
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.MeasureTheory.Integral.FullSimplex

public section

/-!
# Smooth forms on the standard simplex

The model for products of forms: smooth forms on the standard simplex `Δⁿ ⊆ ℝⁿ`, extended by
zero, with the exterior derivative within `Δⁿ`, pullback along the affine maps of simplicial
operators, the Poincaré contraction to the vertex `0`, and the defect
`D(x, y) = ∫_Δ x ∧ y - (∫_front x)(∫_back y)`. Stokes' theorem, the Leibniz rule and the
Alexander–Whitney face combinatorics give the axioms of `AcyclicModels.Models`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SimplexForms.lean`.
-/

noncomputable section
open TauCeti Set Finset CategoryTheory
open scoped ContDiff Simplicial

namespace TopComb.SimplexForms

/-- Barycentric weights of a point of `ℝᵐ`. -/
private abbrev bary {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Fin (m + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ k, x k) (fun k ↦ x k)

private theorem sum_bary {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ∑ i, bary x i = 1 := by
  simp [bary, Fin.sum_univ_succ]

private theorem bary_simplexMapAmbient {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin m)) (i' : Fin (n + 1)) :
    bary (simplexMapAmbient f x) i' = ∑ i with f i = i', bary x i := by
  induction i' using Fin.cases with
  | succ k => simp [bary, simplexMapAmbient_apply]
  | zero =>
    have h := sum_bary x
    rw [← Finset.sum_fiberwise Finset.univ f, Fin.sum_univ_succ] at h
    have e : ∀ k : Fin n, simplexMapAmbient f x k = ∑ i with f i = k.succ, bary x i :=
      fun k ↦ simplexMapAmbient_apply f x k
    simp only [bary, Fin.cons_zero, e]
    linarith

theorem simplexMapAmbient_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) (x : EuclideanSpace ℝ (Fin l)) :
    simplexMapAmbient (g ∘ f) x = simplexMapAmbient g (simplexMapAmbient f x) := by
  ext j
  rw [simplexMapAmbient_apply, simplexMapAmbient_apply]
  change ∑ i with g (f i) = j.succ, bary x i = ∑ i with g i = j.succ, bary _ i
  simp_rw [bary_simplexMapAmbient]
  rw [← Finset.sum_fiberwise _ f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro hb; exact ⟨by rw [hb]; exact ha, hb⟩
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_filter] at hb
    exact absurd (hb.2 ▸ hb.1.2) ha

abbrev 𝔼 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Δ (n : ℕ) : Set (𝔼 n) := fullSimplex n
abbrev Form (n k : ℕ) := 𝔼 n → 𝔼 n [⋀^Fin k]→L[ℝ] ℝ

/-- The affine map of a simplicial operator. -/
abbrev aff {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : 𝔼 m →ᴬ[ℝ] 𝔼 n := simplexMapAmbient f.toOrderHom

theorem aff_comp {l m n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) : aff (f ≫ g) = (aff g).comp (aff f) := by
  ext1 x
  exact simplexMapAmbient_comp f.toOrderHom g.toOrderHom x

theorem contLinear_aff_comp {l m n : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (aff (f ≫ g)).contLinear = (aff g).contLinear.comp (aff f).contLinear := by
  rw [aff_comp]; rfl

/-- Flat pullback along the affine map of a simplicial operator. -/
def pbRaw {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (φ : Form n k) : Form m k :=
  fun y ↦ (φ (aff f y)).compContinuousLinearMap (aff f).contLinear

/-- Smooth forms on the simplex, extended by zero. -/
def A (n k : ℕ) : Submodule ℝ (Form n k) where
  carrier := {φ | ContDiffOn ℝ ∞ φ (Δ n) ∧ ∀ x ∉ Δ n, φ x = 0}
  add_mem' ha hb := ⟨ha.1.add hb.1, fun x hx ↦ by simp [ha.2 x hx, hb.2 x hx]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
  smul_mem' c _ ha := ⟨ha.1.const_smul c, fun x hx ↦ by simp [ha.2 x hx]⟩

def cut {n k : ℕ} (φ : Form n k) : Form n k := (Δ n).indicator φ

theorem cut_of_mem {n k : ℕ} (φ : Form n k) {x : 𝔼 n} (hx : x ∈ Δ n) : cut φ x = φ x :=
  Set.indicator_of_mem hx _

theorem cut_mem {n k : ℕ} {φ : Form n k} (h : ContDiffOn ℝ ∞ φ (Δ n)) : cut φ ∈ A n k :=
  ⟨h.congr fun _ hx ↦ cut_of_mem φ hx, fun _ hx ↦ Set.indicator_of_notMem hx _⟩

theorem A_ext {n k : ℕ} {a b : A n k} (h : EqOn (a : Form n k) b (Δ n)) : a = b := by
  refine Subtype.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ Δ n
  · exact h hx
  · exact (a.2.2 x hx).trans (b.2.2 x hx).symm

theorem A_smooth {n k : ℕ} (a : A n k) : ContDiffOn ℝ ∞ (a : Form n k) (Δ n) := a.2.1

/-- A linear operator on smooth forms on simplices, from an operation that is linear on the
simplex. -/
def mkOp {n k m l : ℕ} (T : Form n k → Form m l) (hT : ∀ φ ∈ A n k, ContDiffOn ℝ ∞ (T φ) (Δ m))
    (hadd : ∀ φ₁ ∈ A n k, ∀ φ₂ ∈ A n k, EqOn (T (φ₁ + φ₂)) (T φ₁ + T φ₂) (Δ m))
    (hsmul : ∀ c : ℝ, ∀ φ ∈ A n k, EqOn (T (c • φ)) (c • T φ) (Δ m)) :
    A n k →ₗ[ℝ] A m l where
  toFun φ := ⟨cut (T φ), cut_mem (hT φ φ.2)⟩
  map_add' a b := A_ext fun x hx ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, cut_of_mem _ hx]
    exact hadd a a.2 b b.2 hx
  map_smul' c a := A_ext fun x hx ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, cut_of_mem _ hx, RingHom.id_apply]
    exact hsmul c a a.2 hx

theorem mkOp_apply {n k m l : ℕ} {T : Form n k → Form m l} {hT hadd hsmul} (φ : A n k) {x : 𝔼 m}
    (hx : x ∈ Δ m) : (mkOp T hT hadd hsmul φ : Form m l) x = T φ x := cut_of_mem _ hx

theorem diffWithin {n k : ℕ} (a : A n k) {x : 𝔼 n} (hx : x ∈ Δ n) :
    DifferentiableWithinAt ℝ (a : Form n k) (Δ n) x :=
  (A_smooth a).differentiableOn (by simp) x hx

/-! ### The exterior derivative -/

def d {n k : ℕ} : A n k →ₗ[ℝ] A n (k + 1) :=
  mkOp (fun φ ↦ extDerivWithin φ (Δ n))
    (fun _ h ↦ contDiffOn_extDerivWithin h.1 (uniqueDiffOn_fullSimplex n) (by simp))
    (fun a ha b hb x hx ↦ extDerivWithin_add (uniqueDiffOn_fullSimplex n x hx)
      (diffWithin ⟨a, ha⟩ hx) (diffWithin ⟨b, hb⟩ hx))
    (fun c a _ x hx ↦ extDerivWithin_smul c a (uniqueDiffOn_fullSimplex n x hx))

theorem d_apply {n k : ℕ} (a : A n k) {x : 𝔼 n} (hx : x ∈ Δ n) :
    (d a : Form n (k + 1)) x = extDerivWithin (a : Form n k) (Δ n) x := mkOp_apply a hx

/-- `extDerivWithin` of a cut form. -/
theorem extDerivWithin_cut {n k : ℕ} (φ : Form n k) {x : 𝔼 n} (hx : x ∈ Δ n) :
    extDerivWithin (cut φ) (Δ n) x = extDerivWithin φ (Δ n) x :=
  extDerivWithin_congr' (fun _ hy ↦ cut_of_mem φ hy) hx

/-! ### Pullback along simplicial operators -/

theorem contDiffOn_pbRaw {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {φ : Form n k}
    (h : ContDiffOn ℝ ∞ φ (Δ n)) : ContDiffOn ℝ ∞ (pbRaw f φ) (Δ m) := by
  have := (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k)
    (aff f).contLinear).contDiff.comp_contDiffOn
      (h.comp (aff f).contDiff.contDiffOn (mapsTo_simplexMapAmbient _))
  exact this.congr fun y _ ↦ rfl

def pb {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : A n k →ₗ[ℝ] A m k :=
  mkOp (pbRaw f) (fun _ h ↦ contDiffOn_pbRaw f h.1)
    (fun _ _ _ _ y _ ↦ by ext; simp [pbRaw])
    (fun _ _ _ y _ ↦ by ext; simp [pbRaw])

theorem pb_apply {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : A n k) {y : 𝔼 m} (hy : y ∈ Δ m) :
    (pb f a : Form m k) y = ((a : Form n k) (aff f y)).compContinuousLinearMap (aff f).contLinear :=
  mkOp_apply a hy

theorem pb_comp {l m n k : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (a : A n k) :
    pb f (pb g a) = pb (f ≫ g) a := A_ext fun y hy ↦ by
  rw [pb_apply _ _ hy, pb_apply _ _ hy, pb_apply _ _ (mapsTo_simplexMapAmbient _ hy),
    contLinear_aff_comp, aff_comp]
  rfl

/-- Exterior differentiation commutes with affine pullback within sets. -/
theorem extDerivWithin_affine_pullback {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : ℕ}
    (L : E →ᴬ[ℝ] E') {φ : E' → E' [⋀^Fin k]→L[ℝ] ℝ}
    {s : Set E} {t : Set E'} {x : E} (hs : UniqueDiffWithinAt ℝ s x)
    (hφ : DifferentiableWithinAt ℝ φ t (L x)) (hL : MapsTo L s t) :
    extDerivWithin (fun y ↦ (φ (L y)).compContinuousLinearMap L.contLinear) s x =
      (extDerivWithin φ t (L x)).compContinuousLinearMap L.contLinear := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k) L.contLinear
  have hd := (C.hasFDerivAt.comp_hasFDerivWithinAt x
    (hφ.hasFDerivWithinAt.comp x L.hasFDerivWithinAt hL)).fderivWithin hs
  change fderivWithin ℝ (fun y ↦ (φ (L y)).compContinuousLinearMap L.contLinear) s x =
    C.comp ((fderivWithin ℝ φ t (L x)).comp L.contLinear) at hd
  ext v
  simp only [extDerivWithin, hd, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem pb_d {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : A n k) : pb f (d a) = d (pb f a) := A_ext fun y hy ↦ by
  have hfy := mapsTo_simplexMapAmbient f.toOrderHom hy
  rw [pb_apply _ _ hy, d_apply _ hy, d_apply _ hfy]
  change _ = extDerivWithin (cut (pbRaw f (a : Form n k))) (Δ m) y
  rw [extDerivWithin_cut _ hy]
  exact (extDerivWithin_affine_pullback (aff f) (uniqueDiffOn_fullSimplex m y hy)
    (diffWithin a hfy) (mapsTo_simplexMapAmbient _)).symm

/-! ### The Poincaré contraction to the vertex `0` -/

theorem segment_subset {n : ℕ} {x : 𝔼 n} (hx : x ∈ Δ n) : segment ℝ 0 x ⊆ Δ n :=
  (convex_fullSimplex n).segment_subset (zero_mem_fullSimplex n) hx

def K {n k : ℕ} : A n (k + 1) →ₗ[ℝ] A n k :=
  mkOp (poincareHomotopy 0)
    (fun _ h ↦ (convex_fullSimplex n).contDiffOn_poincareHomotopy (uniqueDiffOn_fullSimplex n)
      (zero_mem_fullSimplex n) (r := ⊤) h.1)
    (fun a ha b hb x hx ↦ poincareHomotopy_add_apply
      (ha.1.continuousOn.mono (segment_subset hx)) (hb.1.continuousOn.mono (segment_subset hx)))
    (fun c a _ x _ ↦ by rw [poincareHomotopy_smul])

theorem K_apply {n k : ℕ} (a : A n (k + 1)) {x : 𝔼 n} (hx : x ∈ Δ n) :
    (K a : Form n k) x = poincareHomotopy 0 (a : Form n (k + 1)) x := mkOp_apply a hx

theorem poincare_cut {n k : ℕ} (φ : Form n (k + 1)) {x : 𝔼 n} (hx : x ∈ Δ n) :
    poincareHomotopy 0 (cut φ) x = poincareHomotopy 0 φ x :=
  poincareHomotopy_congr fun _ hy ↦ cut_of_mem φ (segment_subset hx hy)

def π {n : ℕ} : A n 0 →ₗ[ℝ] A n 0 :=
  mkOp (fun φ _ ↦ φ 0) (fun _ _ ↦ contDiffOn_const) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl)

theorem K_d {n k : ℕ} (a : A n (k + 1)) : K (d a) + d (K a) = a := A_ext fun x hx ↦ by
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [K_apply (d a) hx, d_apply (K a) hx]
  change poincareHomotopy 0 (cut _) x + extDerivWithin (cut _) (Δ n) x = _
  rw [poincare_cut (extDerivWithin (a : Form n (k + 1)) (Δ n)) hx,
    extDerivWithin_cut (poincareHomotopy 0 (a : Form n (k + 1))) hx]
  refine (add_comm _ _).trans ?_
  exact (convex_fullSimplex n).extDerivWithin_poincareHomotopy_add_poincareHomotopy_extDerivWithin
    (uniqueDiffOn_fullSimplex n) (zero_mem_fullSimplex n) ((A_smooth a).of_le (by simp)) hx

theorem K_d_zero {n : ℕ} (a : A n 0) : K (d a) = a - π a := A_ext fun x hx ↦ by
  simp only [Submodule.coe_sub, Pi.sub_apply]
  rw [K_apply (d a) hx]
  change poincareHomotopy 0 (cut _) x = _ - cut _ x
  rw [poincare_cut _ hx, cut_of_mem _ hx]
  exact ((convex_fullSimplex n).starConvex (zero_mem_fullSimplex n)).poincareHomotopy_extDerivWithin_eq_sub
    (uniqueDiffOn_fullSimplex n) ((A_smooth a).of_le (by simp)) hx

theorem d_π {n : ℕ} (a : A n 0) : d (π a) = 0 := A_ext fun x hx ↦ by
  rw [d_apply (π a) hx]
  change extDerivWithin (cut _) (Δ n) x = 0
  rw [extDerivWithin_cut _ hx]
  ext v
  simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-! ### Combinatorics of front and back faces -/

section Comb
open SimplexCategory

private theorem hom_ext' {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ j : Fin (m + 1), (f.toOrderHom j : ℕ) = g.toOrderHom j) : f = g := by
  ext j; exact h j

private theorem val_δ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((δ i).toOrderHom j : ℕ) = if (j : ℕ) < i then (j : ℕ) else (j : ℕ) + 1 := by
  change ((i.succAbove j : Fin (n + 2)) : ℕ) = _
  rcases lt_or_ge (j : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp [show ¬ (j : ℕ) < i by omega]

private theorem val_sub {n : ℕ} (a l : ℕ) (h : a + l ≤ n) (j : Fin (l + 1)) :
    ((subinterval a l h).toOrderHom j : ℕ) = j + a := rfl

variable {p q : ℕ}

theorem aw_a (j : Fin (p + 1)) :
    subinterval (n := p + q) 0 p (by omega) ≫ δ ⟨j, by omega⟩ =
      δ j.castSucc ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [val_sub, Fin.val_castSucc] at * <;> omega

theorem aw_b (j : Fin (q + 1)) :
    subinterval (n := p + q) 0 p (by omega) ≫ δ ⟨p + 1 + j, by omega⟩ =
      subinterval (n := p + q + 1) 0 p (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [val_sub] at *
    omega

theorem aw_c (j : Fin (p + 1)) :
    subinterval (n := p + q) p q (by omega) ≫ δ ⟨j, by omega⟩ =
      subinterval (n := p + q + 1) (p + 1) q (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [val_sub] at * <;> omega

theorem aw_d (j : Fin (q + 1)) :
    subinterval (n := p + q) p q (by omega) ≫ δ ⟨p + 1 + j, by omega⟩ =
      δ j.succ ≫ subinterval (n := p + q + 1) p (q + 1) (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [val_sub, Fin.val_succ] at * <;> omega

theorem aw_e : δ (Fin.last (p + 1)) ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega) =
    subinterval (n := p + q + 1) 0 p (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [Fin.val_last] at *
    omega

theorem aw_f : δ 0 ≫ subinterval (n := p + q + 1) p (q + 1) (by omega) =
    subinterval (n := p + q + 1) (p + 1) q (by omega) :=
  hom_ext' fun k ↦ by
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, val_sub]
    simp only [val_δ]
    split_ifs <;> simp only [Fin.val_zero] at * <;> omega

theorem sum_split (f : Fin (p + q + 2) → ℝ) :
    ∑ i, f i = ∑ j : Fin (p + 1), f ⟨j, by omega⟩ + ∑ j : Fin (q + 1), f ⟨p + 1 + j, by omega⟩ := by
  let g : ℕ → ℝ := fun i ↦ if h : i < p + q + 2 then f ⟨i, h⟩ else 0
  have h1 : ∑ i, f i = ∑ i ∈ Finset.range (p + 1 + (q + 1)), g i := by
    rw [show p + 1 + (q + 1) = p + q + 2 by omega, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
  rw [h1, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [g, show (j : ℕ) < p + q + 2 by omega]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [g, show p + 1 + (j : ℕ) < p + q + 2 by omega]

/-- The Leibniz rule for the Alexander–Whitney product of functions of faces. -/
theorem aw_leibniz (F : (⦋p⦌ ⟶ ⦋p + q + 1⦌) → ℝ) (G : (⦋q⦌ ⟶ ⦋p + q + 1⦌) → ℝ) :
    ∑ i : Fin (p + q + 2), (-1 : ℝ) ^ (i : ℕ) *
        (F (subinterval (n := p + q) 0 p (by omega) ≫ δ i) *
          G (subinterval (n := p + q) p q (by omega) ≫ δ i)) =
      (∑ j : Fin (p + 2), (-1 : ℝ) ^ (j : ℕ) *
          F (δ j ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega))) *
          G (subinterval (n := p + q + 1) (p + 1) q (by omega)) +
        (-1 : ℝ) ^ p * (F (subinterval (n := p + q + 1) 0 p (by omega)) *
          ∑ j : Fin (q + 2), (-1 : ℝ) ^ (j : ℕ) *
            G (δ j ≫ subinterval (n := p + q + 1) p (q + 1) (by omega))) := by
  have hL := sum_split (p := p) (q := q) fun i ↦ (-1 : ℝ) ^ (i : ℕ) *
        (F (subinterval (n := p + q) 0 p (by omega) ≫ δ i) *
          G (subinterval (n := p + q) p q (by omega) ≫ δ i))
  have hR1 := Fin.sum_univ_castSucc fun j : Fin (p + 2) ↦ (-1 : ℝ) ^ (j : ℕ) *
          F (δ j ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega))
  have hR2 := Fin.sum_univ_succ fun j : Fin (q + 2) ↦ (-1 : ℝ) ^ (j : ℕ) *
            G (δ j ≫ subinterval (n := p + q + 1) p (q + 1) (by omega))
  simp only [aw_a, aw_b, aw_c, aw_d, aw_e, aw_f, Fin.val_castSucc, Fin.val_last, Fin.val_succ,
    Fin.val_zero, pow_zero, one_mul] at hL hR1 hR2
  rw [hL, hR1, hR2]
  have hS1 : ∑ j : Fin (p + 1), (-1 : ℝ) ^ (j : ℕ) *
      (F (δ j.castSucc ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega)) *
        G (subinterval (n := p + q + 1) (p + 1) q (by omega))) =
      (∑ j : Fin (p + 1), (-1 : ℝ) ^ (j : ℕ) *
        F (δ j.castSucc ≫ subinterval (n := p + q + 1) 0 (p + 1) (by omega))) *
        G (subinterval (n := p + q + 1) (p + 1) q (by omega)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS2 : ∑ j : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (j : ℕ)) *
      (F (subinterval (n := p + q + 1) 0 p (by omega)) *
        G (δ j.succ ≫ subinterval (n := p + q + 1) p (q + 1) (by omega))) =
      (-1 : ℝ) ^ p * (F (subinterval (n := p + q + 1) 0 p (by omega)) *
        ∑ j : Fin (q + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) *
          G (δ j.succ ≫ subinterval (n := p + q + 1) p (q + 1) (by omega))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add, pow_add, pow_add]; ring
  rw [hS1, hS2]; ring

end Comb

/-! ### Integrals over the simplex -/

open MeasureTheory

@[expose] def e (n : ℕ) : Fin n → 𝔼 n := fun i ↦ EuclideanSpace.single i 1

theorem integrableOn_eval {n k : ℕ} {φ : Form n k} (h : ContinuousOn φ (Δ n)) (v : Fin k → 𝔼 n) :
    IntegrableOn (fun y ↦ φ y v) (Δ n) :=
  ((ContinuousAlternatingMap.apply ℝ (𝔼 n) ℝ v).continuous.comp_continuousOn h).integrableOn_compact
    (isCompact_fullSimplex n)

/-- Integration of a top-degree form over the standard simplex. -/
@[expose] def ev {n : ℕ} : A n n →ₗ[ℝ] ℝ where
  toFun a := ∫ y in Δ n, (a : Form n n) y (e n)
  map_add' a b := by
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    exact integral_add (integrableOn_eval (A_smooth a).continuousOn _)
      (integrableOn_eval (A_smooth b).continuousOn _)
  map_smul' c a := by
    simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    exact integral_const_mul c _

theorem ev_apply {n : ℕ} (a : A n n) : ev a = ∫ y in Δ n, (a : Form n n) y (e n) := rfl

/-- Stokes' theorem on the standard simplex. -/
theorem ev_d {p : ℕ} (a : A (p + 1) p) :
    ev (d a) = ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) * ev (pb (SimplexCategory.δ i) a) := by
  have hs := ContDiffOn.integral_extDerivWithin_fullSimplex ((A_smooth a).of_le (by simp))
  rw [ev_apply, setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet
    (fun y hy ↦ by rw [d_apply a hy])]
  refine hs.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_eq_mul, ev_apply]
  congr 1
  refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun y hy ↦ ?_
  rw [pb_apply _ _ hy]
  rfl

/-- Integration over the face of the simplex given by a simplicial operator. -/
@[expose] def faceInt {k N : ℕ} (τ : ⦋k⦌ ⟶ ⦋N⦌) : A N k →ₗ[ℝ] ℝ := ev ∘ₗ pb τ

theorem faceInt_pb {k m N : ℕ} (τ : ⦋k⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋N⦌) (a : A N k) :
    faceInt τ (pb f a) = faceInt (τ ≫ f) a := by
  simp only [faceInt, LinearMap.comp_apply, pb_comp]

theorem faceInt_d {k N : ℕ} (τ : ⦋k + 1⦌ ⟶ ⦋N⦌) (a : A N k) :
    faceInt τ (d a) = ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * faceInt (SimplexCategory.δ j ≫ τ) a := by
  simp only [faceInt, LinearMap.comp_apply, pb_d, ev_d, pb_comp]

theorem integral_Δ0 (f : 𝔼 0 → ℝ) : ∫ y in Δ 0, f y = f 0 := by
  rw [setIntegral_congr_fun (isClosed_fullSimplex 0).measurableSet (g := fun _ ↦ f 0)
    (fun y _ ↦ by rw [Subsingleton.elim y 0]), setIntegral_const, volume_real_fullSimplex_zero,
    one_smul]

/-! ### The defect pairing -/

theorem contDiffOn_wedge {n p q : ℕ} (a : A n p) (b : A n q) :
    ContDiffOn ℝ ∞ (fun y ↦ ContinuousAlternatingMap.wedge ((a : Form n p) y) ((b : Form n q) y))
      (Δ n) := by
  simpa only [ContinuousAlternatingMap.wedge_def] using
    (contDiffOn_const (c := ContinuousLinearMap.mul ℝ ℝ)).pairedWedge (A_smooth a) (A_smooth b)

/-- The integral of the wedge product over the simplex. -/
@[expose] def W {n p q : ℕ} (h : p + q = n) : A n p →ₗ[ℝ] A n q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b ↦ ∫ y in Δ n,
      ContinuousAlternatingMap.wedge ((a : Form n p) y) ((b : Form n q) y)
        (fun i ↦ e n (Fin.cast h i)))
    (fun a a' b ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.wedge_add_left,
        ContinuousAlternatingMap.add_apply]
      exact integral_add (integrableOn_eval (contDiffOn_wedge a b).continuousOn _)
        (integrableOn_eval (contDiffOn_wedge a' b).continuousOn _))
    (fun c a b ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.wedge_smul_left,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _)
    (fun a b b' ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.wedge_add_right,
        ContinuousAlternatingMap.add_apply]
      exact integral_add (integrableOn_eval (contDiffOn_wedge a b).continuousOn _)
        (integrableOn_eval (contDiffOn_wedge a b').continuousOn _))
    (fun c a b ↦ by
      simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.wedge_smul_right,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _)

theorem W_apply {n p q : ℕ} (h : p + q = n) (a : A n p) (b : A n q) :
    W h a b = ∫ y in Δ n, ContinuousAlternatingMap.wedge ((a : Form n p) y) ((b : Form n q) y)
        (fun i ↦ e n (Fin.cast h i)) := rfl

/-- The Alexander–Whitney product of the integrals over the front and back faces. -/
@[expose] def C {n p q : ℕ} (h : p + q = n) : A n p →ₗ[ℝ] A n q →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (faceInt (SimplexCategory.subinterval 0 p (by omega)))
    (faceInt (SimplexCategory.subinterval p q (by omega)))

theorem C_apply {n p q : ℕ} (h : p + q = n) (a : A n p) (b : A n q) :
    C h a b = faceInt (SimplexCategory.subinterval 0 p (by omega)) a *
      faceInt (SimplexCategory.subinterval p q (by omega)) b := rfl

open Classical in
@[expose] def D {n p q : ℕ} : A n p →ₗ[ℝ] A n q →ₗ[ℝ] ℝ := if h : p + q = n then W h - C h else 0

theorem D_of {n p q : ℕ} (h : p + q = n) (a : A n p) (b : A n q) : D a b = W h a b - C h a b := by
  simp [D, h]

theorem D_zero (a b : A 0 0) : D a b = 0 := by
  rw [D_of rfl, W_apply, C_apply]
  simp only [faceInt, LinearMap.comp_apply]
  rw [ev_apply, ev_apply, integral_Δ0, integral_Δ0, integral_Δ0, pb_apply _ _ (zero_mem_fullSimplex 0),
    pb_apply _ _ (zero_mem_fullSimplex 0)]
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_right]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.mul_apply']
  rw [sub_eq_zero]
  have h0 : (aff (SimplexCategory.subinterval (n := 0) 0 0 (by omega))) 0 = 0 :=
    Subsingleton.elim _ _
  rw [h0]
  congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _

theorem W_chain {p q : ℕ} (x : A (p + q + 1) p) (y : A (p + q + 1) q) :
    ∑ i : Fin (p + q + 2), (-1 : ℝ) ^ (i : ℕ) *
        W rfl (pb (SimplexCategory.δ i) x) (pb (SimplexCategory.δ i) y) =
      W (show p + 1 + q = p + q + 1 by omega) (d x) y +
        (-1 : ℝ) ^ p * W (show p + (q + 1) = p + q + 1 by omega) x (d y) := by
  have hs := ContDiffOn.integral_extDerivWithin_fullSimplex
    ((contDiffOn_wedge x y).of_le (by simp))
  have hL : ∀ i : Fin (p + q + 2),
      W rfl (pb (SimplexCategory.δ i) x) (pb (SimplexCategory.δ i) y) =
      ∫ z in fullSimplex (p + q), ContinuousAlternatingMap.wedge
        ((x : Form _ p) (simplexMapAmbient i.succAbove z))
        ((y : Form _ q) (simplexMapAmbient i.succAbove z))
        (fun k ↦ (simplexMapAmbient i.succAbove).contLinear (EuclideanSpace.single k 1)) := by
    intro i
    rw [W_apply]
    refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun z hz ↦ ?_
    rw [pb_apply _ _ hz, pb_apply _ _ hz, ContinuousAlternatingMap.wedge_compContinuousLinearMap]
    simp only [Fin.cast_eq_self]
    rfl
  have hR : W (show p + 1 + q = p + q + 1 by omega) (d x) y +
      (-1 : ℝ) ^ p * W (show p + (q + 1) = p + q + 1 by omega) x (d y) =
      ∫ z in fullSimplex (p + q + 1), extDerivWithin
        (fun z ↦ ContinuousAlternatingMap.wedge ((x : Form _ p) z) ((y : Form _ q) z))
        (fullSimplex (p + q + 1)) z (fun i ↦ EuclideanSpace.single i 1) := by
    rw [W_apply, W_apply, ← integral_const_mul, ← integral_add
      (integrableOn_eval (contDiffOn_wedge (d x) y).continuousOn _)
      ((integrableOn_eval (contDiffOn_wedge x (d y)).continuousOn _).const_mul _)]
    refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun z hz ↦ ?_
    rw [d_apply x hz, d_apply y hz]
    have := extDerivWithin_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (uniqueDiffOn_fullSimplex _ z hz) (diffWithin x hz) (diffWithin y hz)
      (fun i ↦ EuclideanSpace.single i 1)
    simp only [ContinuousAlternatingMap.wedge_def] at this ⊢
    rw [this, smul_eq_mul]
    rfl
  simp_rw [hL]
  rw [hR, hs]
  simp only [smul_eq_mul]

theorem C_chain {p q : ℕ} (x : A (p + q + 1) p) (y : A (p + q + 1) q) :
    ∑ i : Fin (p + q + 2), (-1 : ℝ) ^ (i : ℕ) *
        C rfl (pb (SimplexCategory.δ i) x) (pb (SimplexCategory.δ i) y) =
      C (show p + 1 + q = p + q + 1 by omega) (d x) y +
        (-1 : ℝ) ^ p * C (show p + (q + 1) = p + q + 1 by omega) x (d y) := by
  simp only [C_apply, faceInt_pb, faceInt_d]
  exact aw_leibniz (fun τ ↦ faceInt τ x) (fun τ ↦ faceInt τ y)

theorem D_chain {n p q : ℕ} (x : A (n + 1) p) (y : A (n + 1) q) (h : p + q = n) :
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        D (pb (SimplexCategory.δ i) x) (pb (SimplexCategory.δ i) y) =
      D (d x) y + (-1 : ℝ) ^ p * D x (d y) := by
  subst h
  rw [D_of (show p + 1 + q = p + q + 1 by omega), D_of (show p + (q + 1) = p + q + 1 by omega)]
  simp only [D_of rfl, mul_sub, Finset.sum_sub_distrib]
  linear_combination W_chain x y - C_chain x y

/-- Smooth forms on standard simplices form a model for acyclic models. -/
@[expose] def model : AcyclicModels.Models where
  A := fun n k ↦ A n k
  d := d
  face i := pb (SimplexCategory.δ i)
  K := K
  π := π
  D := D
  face_d i x := pb_d _ x
  face_face i j x hij := by rw [pb_comp, pb_comp, SimplexCategory.δ_comp_δ hij]
  K_d := K_d
  K_d_zero := K_d_zero
  d_π := d_π
  D_zero := D_zero
  D_chain x y h := D_chain x y h

end TopComb.SimplexForms
