import SphericalRips.RipsPentAdm
import SphericalRips.RipsPentFrame
import SphericalRips.RipsLawInitConc

/-!
# The pentagon-free recovery `R⁰ : B⁰_N(t) → Q_d`

Manuscript, Section `sec:second`, the paragraphs after Lemma `lem:colors`. For a law `μ` of
`B⁰_N(t)` (pentagon-free support, bound `t` in the no-small-circuit band), let `mₖ` be the mass
and `bₖ` the conditional mean of the `k`-th group of Lemma `lem:colors`. The centered means
`bₖ - (1/(d+1)) ∑ⱼ bⱼ` span `ℝ^d` (`spans_colCen`), and the orthogonal polar factor of the
linear map sending a fixed regular simplex to them (module `RipsPentFrame`) gives an inscribed
regular simplex `R⁰(μ) ∈ Q_d`.

In the non-merging law spaces (`BLaw`, a law is a weighted labeled tuple up to deleting zero
weights and relabeling) the groups are computed on the support `spt p` of the weights:

* `colMass`, `colMom`, `colMean`, `colCen`, `recVec`: masses, first moments, conditional means,
  centered means and the recovered simplex for a coloring `c` of the labels;
* `SptCol x p c`: `c` colors the support as in Lemma `lem:colors`; by uniqueness of the coloring
  (`IsColoring.exists_perm`) the recovered simplex does not depend on the coloring up to
  relabeling its vertices (`recVec_perm`), so its law does not (`recF_eq`);
* `recCol`: the coloring read off from the set of support points (pentagon-free, so Lemma
  `lem:colors` applies to it); it depends only on the key of the law, which gives
  `recF_eq_of_lawKey_eq` (`R⁰` is well defined on laws, also across different `N`);
* `continuous_recF`: **continuity of `R⁰`**: near any tuple the list of positive bases is locally
  constant (Lemma `lem:band`(2)), so a fixed coloring of all labels stays valid and the masses,
  means and polar factor vary continuously (`continuousAt_recVec`, `continuousOn_sqrt`);
* `recZero hα : C(B⁰_N(α), Q_d)`: the map `R⁰`; `recZero_mono`, `recZero_pad`: it commutes with
  the inclusions in the level and in `N`;
* `recF_simplexTup` (module `RipsPentNoPent`): `R⁰` of the uniform law on an inscribed regular
  simplex is that simplex.
-/

noncomputable section

open Finset Topology Filter Real
open scoped RealInnerProductSpace
open TopComb TopComb.CriticalSphere TopComb.Rips.Plateau TopComb.Discontinuity

namespace SphericalRips.Law

/-! ## Colorings and points -/

section Comp

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

/-- A positive basis spans: only `0` is orthogonal to all its points. -/
theorem IsPosBasis.eq_zero_of_inner {B : Finset ι} (hB : IsPosBasis x B) {u : Eu m}
    (h : ∀ i ∈ B, ⟪x i, u⟫ = 0) : u = 0 := by
  obtain ⟨e, he, hBe⟩ := exists_enum hB.card
  have hdet := ((isPosBasis_iff_of_enum he hBe).mp hB).1
  obtain ⟨h1, -⟩ := augSol_spec hdet u
  have h2 : ⟪∑ l, augSol x e u l • x (e l), u⟫ = 0 := by
    rw [sum_inner]
    refine sum_eq_zero fun l _ => ?_
    rw [real_inner_smul_left, h (e l) (hBe ▸ mem_image_of_mem e (mem_univ l)), mul_zero]
  rw [h1] at h2
  exact inner_self_eq_zero.mp h2

/-- A coloring of the points gives a coloring of the labels. -/
theorem IsColoring.comp {S : Finset ι} {γ : Eu m → Fin (m + 1)}
    (hγ : IsColoring (id : Eu m → Eu m) (S.image x) γ) (hN : NoSmall x S)
    (hN' : NoSmall (id : Eu m → Eu m) (S.image x)) : IsColoring x S (γ ∘ x) := by
  refine ⟨fun B hBS => ?_, fun k => ?_⟩
  · have hBP : B.image x ⊆ S.image x := image_subset_image hBS
    constructor
    · intro hB
      have hinj := hB.injOn
      have hT := (hγ.1 _ hBP).mp ((isPosBasis_iff_image hN hN' hBS hBP hinj).mp hB)
      refine ⟨by rw [← card_image_of_injOn hinj, hT.1], fun i hi j hj hij => ?_⟩
      exact hinj hi hj (hT.2 (mem_coe.mpr (mem_image_of_mem x hi))
        (mem_coe.mpr (mem_image_of_mem x hj)) hij)
    · intro hT
      have hinj : Set.InjOn x B := fun i hi j hj hij =>
        hT.2 hi hj (by simp only [Function.comp_apply, hij])
      refine (isPosBasis_iff_image hN hN' hBS hBP hinj).mpr ((hγ.1 _ hBP).mpr ⟨?_, ?_⟩)
      · rw [card_image_of_injOn hinj, hT.1]
      · intro v hv w hw hvw
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hv)
        obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hw)
        rw [hT.2 hi hj hvw]
  · obtain ⟨v, hv, hvk⟩ := hγ.2 k
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact ⟨i, hi, hvk⟩

end Comp

/-! ## Masses, means and the recovered simplex of a coloring -/

section Data

variable {n N : ℕ}

/-- The mass `mₖ` of the color class `k`. -/
def colMass (c : Fin N → Fin (n + 2)) (p : Fin N → ℝ) (k : Fin (n + 2)) : ℝ :=
  ∑ i, if c i = k then p i else 0

/-- The first moment of the color class `k`. -/
def colMom (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : Eu (n + 1) :=
  ∑ i, if c i = k then p i • x i else 0

/-- The conditional mean `bₖ` of the color class `k`. -/
def colMean (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : Eu (n + 1) :=
  (colMass c p k)⁻¹ • colMom c x p k

/-- The centered conditional means `bₖ - (1/(d+1)) ∑ⱼ bⱼ`. -/
def colCen (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (k : Fin (n + 2)) : Eu (n + 1) :=
  colMean c x p k - (1 / ((n : ℝ) + 2)) • ∑ j, colMean c x p j

/-- The recovered regular simplex: the polar factor applied to a fixed regular simplex. -/
def recVec (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) :
    Fin (n + 2) → Eu (n + 1) :=
  frameRegU (colCen c x p)

theorem sum_colCen (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) :
    ∑ k, colCen c x p k = 0 := by
  simp only [colCen, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have : (((n + 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 2))) = 1 := by push_cast; field_simp
  rw [this, one_smul]

/-- Changing the coloring on the support by a permutation of the colors permutes the masses. -/
theorem colMass_perm {c c' : Fin N → Fin (n + 2)} {p : Fin N → ℝ}
    (σ : Equiv.Perm (Fin (n + 2))) (h : ∀ i, p i ≠ 0 → c' i = σ (c i)) (k : Fin (n + 2)) :
    colMass c' p k = colMass c p (σ.symm k) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p i = 0
  · simp [hp]
  · rw [h i hp]
    by_cases hk : c i = σ.symm k
    · simp [hk]
    · have : σ (c i) ≠ k := fun e => hk (by rw [← e, Equiv.symm_apply_apply])
      simp [hk, this]

theorem colMom_perm {c c' : Fin N → Fin (n + 2)} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (σ : Equiv.Perm (Fin (n + 2))) (h : ∀ i, p i ≠ 0 → c' i = σ (c i)) (k : Fin (n + 2)) :
    colMom c' x p k = colMom c x p (σ.symm k) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p i = 0
  · simp [hp]
  · rw [h i hp]
    by_cases hk : c i = σ.symm k
    · simp [hk]
    · have : σ (c i) ≠ k := fun e => hk (by rw [← e, Equiv.symm_apply_apply])
      simp [hk, this]

theorem colCen_perm {c c' : Fin N → Fin (n + 2)} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (σ : Equiv.Perm (Fin (n + 2))) (h : ∀ i, p i ≠ 0 → c' i = σ (c i)) :
    colCen c' x p = colCen c x p ∘ σ.symm := by
  have hm : ∀ k, colMean c' x p k = colMean c x p (σ.symm k) := fun k => by
    rw [colMean, colMean, colMass_perm σ h, colMom_perm σ h]
  funext k
  simp only [colCen, Function.comp_apply, hm]
  congr 2
  exact Equiv.sum_comp σ.symm (colMean c x p)

/-- **The recovered simplex does not depend on the coloring**, up to relabeling its vertices. -/
theorem recVec_perm {c c' : Fin N → Fin (n + 2)} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (σ : Equiv.Perm (Fin (n + 2))) (h : ∀ i, p i ≠ 0 → c' i = σ (c i)) :
    recVec c' x p = recVec c x p ∘ σ.symm := by
  rw [recVec, colCen_perm σ h, recVec]
  exact frameRegU_comp_equiv (colCen c x p) σ.symm

/-! ### Continuity -/

theorem continuous_colMass (c : Fin N → Fin (n + 2)) (k : Fin (n + 2)) :
    Continuous fun p : Fin N → ℝ => colMass c p k :=
  continuous_finsetSum _ fun i _ => by
    by_cases h : c i = k
    · simp only [h, ite_true]; exact continuous_apply i
    · simp only [h]; exact continuous_const

theorem continuous_colMom (c : Fin N → Fin (n + 2)) (k : Fin (n + 2)) :
    Continuous fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) => colMom c z.1 z.2 k :=
  continuous_finsetSum _ fun i _ => by
    by_cases h : c i = k
    · simp only [h, ite_true]
      exact ((continuous_apply i).comp continuous_snd).smul
        ((continuous_apply i).comp continuous_fst)
    · simp only [h]; exact continuous_const

theorem continuousAt_colMean (c : Fin N → Fin (n + 2)) {z₀ : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    (k : Fin (n + 2)) (hm : colMass c z₀.2 k ≠ 0) :
    ContinuousAt (fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) => colMean c z.1 z.2 k) z₀ :=
  (((continuous_colMass c k).comp continuous_snd).continuousAt.inv₀ hm).smul
    (continuous_colMom c k).continuousAt

theorem continuousAt_recVec (c : Fin N → Fin (n + 2)) {z₀ : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    (hm : ∀ k, colMass c z₀.2 k ≠ 0) (hs : Spans (colCen c z₀.1 z₀.2)) :
    ContinuousAt (fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) => recVec c z.1 z.2) z₀ := by
  have hsum : ContinuousAt (fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) =>
      ∑ j, colMean c z.1 z.2 j) z₀ :=
    tendsto_finsetSum (f := fun j (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) => colMean c z.1 z.2 j)
      (x := 𝓝 z₀) (a := fun j => colMean c z₀.1 z₀.2 j) univ
      fun j _ => continuousAt_colMean c j (hm j)
  have hcen : ContinuousAt (fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) => colCen c z.1 z.2) z₀ :=
    continuousAt_pi.mpr fun k => (continuousAt_colMean c k (hm k)).sub
      (hsum.const_smul (1 / ((n : ℝ) + 2)))
  show ContinuousAt (fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) => frameRegU (colCen c z.1 z.2)) z₀
  exact ContinuousAt.comp (g := frameRegU) (f := fun z : (Fin N → Eu (n + 1)) × (Fin N → ℝ) =>
    colCen c z.1 z.2) (continuousAt_frameRegU hs) hcen

end Data

/-! ## Valid colorings -/

section Valid

variable {n N : ℕ} {x : Fin N → Eu (n + 1)} {p : Fin N → ℝ} {c : Fin N → Fin (n + 2)}

/-- `c` is a coloring of the support `spt p` in the sense of Lemma `lem:colors`. -/
def SptCol (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ) (c : Fin N → Fin (n + 2)) : Prop :=
  IsColoring x (spt univ p) c

theorem isBal_spt (hp : IsBal x univ p) : IsBal x (spt univ p) p :=
  isBal_restrict hp (subset_univ _) fun i hi hiS => by
    by_contra h; exact hiS (mem_spt.mpr ⟨hi, h⟩)

/-- Each color class has positive mass. -/
theorem colMass_pos (hp : IsBal x univ p) (hc : SptCol x p c) (k : Fin (n + 2)) :
    0 < colMass c p k := by
  obtain ⟨i, hi, hik⟩ := hc.2 k
  have hpi : 0 < p i := hp.pos_of_mem hi
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => if c j = k then p j else 0)
    (fun j _ => by split_ifs <;> simp [hp.1 j]) (mem_univ i))
  simp [hik, hpi]

/-- Some group lies in the open positive side of every nonzero functional. -/
theorem exists_col_pos (hc : SptCol x p c)
    {u : Eu (n + 1)} (hu : u ≠ 0) :
    ∃ k, ∀ i ∈ spt univ p, c i = k → 0 < ⟪x i, u⟫ := by
  by_contra hne
  push Not at hne
  choose r hrS hrc hru using hne
  have hinj : Function.Injective r := fun k k' h => by rw [← hrc k, ← hrc k', h]
  set T := univ.image r with hT
  have hTS : T ⊆ spt univ p := fun i hi => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hi; exact hrS k
  have htr : IsTrans c T := by
    refine ⟨by rw [hT, card_image_of_injective _ hinj, card_univ, Fintype.card_fin], ?_⟩
    intro i hi j hj hij
    obtain ⟨k, -, rfl⟩ := mem_image.mp (mem_coe.mp hi)
    obtain ⟨k', -, rfl⟩ := mem_image.mp (mem_coe.mp hj)
    rw [hrc, hrc] at hij; rw [hij]
  have hB : IsPosBasis x T := (hc.1 T hTS).mpr htr
  obtain ⟨q, hq, hqpos⟩ := hB.2.2
  have hsum : ∑ i ∈ T, q i * ⟪x i, u⟫ = 0 := by
    have := congrArg (fun v => ⟪v, u⟫) hq.2.2.2
    simpa [sum_inner, real_inner_smul_left] using this
  have hle : ∀ i ∈ T, q i * ⟪x i, u⟫ ≤ 0 := fun i hi => by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hi
    exact mul_nonpos_of_nonneg_of_nonpos (hqpos _ hi).le (hru k)
  have h0 := (sum_eq_zero_iff_of_nonpos hle).mp hsum
  refine hu (hB.eq_zero_of_inner fun i hi => ?_)
  have := h0 i hi
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hqpos i hi).ne'
  · exact h

theorem inner_colMean_pos (hp : IsBal x univ p) (hc : SptCol x p c)
    {u : Eu (n + 1)} {k : Fin (n + 2)} (hk : ∀ i ∈ spt univ p, c i = k → 0 < ⟪x i, u⟫) :
    0 < ⟪colMean c x p k, u⟫ := by
  rw [colMean, real_inner_smul_left]
  refine mul_pos (inv_pos.mpr (colMass_pos hp hc k)) ?_
  rw [colMom, sum_inner]
  have hterm : ∀ i, 0 ≤ ⟪if c i = k then p i • x i else 0, u⟫ := fun i => by
    split_ifs with h
    · rw [real_inner_smul_left]
      by_cases hpi : p i = 0
      · simp [hpi]
      · exact mul_nonneg (hp.1 i) (hk i (mem_spt.mpr ⟨mem_univ i, hpi⟩) h).le
    · simp
  obtain ⟨i, hi, hik⟩ := hc.2 k
  refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => hterm j) (mem_univ i))
  simp only [hik, ite_true, real_inner_smul_left]
  exact mul_pos (hp.pos_of_mem hi) (hk i hi hik)

/-- **The centered conditional means span** (manuscript: the conditional means positively
span `ℝ^d`). -/
theorem spans_colCen (hp : IsBal x univ p) (hc : SptCol x p c) :
    Spans (colCen c x p) := by
  intro u hu
  by_contra hne
  have heq : ∀ k, ⟪colMean c x p k, u⟫ =
      ⟪(1 / ((n : ℝ) + 2)) • ∑ j, colMean c x p j, u⟫ := fun k => by
    have := hu k; rw [colCen, inner_sub_left, sub_eq_zero] at this; exact this
  obtain ⟨k₁, hk₁⟩ := exists_col_pos hc hne
  obtain ⟨k₂, hk₂⟩ := exists_col_pos hc (neg_ne_zero.mpr hne)
  have h1 := inner_colMean_pos hp hc hk₁
  have h2 := inner_colMean_pos hp hc hk₂
  rw [inner_neg_right, heq] at h2
  rw [heq] at h1
  linarith

/-- The recovered simplex is an inscribed regular simplex. -/
def IsRegU (a : Fin (n + 2) → Eu (n + 1)) : Prop :=
  ∀ k l, ⟪a k, a l⟫ = if k = l then 1 else -1 / ((n : ℝ) + 1)

theorem isRegU_recVec (hp : IsBal x univ p) (hc : SptCol x p c) :
    IsRegU (recVec c x p) := by
  intro k l
  have h := inner_frameRegU (m := n + 1) (by omega) (Fintype.card_fin _) (sum_colCen c x p)
    (spans_colCen hp hc) k l
  rw [recVec, h]; push_cast; rfl

end Valid

/-! ## Labelled simplices -/

section Lab

variable {n : ℕ}

theorem norm_of_isRegU {a : Fin (n + 2) → Eu (n + 1)} (h : IsRegU a) (k : Fin (n + 2)) :
    ‖a k‖ = 1 := by
  have h1 := h k k
  simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (a k)
  nlinarith

/-- The labelled regular simplex with vertices `a`. -/
def mkLab (a : Fin (n + 2) → Eu (n + 1)) (h : IsRegU a) : LabelledSimplex n (Fin (n + 2)) :=
  ⟨fun k => toSph (a k) (norm_of_isRegU h k), fun i j hij => by
    simp only [coe_toSph]; rw [h i j]; simp [hij]⟩

@[simp] theorem mkLab_vertex (a : Fin (n + 2) → Eu (n + 1)) (h : IsRegU a) (k : Fin (n + 2)) :
    ((mkLab a h).vertex k : Eu (n + 1)) = a k := rfl

theorem mkLab_congr {a b : Fin (n + 2) → Eu (n + 1)} (ha : IsRegU a) (hb : IsRegU b)
    (hab : a = b) : mkLab a ha = mkLab b hb := by
  subst hab; rfl

/-- Relabeling the vertices does not change the simplex. -/
theorem law_mkLab_perm {a b : Fin (n + 2) → Eu (n + 1)} (ha : IsRegU a) (hb : IsRegU b)
    (σ : Equiv.Perm (Fin (n + 2))) (hab : a = b ∘ σ.symm) :
    LabelledSimplex.law (card_fin_vert n) (mkLab a ha) =
      LabelledSimplex.law (card_fin_vert n) (mkLab b hb) := by
  have : mkLab a ha = ((σ, 1) : Equiv.Perm (Fin (n + 2)) × ℤˣ) • mkLab b hb := by
    refine LabelledSimplex.ext fun k => AngSphere.ext ?_
    rw [LabelledSimplex.vertex_smul, one_smul, mkLab_vertex, mkLab_vertex, hab]
    rfl
  rw [this, LabelledSimplex.law_smul, one_smul]

end Lab

/-! ## The point-level coloring of the support -/

section PtCol

variable {n N : ℕ}

/-- The set of support points of a weighted tuple. -/
def suppPts (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) : Finset (Eu (n + 1)) :=
  (spt univ z.2).image z.1

theorem mem_suppPts {z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)} {v : Eu (n + 1)} :
    v ∈ suppPts z ↔ ∃ a ∈ lawKey z, a.1 = v := by
  simp only [suppPts, mem_image, mem_spt, mem_univ, true_and, mem_lawKey]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, rfl, hi⟩, rfl⟩
  · rintro ⟨a, ⟨i, rfl, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩

/-- The support points only depend on the key. -/
theorem suppPts_eq_of_lawKey_eq {N' : ℕ} {z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    {z' : (Fin N' → Eu (n + 1)) × (Fin N' → ℝ)} (h : lawKey z = lawKey z') :
    suppPts z = suppPts z' := by
  ext v; rw [mem_suppPts, mem_suppPts, h]

/-- A coloring of a set of points as in Lemma `lem:colors` (chosen; junk if none exists). -/
def ptCol (P : Finset (Eu (n + 1))) : Eu (n + 1) → Fin (n + 2) := by
  classical
  exact if h : ∃ γ, IsColoring (id : Eu (n + 1) → Eu (n + 1)) P γ then Classical.choose h
    else fun _ => 0

theorem ptCol_spec {P : Finset (Eu (n + 1))}
    (h : ∃ γ, IsColoring (id : Eu (n + 1) → Eu (n + 1)) P γ) :
    IsColoring (id : Eu (n + 1) → Eu (n + 1)) P (ptCol P) := by
  classical
  simp only [ptCol, h, dite_true]; exact Classical.choose_spec h

/-- The coloring of the labels used by `R⁰`: the coloring of the support points. -/
def recCol (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) : Fin N → Fin (n + 2) :=
  ptCol (suppPts z) ∘ z.1

variable {α : ℝ}

theorem noSmall_suppPts (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    NoSmall (id : Eu (n + 1) → Eu (n + 1)) (suppPts z.1) :=
  noSmall_mono (noSmall_image_of_mem_bandTup hα z.2.1)
    (image_subset_image (subset_univ _))

/-- The recovery coloring colors the support. -/
theorem sptCol_recCol (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    SptCol z.1.1 z.1.2 (recCol z.1) := by
  have hN := hα.noSmall z.2.1 (spt univ z.1.2)
  have hNP := noSmall_suppPts hα z
  have hpf : PentFreePts (suppPts z.1) := z.2.2.1.mono (image_subset_image (subset_univ _))
  have hex : ∃ γ, IsColoring (id : Eu (n + 1) → Eu (n + 1)) (suppPts z.1) γ :=
    exists_isColoring hNP ((pentFreePts_iff_fewVerts _).mp hpf)
      (exists_isBal_image ⟨_, isBal_spt z.2.2.2⟩)
  exact (ptCol_spec hex).comp hN hNP

end PtCol

/-! ## The recovery on weighted tuples -/

section Rec

variable {n N : ℕ} {α : ℝ}

theorem isRegU_recCol (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    IsRegU (recVec (recCol z.1) z.1.1 z.1.2) :=
  isRegU_recVec z.2.2.2 (sptCol_recCol hα z)

/-- The labelled simplex recovered from a pentagon-free weighted tuple. -/
def recLab (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    LabelledSimplex n (Fin (n + 2)) :=
  mkLab _ (isRegU_recCol hα z)

/-- `R⁰` on weighted tuples. -/
def recF (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) : SimplexSpace n :=
  LabelledSimplex.law (card_fin_vert n) (recLab hα z)

/-- **`R⁰` may be computed with any coloring of the support.** -/
theorem recF_eq (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts)
    {c : Fin N → Fin (n + 2)} (hc : SptCol z.1.1 z.1.2 c) :
    recF hα z = LabelledSimplex.law (card_fin_vert n)
      (mkLab _ (isRegU_recVec z.2.2.2 hc)) := by
  obtain ⟨σ, hσ⟩ := hc.exists_perm (sptCol_recCol hα z)
  refine law_mkLab_perm _ _ σ (recVec_perm σ fun i hi => hσ i ?_)
  exact mem_spt.mpr ⟨mem_univ i, hi⟩

/-- The masses and moments of the recovery only see the key. -/
theorem recVec_recCol_eq {N' : ℕ} {z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    {z' : (Fin N' → Eu (n + 1)) × (Fin N' → ℝ)} (h : lawKey z = lawKey z') :
    recVec (recCol z) z.1 z.2 = recVec (recCol z') z'.1 z'.2 := by
  have hP := suppPts_eq_of_lawKey_eq h
  set γ := ptCol (suppPts z) with hγ
  have hmass : ∀ k, colMass (recCol z) z.2 k = colMass (recCol z') z'.2 k := fun k => by
    simp only [colMass, recCol, Function.comp_apply, ← hP, ← hγ]
    rw [sum_eq_lawKey_map z (fun a => if γ a.1 = k then a.2 else 0) (fun v => by simp),
      sum_eq_lawKey_map z' (fun a => if γ a.1 = k then a.2 else 0) (fun v => by simp), h]
  have hmom : ∀ k, colMom (recCol z) z.1 z.2 k = colMom (recCol z') z'.1 z'.2 k := fun k => by
    simp only [colMom, recCol, Function.comp_apply, ← hP, ← hγ]
    rw [sum_eq_lawKey_map z (fun a => if γ a.1 = k then a.2 • a.1 else 0) (fun v => by simp),
      sum_eq_lawKey_map z' (fun a => if γ a.1 = k then a.2 • a.1 else 0) (fun v => by simp), h]
  have hmean : ∀ k, colMean (recCol z) z.1 z.2 k = colMean (recCol z') z'.1 z'.2 k := by
    intro k; rw [colMean, colMean, hmass, hmom]
  have hcen : colCen (recCol z) z.1 z.2 = colCen (recCol z') z'.1 z'.2 := by
    funext k; simp only [colCen, hmean]
  rw [recVec, recVec, hcen]

/-- **`R⁰` is well defined on laws**: it only depends on the key. -/
theorem recF_eq_of_lawKey_eq (hα : BandParam (n + 1) α) {z z' : BalLab (n + 1) N α PentFreePts}
    (h : lawKey z.1 = lawKey z'.1) : recF hα z = recF hα z' := by
  simp only [recF, recLab]
  rw [mkLab_congr _ _ (recVec_recCol_eq h)]

/-- **Continuity of `R⁰`.** -/
theorem continuous_recF (hα : BandParam (n + 1) α) :
    Continuous (recF (N := N) hα) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z₀
  have hN₀ := hα.noSmall z₀.2.1 univ
  obtain ⟨c₀, hc₀⟩ := exists_isColoring hN₀
    ((pentFree_iff_fewVerts_of_mem hα z₀.2.1).mp z₀.2.2.1) ⟨_, z₀.2.2.2⟩
  set V : Set (BalLab (n + 1) N α PentFreePts) :=
    {z | posBasesOf z.1.1 = posBasesOf z₀.1.1} with hV
  have hVn : V ∈ 𝓝 z₀ :=
    ((continuous_fst.comp continuous_subtype_val).continuousAt (x := z₀)).eventually
      (eventually_posBases_eq hN₀)
  have hcol : ∀ z ∈ V, SptCol z.1.1 z.1.2 c₀ := fun z hz => by
    have hc : IsColoring z.1.1 univ c₀ := hc₀.congr fun B _ => by
      rw [← mem_posBasesOf, ← mem_posBasesOf, ← hz.symm]
    exact hc.restrict (hα.noSmall z.2.1 univ) (subset_univ _) ⟨_, isBal_spt z.2.2.2⟩
  refine ContinuousOn.continuousAt ?_ hVn
  rw [continuousOn_iff_continuous_domRestrict]
  have hrec : Continuous fun w : V => recVec c₀ w.1.1.1 w.1.1.2 := by
    rw [continuous_iff_continuousAt]
    intro w
    have hw := hcol w.1 w.2
    have h1 := continuousAt_recVec c₀ (z₀ := w.1.1)
      (fun k => (colMass_pos w.1.2.2.2 hw k).ne')
      (spans_colCen w.1.2.2.2 hw)
    exact h1.comp (f := fun w : V => w.1.1)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hlab : Continuous fun w : V => mkLab (recVec c₀ w.1.1.1 w.1.1.2)
      (isRegU_recVec w.1.2.2.2 (hcol w.1 w.2)) := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact continuous_toSph ((continuous_apply k).comp hrec) fun w =>
      norm_of_isRegU (isRegU_recVec w.1.2.2.2 (hcol w.1 w.2)) k
  have heq : V.domRestrict (recF hα) = fun w : V => LabelledSimplex.law (card_fin_vert n)
      (mkLab (recVec c₀ w.1.1.1 w.1.1.2)
        (isRegU_recVec w.1.2.2.2 (hcol w.1 w.2))) := by
    funext w; exact recF_eq hα w.1 (hcol w.1 w.2)
  rw [heq]
  exact (LabelledSimplex.continuous_law (card_fin_vert n)).comp hlab

end Rec

/-! ## `R⁰` on the law space -/

section Zero

variable {n N : ℕ} {α : ℝ}

/-- **The recovery `R⁰ : B⁰_N(t) → Q_d`** on the pentagon-free non-merging law space at the
closed bound `-α` of the band. -/
def recZero (hα : BandParam (n + 1) α) : C(BLaw (n + 1) N α PentFreePts, SimplexSpace n) :=
  BLaw.lift ⟨recF hα, continuous_recF hα⟩ fun _ _ h => recF_eq_of_lawKey_eq hα h

@[simp] theorem recZero_mk (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts) :
    recZero hα (BLaw.mk z) = recF hα z := rfl

/-- `R⁰` commutes with the level inclusions. -/
theorem recZero_mono (hα : BandParam (n + 1) α) {α' : ℝ} (hα' : BandParam (n + 1) α')
    (h : α ≤ α') : (recZero (N := N) hα').comp (BLaw.mono h) = recZero hα := by
  refine ContinuousMap.ext fun q => ?_
  induction q using BLaw.ind with
  | h z => rfl

/-- `R⁰` commutes with the padding maps `B⁰_N ↪ B⁰_{N+1}`. -/
theorem recZero_pad (hα : BandParam (n + 1) α) :
    (recZero (N := N + 1) hα).comp (BLaw.pad hα) = recZero (N := N) hα := by
  refine ContinuousMap.ext fun q => ?_
  induction q using BLaw.ind with
  | h z =>
  change recF hα (balLabPad hα z) = recF hα z
  simp only [recF, recLab]
  exact congrArg _ (mkLab_congr _ _ (recVec_recCol_eq (lawKey_padTup z.1)))

end Zero

end SphericalRips.Law
