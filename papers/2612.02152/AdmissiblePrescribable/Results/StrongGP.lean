module

public import AdmissiblePrescribable.Prescribable.Inputs
public import AdmissiblePrescribable.Results.LowerBound
public import Mathlib.GroupTheory.CosetCover

@[expose] public section

/-!
# Strong general position exists (Perles–Sigron)

We prove `PerlesSigronInput n` for every `n`: for every `m` there are `m` points
`p : Fin m → ℝ^n` in strong general position (`StrongGenPos`), i.e. for pairwise disjoint index
sets `S₁, …, S_k` the affine hulls `aff p(Sᵢ)` meet in codimension
`min (∑ᵢ codim aff p(Sᵢ)) (n + 1)` (the empty set having codimension `n + 1`). As a consequence,
Theorem 4.1 holds unconditionally (`theorem_4_1'`).

## Proof outline

We linearize: put `N = n + 1`, `W = ℝ^N`, `codim Z = N - dim Z` for linear subspaces `Z ≤ W`,
`H0 = {x₀ = 0}` and `ιA a = (1, a)`. A family `P : Fin m → W` is in *linear strong general
position* (`LinSGP`) if for every finite pairwise disjoint family `Sᵢ` and `b : Bool`,
`codim ((⨅ᵢ span P(Sᵢ)) ⊓ Hb b) = min (∑ᵢ codim span P(Sᵢ) + [b]) N`, where `Hb true = H0` and
`Hb false = ⊤`.

* `codim_step`: a pure dimension count. If `codim U = min σ N`,
  `codim (V' ⊓ U) = min (codim V' + σ) N` and `x` avoids `V'` and `V' ⊔ U` (when proper),
  then `V₁ = V' ⊔ ℝx` satisfies `codim V₁ = codim V' - 1` and
  `codim (V₁ ⊓ U) = min (codim V₁ + σ) N`.
* Induction on `m` (`exists_linSGP`): the empty family is trivially in linear strong general
  position (`linSGP_zero`). Given `P`, choose `x` outside the finitely many proper subspaces
  `span P(S') ⊔ ((⨅_{T ∈ F} span P(T)) ⊓ Hb b)` and outside `H0` (a real vector space is not a
  finite union of proper subspaces), normalized to `x₀ = 1`; then `Fin.snoc P x` is again in
  linear strong general position (`linSGP_snoc`): if the new index lies in `S_{i₀}`, apply
  `codim_step` with `V' = span P(S_{i₀} \ {m})`, `U = (⨅_{i ≠ i₀} span P(Sᵢ)) ⊓ Hb b`.
* Back to affine geometry (`strongGenPos_of_linSGP`): with `p j = tail (P j)`, the affine trace
  `affA Z = {a | (1, a) ∈ Z}` satisfies `affA (span P(S)) = aff p(S)` (`affA_span`), commutes
  with infima (`affA_iInf`), and `acodim (affA Z) = N` if `Z ≤ H0` and `codim Z` otherwise
  (`acodim_affA`). The cases `b = false, true` of `LinSGP` then give `StrongGenPos p`.
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable

namespace StrongGP

/-- The ambient space `ℝ^{n+1}` of the linearized problem. -/
abbrev W (n : ℕ) := Fin (n + 1) → ℝ

variable {n m : ℕ}

/-- Codimension of a linear subspace of `ℝ^{n+1}`. -/
def codim (n : ℕ) (Z : Submodule ℝ (W n)) : ℕ := n + 1 - finrank ℝ Z

lemma finrank_W : finrank ℝ (W n) = n + 1 := Module.finrank_fin_fun ℝ

lemma finrank_le_W (Z : Submodule ℝ (W n)) : finrank ℝ Z ≤ n + 1 :=
  (Submodule.finrank_le Z).trans_eq finrank_W

lemma finrank_sup_span_singleton {Z : Submodule ℝ (W n)} {x : W n} (hx : x ∉ Z) :
    finrank ℝ ↥(Z ⊔ ℝ ∙ x) = finrank ℝ Z + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ Z.zero_mem)
  have hd : Disjoint Z (ℝ ∙ x) := (Submodule.disjoint_span_singleton' hx0).2 hx
  have := Submodule.finrank_sup_add_finrank_inf_eq Z (ℝ ∙ x)
  rw [hd.eq_bot, finrank_bot, finrank_span_singleton hx0] at this
  omega

/-- **Step lemma**: adding a generic vector to `V'` keeps the codimension formula. -/
lemma codim_step {V' U : Submodule ℝ (W n)} {x : W n} {σ : ℕ}
    (hU : codim n U = min σ (n + 1))
    (hVU : codim n (V' ⊓ U) = min (codim n V' + σ) (n + 1))
    (hx1 : V' ≠ ⊤ → x ∉ V') (hx2 : V' ⊔ U ≠ ⊤ → x ∉ V' ⊔ U) :
    codim n (V' ⊔ ℝ ∙ x) = codim n V' - 1 ∧
      codim n ((V' ⊔ ℝ ∙ x) ⊓ U) = min (codim n (V' ⊔ ℝ ∙ x) + σ) (n + 1) := by
  by_cases hV : V' = ⊤
  · subst hV
    have : codim n ⊤ = 0 := by simp [codim]
    simp only [top_sup_eq]
    exact ⟨by omega, hVU⟩
  have h1 := finrank_sup_span_singleton (hx1 hV)
  have hle : V' ≤ V' ⊔ ℝ ∙ x := le_sup_left
  set V₁ := V' ⊔ ℝ ∙ x with hV₁
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V' U
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq V₁ U
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊓ U) V'
  have e4 : V₁ ⊓ U ⊓ V' = V' ⊓ U := by
    rw [inf_comm, ← inf_assoc, inf_eq_left.2 hle]
  rw [e4] at h4
  have b4 := Submodule.finrank_mono (sup_le inf_le_left hle : V₁ ⊓ U ⊔ V' ≤ V₁)
  have bU := Submodule.finrank_mono (inf_le_right : V₁ ⊓ U ≤ U)
  have := finrank_le_W V₁
  have := finrank_le_W (V' ⊔ U)
  have := finrank_le_W (V₁ ⊔ U)
  have := finrank_le_W V'
  have := finrank_le_W U
  have h5 : finrank ℝ ↥(V' ⊔ U) < n + 1 →
      finrank ℝ ↥(V₁ ⊔ U) = finrank ℝ ↥(V' ⊔ U) + 1 := by
    intro hlt
    have hne : V' ⊔ U ≠ ⊤ := by
      intro h
      rw [h, finrank_top, finrank_W] at hlt
      omega
    have e : V₁ ⊔ U = V' ⊔ U ⊔ ℝ ∙ x := sup_right_comm _ _ _
    rw [e]
    exact finrank_sup_span_singleton (hx2 hne)
  unfold codim at *
  constructor <;> omega

/-- Avoidance: a real vector space is not a finite union of proper subspaces. -/
lemma exists_forall_notMem {ι : Type*} [Finite ι] (Z : ι → Submodule ℝ (W n))
    (hZ : ∀ i, Z i ≠ ⊤) : ∃ x, ∀ i, x ∉ Z i := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := Z)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (h x))
  exact hZ i hi

/-- The hyperplane `x₀ = 0`. -/
def H0 (n : ℕ) : Submodule ℝ (W n) := LinearMap.ker (LinearMap.proj 0)

lemma mem_H0 {x : W n} : x ∈ H0 n ↔ x 0 = 0 := by simp [H0]

/-- `Hb true = H0`, `Hb false = ⊤`. -/
def Hb (n : ℕ) (b : Bool) : Submodule ℝ (W n) := if b then H0 n else ⊤

@[simp] lemma Hb_true : Hb n true = H0 n := rfl

@[simp] lemma Hb_false : Hb n false = ⊤ := rfl

/-- The linear embedding `a ↦ (0, a)` of `ℝ^n` into `ℝ^{n+1}`. -/
def ι₀ (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] W n where
  toFun a := Fin.cons 0 a
  map_add' a b := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c a := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] lemma ι₀_apply (a : Fin n → ℝ) : ι₀ n a = Fin.cons 0 a := rfl

lemma ι₀_injective : Function.Injective (ι₀ n) := fun a b h => by
  simpa using congrArg Fin.tail h

lemma range_ι₀ : LinearMap.range (ι₀ n) = H0 n := by
  ext x
  rw [LinearMap.mem_range, mem_H0]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨Fin.tail x, ?_⟩
    rw [ι₀_apply, ← h, Fin.cons_self_tail]

lemma finrank_H0 : finrank ℝ (H0 n) = n := by
  rw [← range_ι₀, LinearMap.finrank_range_of_inj ι₀_injective, Module.finrank_fin_fun]

lemma codim_top : codim n ⊤ = 0 := by
  rw [codim, finrank_top, finrank_W, Nat.sub_self]

lemma codim_H0 : codim n (H0 n) = 1 := by
  rw [codim, finrank_H0]
  omega

lemma H0_ne_top : H0 n ≠ ⊤ := fun h => by
  have := finrank_H0 (n := n)
  rw [h, finrank_top, finrank_W] at this
  omega

/-- The affine embedding `a ↦ (1, a)` of `ℝ^n` into `ℝ^{n+1}`. -/
def ιA (n : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] W n where
  toFun a := Fin.cons 1 a
  linear := ι₀ n
  map_vadd' a v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] lemma ιA_apply (a : Fin n → ℝ) : ιA n a = Fin.cons 1 a := rfl

lemma ιA_sub (a b : Fin n → ℝ) : ιA n a - ιA n b = ι₀ n (a - b) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The affine trace `{a | (1, a) ∈ Z}` of a linear subspace `Z` of `ℝ^{n+1}`. -/
def affA (Z : Submodule ℝ (W n)) : AffineSubspace ℝ (Fin n → ℝ) :=
  Z.toAffineSubspace.comap (ιA n)

lemma mem_affA {Z : Submodule ℝ (W n)} {a : Fin n → ℝ} : a ∈ affA Z ↔ ιA n a ∈ Z := by
  simp [affA]

lemma affA_iInf {κ : Sort*} (Z : κ → Submodule ℝ (W n)) :
    affA (⨅ i, Z i) = ⨅ i, affA (Z i) := by
  ext a
  simp [mem_affA, AffineSubspace.mem_iInf_iff, Submodule.mem_iInf]

lemma affA_span (q : Fin m → Fin n → ℝ) (S : Set (Fin m)) :
    affA (span ℝ ((ιA n ∘ q) '' S)) = affineSpan ℝ (q '' S) := by
  apply le_antisymm
  · intro a ha
    rw [mem_affA, Submodule.mem_span_image_iff_exists_fun] at ha
    obtain ⟨t, hts, c, hc⟩ := ha
    have h0 := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, ιA_apply, Fin.cons_zero,
      smul_eq_mul, mul_one] at h0
    have hsucc : a = ∑ i, c i • q i := by
      ext j
      have := congrFun hc j.succ
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, ιA_apply, Fin.cons_succ,
        smul_eq_mul] at this
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply, smul_eq_mul] using this.symm
    have hmem := affineCombination_mem_affineSpan h0 (fun i : t => q i)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h0, ← hsucc] at hmem
    refine affineSpan_mono ℝ ?_ hmem
    rintro _ ⟨i, rfl⟩
    exact ⟨i, hts i.2, rfl⟩
  · rw [affineSpan_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_affA]
    exact subset_span ⟨j, hj, rfl⟩

open scoped Classical in
lemma acodim_affA (Z : Submodule ℝ (W n)) :
    acodim n (affA Z) = if Z ≤ H0 n then n + 1 else codim n Z := by
  split_ifs with hZ
  · have : affA Z = ⊥ := by
      by_contra h
      obtain ⟨a, ha⟩ := (AffineSubspace.nonempty_iff_ne_bot _).2 h
      have := mem_H0.1 (hZ (mem_affA.1 ha))
      simp at this
    simp [acodim, this]
  · obtain ⟨z, hzZ, hzH⟩ := IsConcreteLE.not_le_iff_exists.1 hZ
    rw [mem_H0] at hzH
    set a₀ : Fin n → ℝ := Fin.tail ((z 0)⁻¹ • z)
    have hι : ιA n a₀ = (z 0)⁻¹ • z := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [a₀, hzH, Fin.tail]
    have hmem : ιA n a₀ ∈ Z := hι ▸ Z.smul_mem _ hzZ
    have heq : affA Z = AffineSubspace.mk' a₀ (Z.comap (ι₀ n)) := by
      ext a
      rw [mem_affA, AffineSubspace.mem_mk', Submodule.mem_comap, vsub_eq_sub, ← ιA_sub,
        Submodule.sub_mem_iff_left _ hmem]
    have hne : affA Z ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot _).1 ⟨a₀, mem_affA.2 hmem⟩
    simp only [acodim, hne, ↓reduceIte]
    rw [heq, AffineSubspace.direction_mk',
      (Submodule.equivMapOfInjective _ ι₀_injective _).finrank_eq, Submodule.map_comap_eq,
      range_ι₀]
    have hlt : H0 n < Z ⊔ H0 n :=
      lt_of_le_of_ne le_sup_right fun h => hZ (le_sup_left.trans h.symm.le)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_sup_add_finrank_inf_eq Z (H0 n)
    have := finrank_le_W (Z ⊔ H0 n)
    rw [finrank_H0] at *
    rw [inf_comm]
    unfold codim
    omega

lemma acodim_affA_span {P : Fin m → W n} (hP : ∀ j, P j 0 = 1) (S : Finset (Fin m)) :
    acodim n (affA (span ℝ (P '' S))) = codim n (span ℝ (P '' S)) := by
  rw [acodim_affA]
  split_ifs with h
  · obtain rfl : S = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have := mem_H0.1 (h (subset_span ⟨j, hj, rfl⟩))
      rw [hP] at this
      exact one_ne_zero this
    rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty, codim, finrank_bot,
      Nat.sub_zero]
  · rfl

/-- **Linear strong general position** of vectors `P j ∈ ℝ^{n+1}`, also relative to `H0`. -/
def LinSGP (P : Fin m → W n) : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : κ → Finset (Fin m)), (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    ∀ b : Bool, codim n ((⨅ i, span ℝ (P '' ↑(S i))) ⊓ Hb n b) =
      min (∑ i, codim n (span ℝ (P '' ↑(S i))) + if b then 1 else 0) (n + 1)

lemma strongGenPos_of_linSGP {P : Fin m → W n} (hP : ∀ j, P j 0 = 1) (hL : LinSGP P) :
    StrongGenPos (fun j => Fin.tail (P j)) := by
  intro k S hS
  have hPι : ιA n ∘ (fun j => Fin.tail (P j)) = P := by
    funext j
    simp only [Function.comp_apply, ιA_apply]
    rw [← hP j, Fin.cons_self_tail]
  have hspan : ∀ T : Finset (Fin m), affineSpan ℝ ((fun j => Fin.tail (P j)) '' ↑T) =
      affA (span ℝ (P '' ↑T)) := fun T => by
    rw [← affA_span, hPι]
  simp only [hspan, ← affA_iInf, acodim_affA_span hP]
  have h0 := hL (Fin k) S hS false
  have h1 := hL (Fin k) S hS true
  simp only [Hb_true, Hb_false, Bool.false_eq_true, ↓reduceIte, inf_top_eq, add_zero] at h0 h1
  rw [acodim_affA]
  split_ifs with h
  · rw [inf_eq_left.2 h] at h1
    omega
  · exact h0

lemma codim_bot : codim n ⊥ = n + 1 := by simp [codim]

/-- Base case: the empty configuration is in linear strong general position. -/
lemma linSGP_zero (P : Fin 0 → W n) : LinSGP P := by
  intro κ _ S _ b
  have hS : ∀ i, S i = ∅ := fun i => Finset.eq_empty_of_isEmpty _
  simp only [hS, Finset.coe_empty, Set.image_empty, Submodule.span_empty, codim_bot]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp only [iInf_of_empty, top_inf_eq, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    cases b
    · rw [Hb_false, codim_top]
      rfl
    · rw [Hb_true, codim_H0]
      simp
  · simp only [iInf_const, bot_inf_eq, codim_bot, Finset.sum_const, smul_eq_mul,
      Finset.card_univ]
    have : n + 1 ≤ Fintype.card κ * (n + 1) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    split <;> omega

/-- The finitely many subspaces that the new vector has to avoid. -/
def Zfam (P : Fin m → W n) (t : Finset (Fin m) × Finset (Finset (Fin m)) × Bool) :
    Submodule ℝ (W n) :=
  span ℝ (P '' ↑t.1) ⊔ (t.2.1.inf (fun T => span ℝ (P '' ↑T)) ⊓ Hb n t.2.2)

lemma exists_avoid (P : Fin m → W n) :
    ∃ x : W n, x 0 = 1 ∧ ∀ t, Zfam P t ≠ ⊤ → x ∉ Zfam P t := by
  let Y : Option (Finset (Fin m) × Finset (Finset (Fin m)) × Bool) → Submodule ℝ (W n) :=
    fun o => o.elim (H0 n) (Zfam P)
  obtain ⟨x, hx⟩ := exists_forall_notMem (fun i : {o // Y o ≠ ⊤} => Y i.1) (fun i => i.2)
  have hx0 : x 0 ≠ 0 := fun h => hx ⟨none, H0_ne_top⟩ (mem_H0.2 h)
  refine ⟨(x 0)⁻¹ • x, by simp [hx0], fun t ht hmem => hx ⟨some t, ht⟩ ?_⟩
  have := (Zfam P t).smul_mem (x 0) hmem
  rwa [smul_smul, mul_inv_cancel₀ hx0, one_smul] at this

/-- The indices `j < m` with `j ∈ S`. -/
def restr (S : Finset (Fin (m + 1))) : Finset (Fin m) := {j | j.castSucc ∈ S}

lemma mem_restr {S : Finset (Fin (m + 1))} {j : Fin m} : j ∈ restr S ↔ j.castSucc ∈ S := by
  simp [restr]

lemma span_snoc_of_notMem (P : Fin m → W n) (x : W n) {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∉ S) :
    span ℝ ((Fin.snoc P x : Fin (m + 1) → W n) '' ↑S) = span ℝ (P '' ↑(restr S)) := by
  congr 1
  ext y
  simp only [Set.mem_image, Finset.mem_coe, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, mem_restr, hS, false_and, or_false]

lemma span_snoc_of_mem (P : Fin m → W n) (x : W n) {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∈ S) :
    span ℝ ((Fin.snoc P x : Fin (m + 1) → W n) '' ↑S) = span ℝ (P '' ↑(restr S)) ⊔ ℝ ∙ x := by
  have : (Fin.snoc P x : Fin (m + 1) → W n) '' ↑S = insert x (P '' ↑(restr S)) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Fin.exists_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last, mem_restr, hS, true_and, Set.mem_insert_iff]
    rw [or_comm, eq_comm]
  rw [this, Submodule.span_insert, sup_comm]

/-- Inductive step: appending a vector that avoids all the proper subspaces `Zfam P t`. -/
lemma linSGP_snoc {P : Fin m → W n} (hL : LinSGP P) {x : W n}
    (hx : ∀ t, Zfam P t ≠ ⊤ → x ∉ Zfam P t) :
    LinSGP (Fin.snoc P x : Fin (m + 1) → W n) := by
  classical
  intro κ _ S hS b
  set T : κ → Finset (Fin m) := fun i => restr (S i)
  have hTd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij => by
    simp only [T, Finset.disjoint_left, mem_restr]
    exact fun _ ha hb => Finset.disjoint_left.1 (hS i j hij) ha hb
  by_cases hlast : ∃ i₀, Fin.last m ∈ S i₀
  · obtain ⟨i₀, hi₀⟩ := hlast
    have hs : ∀ i : {i // i ≠ i₀}, span ℝ ((Fin.snoc P x : Fin (m + 1) → W n) '' ↑(S i)) =
        span ℝ (P '' ↑(T i)) := fun i =>
      span_snoc_of_notMem P x fun h => Finset.disjoint_left.1 (hS i i₀ i.2) h hi₀
    set V' := span ℝ (P '' ↑(T i₀))
    set U := (⨅ i : {i // i ≠ i₀}, span ℝ (P '' ↑(T i))) ⊓ Hb n b with hU
    set σ := ∑ i : {i // i ≠ i₀}, codim n (span ℝ (P '' ↑(T i))) + if b then 1 else 0
    have hUc : codim n U = min σ (n + 1) :=
      hL {i // i ≠ i₀} (fun i => T i) (fun i j hij => hTd i j fun h => hij (Subtype.ext h)) b
    have hVU : codim n (V' ⊓ U) = min (codim n V' + σ) (n + 1) := by
      have := hL κ T hTd b
      rw [iInf_split_single _ i₀, Fintype.sum_eq_add_sum_subtype_ne _ i₀, iInf_subtype'] at this
      rw [hU, ← inf_assoc, this, add_assoc]
    have hx1 : V' ≠ ⊤ → x ∉ V' := by
      have : V' = Zfam P (T i₀, {∅}, false) := by
        simp [Zfam, V']
      rw [this]
      exact hx _
    have hx2 : V' ⊔ U ≠ ⊤ → x ∉ V' ⊔ U := by
      have : V' ⊔ U = Zfam P (T i₀, Finset.univ.image (fun i : {i // i ≠ i₀} => T i), b) := by
        simp only [Zfam, Finset.inf_image, Finset.inf_univ_eq_iInf]
        rfl
      rw [this]
      exact hx _
    obtain ⟨-, h2⟩ := codim_step hUc hVU hx1 hx2
    rw [iInf_split_single _ i₀, Fintype.sum_eq_add_sum_subtype_ne _ i₀, iInf_subtype']
    simp only [hs, span_snoc_of_mem P x hi₀]
    rw [inf_assoc, add_assoc]
    exact h2
  · push Not at hlast
    have hs : ∀ i, span ℝ ((Fin.snoc P x : Fin (m + 1) → W n) '' ↑(S i)) =
        span ℝ (P '' ↑(T i)) := fun i => span_snoc_of_notMem P x (hlast i)
    simp only [hs]
    exact hL κ T hTd b

theorem exists_linSGP (n m : ℕ) : ∃ P : Fin m → W n, (∀ j, P j 0 = 1) ∧ LinSGP P := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, linSGP_zero _⟩
  | succ m ih =>
    obtain ⟨P, hP, hL⟩ := ih
    obtain ⟨x, hx0, hx⟩ := exists_avoid P
    refine ⟨Fin.snoc P x, fun j => ?_, linSGP_snoc hL hx⟩
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hP, hx0]

end StrongGP

open StrongGP

/-- **Perles–Sigron**: for every `m` there are `m` points in `ℝ^n` in strong general position. -/
theorem perlesSigronInput (n : ℕ) : PerlesSigronInput n := fun m => by
  obtain ⟨P, hP, hL⟩ := exists_linSGP n m
  exact ⟨_, strongGenPos_of_linSGP hP hL⟩

/-- **Theorem 4.1** (unconditional): if `dd` is topologically Tverberg prescribable for `r` and
`d`, then `r dᵢ ≥ (r-1)(d-1)` for all `i`.

Superseded by `Final.theorem_4_1` (`Results/Final.lean`), the final form. -/
theorem theorem_4_1' {r d : ℕ} {dd : Fin r → ℕ} (h : TopPrescribable r d dd) (i : Fin r) :
    (r - 1) * (d - 1) ≤ r * dd i :=
  theorem_4_1 (perlesSigronInput _) h i

end AdmissiblePrescribable
