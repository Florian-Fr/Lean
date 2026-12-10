module

public import AdmissiblePrescribable.RelCore.Dilworth
public import AdmissiblePrescribable.RelCore.Rado
public import AdmissiblePrescribable.RelCore.Generic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-!
# The witness for the relative bound (relative Core Lemma)

Setting. `E` is a finite-dimensional real inner product space, `κ` a finite set of carriers, `σ`
a finite set of free indices. Carrier `j` has a fixed subspace `V j` and a free tail `G j ⊆ σ`,
with `dim V j + #G j ≤ dim E`. For `I ⊆ κ`,
`c I = dim ⋂_{j ∈ I} V j + #⋂_{j ∈ I} G j` (`cfun`), which is supermodular on intersecting pairs
(`supermod_cfun`).

`exists_witness`: for a feasible `δ` (`∑_{I} δ + c I ≤ dim E` for `I ≠ ∅`) and `ℓ ≠ 0`, there are
free vectors `x₀ : σ → E` such that
* every `x₀(G j)` is independent modulo `V j`;
* `⟪ℓ, x₀ u⟫ ≠ 0` for every `u` (homogenisation, Lemma B);
* `dim ⋂ⱼ (V j ⊔ span x₀(G j)) + ∑ δ ≤ dim E`.

Construction. Each slot `s = (j, i)`, `i < δ j`, gets a vector `f s ∈ (V j)ᗮ` (a functional,
via the inner product), generic so that (Lemma A) the `f s` are independent, (Lemma B)
`ℓ ∉ span {f s | u ∈ G s.1}`, and (Lemma C) `dim ((V j)ᗮ ⊓ F_T) ≤ dim E - dim V j - #T`. Each
holds generically by Rado's theorem (`exists_indep_mod_def`) and `exists_open_dense_le_finrank`.
Then `x₀ u` is generic in `K u = {f s | u ∈ G s.1}ᗮ`; Rado's theorem modulo `V j` (whose Hall
condition is Lemma C) and Lemma B give the first two properties, and every `f s` is orthogonal
to `V j ⊔ span x₀(G j)` for its owner `j`, which gives the bound.
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable

namespace RelCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {κ σ : Type*}

section General

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `⋂_{j ∈ I} V j`. -/
def capV (V : κ → Submodule ℝ M) (I : Finset κ) : Submodule ℝ M := ⨅ j ∈ I, V j

/-- `⋂_{j ∈ I} G j` (all of `σ` for `I = ∅`). -/
def capG [Fintype σ] [DecidableEq σ] (G : κ → Finset σ) (I : Finset κ) : Finset σ := I.inf G

/-- `c I = dim ⋂_{j ∈ I} V j + #⋂_{j ∈ I} G j`. -/
def cfun [Fintype σ] [DecidableEq σ] (V : κ → Submodule ℝ M) (G : κ → Finset σ)
    (I : Finset κ) : ℕ :=
  finrank ℝ (capV V I) + #(capG G I)

theorem capV_union [DecidableEq κ] (V : κ → Submodule ℝ M) (I J : Finset κ) :
    capV V (I ∪ J) = capV V I ⊓ capV V J := by
  unfold capV
  exact Finset.iInf_union

theorem capV_anti (V : κ → Submodule ℝ M) {I J : Finset κ} (h : I ⊆ J) :
    capV V J ≤ capV V I :=
  biInf_mono fun _ hj => h hj

theorem capV_le (V : κ → Submodule ℝ M) {I : Finset κ} {j : κ} (hj : j ∈ I) :
    capV V I ≤ V j :=
  biInf_le _ hj

theorem capG_union [Fintype σ] [DecidableEq σ] [DecidableEq κ] (G : κ → Finset σ)
    (I J : Finset κ) : capG G (I ∪ J) = capG G I ∩ capG G J := by
  simp [capG, Finset.inf_union]

theorem capG_anti [Fintype σ] [DecidableEq σ] (G : κ → Finset σ) {I J : Finset κ}
    (h : I ⊆ J) : capG G J ⊆ capG G I :=
  Finset.inf_mono h

theorem capG_le [Fintype σ] [DecidableEq σ] (G : κ → Finset σ) {I : Finset κ} {j : κ}
    (hj : j ∈ I) : capG G I ⊆ G j :=
  Finset.inf_le hj

theorem mem_capG [Fintype σ] [DecidableEq σ] (G : κ → Finset σ) {I : Finset κ} {u : σ} :
    u ∈ capG G I ↔ ∀ j ∈ I, u ∈ G j := by
  simp [capG, Finset.mem_inf]

/-- `c` is supermodular on intersecting pairs. -/
theorem supermod_cfun [FiniteDimensional ℝ M] [Fintype σ] [DecidableEq σ] [DecidableEq κ] (V : κ → Submodule ℝ M)
    (G : κ → Finset σ) : Supermod (cfun V G) := by
  intro I J _
  have hV : finrank ℝ (capV V I) + finrank ℝ (capV V J) ≤
      finrank ℝ (capV V (I ∪ J)) + finrank ℝ (capV V (I ∩ J)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (capV V I) (capV V J)
    have hle : capV V I ⊔ capV V J ≤ capV V (I ∩ J) :=
      sup_le (capV_anti V inter_subset_left) (capV_anti V inter_subset_right)
    have := Submodule.finrank_mono hle
    rw [capV_union]
    omega
  have hG : #(capG G I) + #(capG G J) ≤ #(capG G (I ∪ J)) + #(capG G (I ∩ J)) := by
    have hsub : capG G I ∪ capG G J ⊆ capG G (I ∩ J) :=
      union_subset (capG_anti G inter_subset_left) (capG_anti G inter_subset_right)
    rw [capG_union, ← card_union_add_card_inter (capG G I) (capG G J), add_comm]
    exact Nat.add_le_add_left (card_le_card hsub) _
  unfold cfun
  omega

/-- `c I ≤ dim E` for nonempty `I`. -/
theorem cfun_le [FiniteDimensional ℝ M] [Fintype σ] [DecidableEq σ] (V : κ → Submodule ℝ M) (G : κ → Finset σ)
    (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ finrank ℝ M) {I : Finset κ} (hI : I.Nonempty) :
    cfun V G I ≤ finrank ℝ M := by
  obtain ⟨j, hj⟩ := hI
  have h1 := Submodule.finrank_mono (capV_le V hj)
  have h2 := card_le_card (capG_le G hj)
  have := hdim j
  unfold cfun
  omega

end General

/-! ### Orthogonal complements and spans -/

/-- `(⋂_{i ∈ I} W i)ᗮ = ⨆_{i ∈ I} (W i)ᗮ`. -/
theorem orthogonal_biInf {β : Type*} (W : β → Submodule ℝ E) (I : Finset β) :
    (⨅ i ∈ I, W i)ᗮ = ⨆ i ∈ I, (W i)ᗮ := by
  have h : (⨆ i ∈ I, (W i)ᗮ)ᗮ = ⨅ i ∈ I, W i := by
    rw [← iInf_orthogonal]
    refine iInf_congr fun i => ?_
    by_cases hi : i ∈ I
    · simp [hi, orthogonal_orthogonal]
    · simp [hi]
  rw [← h, orthogonal_orthogonal]

theorem finrank_orthogonal (W : Submodule ℝ E) :
    finrank ℝ Wᗮ = finrank ℝ E - finrank ℝ W := by
  have := W.finrank_add_finrank_orthogonal
  omega

/-- For a family with `dim span f(A) = #A` for all `A`, spans of subfamilies meet as the
subfamilies do. -/
theorem inf_span_image {β : Type*} [DecidableEq β] (f : β → E)
    (hf : ∀ A : Finset β, finrank ℝ (span ℝ (f '' (A : Set β))) = #A) (A B : Finset β) :
    span ℝ (f '' (A : Set β)) ⊓ span ℝ (f '' (B : Set β)) = span ℝ (f '' ((A ∩ B : Finset β) :
      Set β)) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    (le_inf (span_mono (Set.image_mono (by simp))) (span_mono (Set.image_mono (by simp)))) ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq (span ℝ (f '' (A : Set β)))
    (span ℝ (f '' (B : Set β)))
  rw [← span_union, ← Set.image_union, ← coe_union, hf, hf, hf] at h
  rw [hf]
  have := card_union_add_card_inter A B
  omega

theorem iInf_span_image {β γ : Type*} [DecidableEq β] [Fintype β] (f : β → E)
    (hf : ∀ A : Finset β, finrank ℝ (span ℝ (f '' (A : Set β))) = #A) (S : γ → Finset β)
    (T : Finset γ) (hT : T.Nonempty) :
    ⨅ u ∈ T, span ℝ (f '' (S u : Set β)) = span ℝ (f '' ((T.inf S : Finset β) : Set β)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT (by simp)
  | insert u T huT ih =>
    rw [Finset.iInf_insert, Finset.inf_insert]
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [ih hne, inf_span_image f hf]

/-! ### Slots -/

section Slots

variable [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

omit [Fintype κ] in
theorem card_le_sum_image {δ : κ → ℕ} (T : Finset (Σ j, Fin (δ j))) :
    #T ≤ ∑ j ∈ T.image Sigma.fst, δ j := by
  have : T ⊆ (T.image Sigma.fst).sigma fun _ => univ := fun s hs =>
    mem_sigma.2 ⟨mem_image_of_mem _ hs, mem_univ _⟩
  simpa [card_sigma] using card_le_card this

omit [Fintype κ] in
theorem qsum_slots (V : κ → Submodule ℝ E) {δ : κ → ℕ} (T : Finset (Σ j, Fin (δ j))) :
    qsum (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) T = (capV V (T.image Sigma.fst))ᗮ := by
  rw [capV, orthogonal_biInf, qsum]
  apply le_antisymm
  · exact iSup₂_le fun s hs => le_biSup (fun j => (V j)ᗮ) (mem_image_of_mem _ hs)
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
    exact le_biSup (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) hs

theorem sup_orthogonal (A B : Submodule ℝ E) : Aᗮ ⊔ Bᗮ = (A ⊓ B)ᗮ := by
  have h : (Aᗮ ⊔ Bᗮ)ᗮ = A ⊓ B := by
    rw [← inf_orthogonal, orthogonal_orthogonal, orthogonal_orthogonal]
  rw [← h, orthogonal_orthogonal]

/-- The slots whose owner's tail contains `T`. -/
def slotsOf (G : κ → Finset σ) (δ : κ → ℕ) (T : Finset σ) : Finset (Σ j, Fin (δ j)) :=
  univ.filter fun s => T ⊆ G s.1

/-- The slots whose owner's tail contains `u`. -/
def slotsAt (G : κ → Finset σ) (δ : κ → ℕ) (u : σ) : Finset (Σ j, Fin (δ j)) :=
  univ.filter fun s => u ∈ G s.1

omit [Fintype σ] in
theorem inf_slotsAt (G : κ → Finset σ) (δ : κ → ℕ) (T : Finset σ) :
    T.inf (slotsAt G δ) = slotsOf G δ T := by
  ext s
  simp only [Finset.mem_inf, slotsAt, slotsOf, mem_filter, mem_univ, true_and]
  exact ⟨fun h u hu => h u hu, fun h u hu => h hu⟩

theorem image_fst_slotsOf_sub (G : κ → Finset σ) (δ : κ → ℕ) (T : Finset σ)
    {T' : Finset (Σ j, Fin (δ j))} (hT' : T' ⊆ slotsOf G δ T) :
    T ⊆ capG G (T'.image Sigma.fst) := by
  intro u hu
  rw [mem_capG]
  intro j hj
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
  exact (mem_filter.1 (hT' hs)).2 hu

omit [Fintype κ] in
/-- Hall's condition for Lemma A. -/
theorem hall_A (V : κ → Submodule ℝ E) (G : κ → Finset σ) {δ : κ → ℕ}
    (hδ : Feasible (cfun V G) (finrank ℝ E) δ) (T : Finset (Σ j, Fin (δ j))) :
    #T + finrank ℝ (⊥ : Submodule ℝ E) ≤
      finrank ℝ ↥((⊥ : Submodule ℝ E) ⊔ qsum (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) T) := by
  rw [finrank_bot, bot_sup_eq, qsum_slots, finrank_orthogonal]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 := card_le_sum_image T
  have h2 := hδ _ (hne.image Sigma.fst)
  unfold cfun at h2
  omega

/-- Hall's condition for Lemma B (homogenisation). -/
theorem hall_B (V : κ → Submodule ℝ E) (G : κ → Finset σ) {δ : κ → ℕ}
    (hδ : Feasible (cfun V G) (finrank ℝ E) δ) {ℓ : E} (hℓ : ℓ ≠ 0) (u : σ)
    (T : Finset (Σ j, Fin (δ j))) (hT : T ⊆ slotsAt G δ u) :
    #T + finrank ℝ (ℝ ∙ ℓ) ≤
      finrank ℝ ↥((ℝ ∙ ℓ) ⊔ qsum (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) T) := by
  rw [finrank_span_singleton hℓ]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [qsum_empty, sup_bot_eq, finrank_span_singleton hℓ, card_empty]
  have hu : u ∈ capG G (T.image Sigma.fst) := by
    rw [mem_capG]
    intro j hj
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hj
    exact (mem_filter.1 (hT hs)).2
  have h0 : 1 ≤ #(capG G (T.image Sigma.fst)) := card_pos.2 ⟨u, hu⟩
  have h1 := card_le_sum_image T
  have h2 := hδ _ (hne.image Sigma.fst)
  have h3 := Submodule.finrank_mono
    (le_sup_right : qsum (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) T ≤ (ℝ ∙ ℓ) ⊔ _)
  rw [qsum_slots, finrank_orthogonal] at h3
  rw [qsum_slots]
  have h4 := Submodule.finrank_le (capV V (T.image Sigma.fst))
  unfold cfun at h2
  omega

/-- The deficiency of Lemma C. -/
def defC (V : κ → Submodule ℝ E) (j : κ) (T : Finset σ) : ℕ :=
  finrank ℝ E - finrank ℝ (V j) - #T

/-- Hall's condition for Lemma C. -/
theorem hall_C (V : κ → Submodule ℝ E) (G : κ → Finset σ)
    (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ finrank ℝ E) {δ : κ → ℕ}
    (hδ : Feasible (cfun V G) (finrank ℝ E) δ) (j : κ) (T : Finset σ) (hTj : T ⊆ G j)
    (T' : Finset (Σ j, Fin (δ j))) (hT' : T' ⊆ slotsOf G δ T) :
    #T' + finrank ℝ (V j)ᗮ ≤
      finrank ℝ ↥((V j)ᗮ ⊔ qsum (fun s : Σ j, Fin (δ j) => (V s.1)ᗮ) T') + defC V j T := by
  have hTc := card_le_card hTj
  have hdj := hdim j
  rcases T'.eq_empty_or_nonempty with rfl | hne
  · rw [qsum_empty, sup_bot_eq, card_empty]
    omega
  set I' := T'.image Sigma.fst
  rw [qsum_slots, sup_orthogonal, finrank_orthogonal, finrank_orthogonal]
  have hJ : V j ⊓ capV V I' = capV V (insert j I') := by
    rw [insert_eq, capV_union]
    congr 1
    simp [capV]
  rw [hJ]
  have hTJ : T ⊆ capG G (insert j I') := by
    rw [insert_eq, capG_union]
    refine subset_inter ?_ (image_fst_slotsOf_sub G δ T hT')
    simpa [capG] using hTj
  have h1 : #T' ≤ ∑ i ∈ I', δ i := card_le_sum_image T'
  have h2 := hδ (insert j I') (insert_nonempty _ _)
  have h3 : ∑ i ∈ I', δ i ≤ ∑ i ∈ insert j I', δ i := sum_le_sum_of_subset (subset_insert _ _)
  have h4 := card_le_card hTJ
  have h5 := Submodule.finrank_le (capV V (insert j I'))
  have h6 := Submodule.finrank_le (V j)
  unfold cfun at h2
  unfold defC
  omega

end Slots

/-! ### Generic choices through orthogonal projections -/

section Param

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The `s`-th vector of a parameter `p : β → E`, projected to `W s`. -/
def projParam (W : β → Submodule ℝ E) (s : β) : (β → E) →ₗ[ℝ] E :=
  (W s).starProjection.toLinearMap ∘ₗ LinearMap.proj s

omit [Fintype β] [DecidableEq β] in
theorem projParam_mem (W : β → Submodule ℝ E) (s : β) (p : β → E) : projParam W s p ∈ W s :=
  starProjection_apply_mem _ _

omit [Fintype β] [DecidableEq β] in
theorem projParam_of_mem (W : β → Submodule ℝ E) {s : β} {p : β → E} (h : p s ∈ W s) :
    projParam W s p = p s :=
  starProjection_eq_self_iff.2 h

/-- Rado's theorem (with deficiency) holds for an open dense set of parameters. -/
theorem exists_open_dense_rado (W : β → Submodule ℝ E) (U : Submodule ℝ E) (F : Finset β)
    (k : ℕ) (hall : ∀ T ⊆ F, #T + finrank ℝ U ≤ finrank ℝ ↥(U ⊔ qsum W T) + k) :
    ∃ O : Set (β → E), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ U + #F ≤ finrank ℝ ↥(U ⊔ span ℝ ((fun i => projParam W i p) '' (F : Set β))) + k := by
  obtain ⟨q, hq, hr⟩ := exists_indep_mod_def W F U k hall
  have himg : (fun i => projParam W i q) '' (F : Set β) = q '' (F : Set β) :=
    Set.image_congr fun i hi => projParam_of_mem W (hq i hi)
  obtain ⟨O, hO, hOd, hOk⟩ := exists_open_dense_le_finrank_finset
    (fun i => (projParam W i).toAffineMap) U F
    (r := finrank ℝ U + #F - k) (p₀ := q) (by
      have e : (fun i => (projParam W i).toAffineMap q) '' (F : Set β) = q '' F := himg
      rw [e]; omega)
  exact ⟨O, hO, hOd, fun p hp => by
    have := hOk p hp
    exact (Nat.sub_le_iff_le_add.1 this)⟩

end Param

/-! ### The witness -/

section Main

variable [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

omit [Fintype κ] [DecidableEq κ] in
/-- A full-rank family: every subfamily spans a space of its own size. -/
theorem finrank_span_image_eq {β : Type*} [Fintype β] [DecidableEq β] (f : β → E)
    (hf : #(univ : Finset β) ≤ finrank ℝ (span ℝ (f '' ((univ : Finset β) : Set β))))
    (A : Finset β) : finrank ℝ (span ℝ (f '' (A : Set β))) = #A := by
  classical
  apply le_antisymm (finrank_span_image_le f A)
  have hu : ((univ : Finset β) : Set β) = (A : Set β) ∪ ((Aᶜ : Finset β) : Set β) := by
    simp
  rw [hu, Set.image_union, span_union] at hf
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (span ℝ (f '' (A : Set β)))
    (span ℝ (f '' ((Aᶜ : Finset β) : Set β)))
  have h2 := finrank_span_image_le (K := ℝ) f Aᶜ
  have h3 := card_add_card_compl A
  rw [card_univ] at hf
  omega

/-- **The witness.** -/
theorem exists_witness (V : κ → Submodule ℝ E) (G : κ → Finset σ)
    (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ finrank ℝ E) {δ : κ → ℕ}
    (hδ : Feasible (cfun V G) (finrank ℝ E) δ) {ℓ : E} (hℓ : ℓ ≠ 0) :
    ∃ x₀ : σ → E,
      (∀ j, finrank ℝ ↥(V j ⊔ span ℝ (x₀ '' (G j : Set σ))) = finrank ℝ (V j) + #(G j)) ∧
      (∀ u, inner ℝ ℓ (x₀ u) ≠ 0) ∧
      finrank ℝ ↥(⨅ j, V j ⊔ span ℝ (x₀ '' (G j : Set σ))) + ∑ j, δ j ≤ finrank ℝ E := by
  classical
  let Q : (Σ j, Fin (δ j)) → Submodule ℝ E := fun s => (V s.1)ᗮ
  set D := finrank ℝ E with hD
  set L : Submodule ℝ E := ℝ ∙ ℓ with hL
  have hLr : finrank ℝ L = 1 := finrank_span_singleton hℓ
  -- stage 1: the functionals
  obtain ⟨OA, hOA, hOAd, hA⟩ := exists_open_dense_rado Q ⊥ univ 0
    fun T _ => by simpa using hall_A V G hδ T
  have hB : ∀ u : σ, ∃ O : Set ((Σ j, Fin (δ j)) → E), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ L + #(slotsAt G δ u) ≤
        finrank ℝ ↥(L ⊔ span ℝ ((fun i => projParam Q i p) '' (slotsAt G δ u : Set _))) + 0 :=
    fun u => exists_open_dense_rado Q L (slotsAt G δ u) 0
      fun T hT => by simpa using hall_B V G hδ hℓ u T hT
  choose OB hOB hOBd hBk using hB
  have hC : ∀ jT : κ × Finset σ, ∃ O : Set ((Σ j, Fin (δ j)) → E), IsOpen O ∧ Dense O ∧
      (jT.2 ⊆ G jT.1 → ∀ p ∈ O, finrank ℝ (V jT.1)ᗮ + #(slotsOf G δ jT.2) ≤
        finrank ℝ ↥((V jT.1)ᗮ ⊔ span ℝ ((fun i => projParam Q i p) '' (slotsOf G δ jT.2 : Set _)))
          + defC V jT.1 jT.2) := by
    rintro ⟨j, T⟩
    by_cases hT : T ⊆ G j
    · obtain ⟨O, hO, hOd, hk⟩ := exists_open_dense_rado Q (V j)ᗮ (slotsOf G δ T) (defC V j T)
        fun T' hT' => hall_C V G hdim hδ j T hT T' hT'
      exact ⟨O, hO, hOd, fun _ => hk⟩
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun h => absurd h hT⟩
  choose OC hOC hOCd hCk using hC
  have hOf : Dense (OA ∩ ((⋂ u, OB u) ∩ ⋂ jT, OC jT)) := by
    refine Dense.inter_of_isOpen_left hOAd ?_ hOA
    exact Dense.inter_of_isOpen_left (dense_iInter_of_isOpen hOB hOBd)
      (dense_iInter_of_isOpen hOC hOCd) (isOpen_iInter_of_finite hOB)
  obtain ⟨pf, hpA, hpB, hpC⟩ : ∃ p, p ∈ OA ∧ p ∈ ⋂ u, OB u ∧ p ∈ ⋂ jT, OC jT := by
    obtain ⟨p, hp⟩ := hOf.nonempty
    exact ⟨p, hp.1, hp.2.1, hp.2.2⟩
  set f : (Σ j, Fin (δ j)) → E := fun s => projParam Q s pf with hfdef
  have hfQ : ∀ s, f s ∈ (V s.1)ᗮ := fun s => projParam_mem Q s pf
  have hfall : ∀ A : Finset (Σ j, Fin (δ j)), finrank ℝ (span ℝ (f '' (A : Set _))) = #A := by
    apply finrank_span_image_eq
    have := hA pf hpA
    rw [finrank_bot, bot_sup_eq] at this
    simpa using this
  have hfB : ∀ u, finrank ℝ L + #(slotsAt G δ u) ≤
      finrank ℝ ↥(L ⊔ span ℝ (f '' (slotsAt G δ u : Set _))) := fun u => by
    simpa using hBk u pf (Set.mem_iInter.1 hpB u)
  have hfC : ∀ j T, T ⊆ G j → finrank ℝ (V j)ᗮ + #(slotsOf G δ T) ≤
      finrank ℝ ↥((V j)ᗮ ⊔ span ℝ (f '' (slotsOf G δ T : Set _))) + defC V j T :=
    fun j T hT => hCk (j, T) hT pf (Set.mem_iInter.1 hpC (j, T))
  -- stage 2: the free vectors
  let K : σ → Submodule ℝ E := fun u => (span ℝ (f '' (slotsAt G δ u : Set _)))ᗮ
  have hqK : ∀ T : Finset σ, T.Nonempty → qsum K T = (span ℝ (f '' (slotsOf G δ T : Set _)))ᗮ :=
    fun T hT => by
      rw [qsum, ← orthogonal_biInf, iInf_span_image f hfall _ T hT, inf_slotsAt]
  have hX : ∀ j, ∃ O : Set (σ → E), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ (V j) + #(G j) ≤
        finrank ℝ ↥(V j ⊔ span ℝ ((fun i => projParam K i p) '' (G j : Set σ))) + 0 := by
    intro j
    refine exists_open_dense_rado K (V j) (G j) 0 fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [qsum_empty, sup_bot_eq, card_empty]; omega
    rw [hqK T hne]
    have h3 := hfC j T hT
    set F := span ℝ (f '' (slotsOf G δ T : Set _))
    have hperp : (V j ⊔ Fᗮ)ᗮ = (V j)ᗮ ⊓ F := by
      rw [← inf_orthogonal, orthogonal_orthogonal]
    have h1 := (V j ⊔ Fᗮ).finrank_add_finrank_orthogonal
    rw [hperp] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V j)ᗮ F
    have h4 : finrank ℝ F = #(slotsOf G δ T) := hfall _
    have h5 := (V j).finrank_add_finrank_orthogonal
    have h6 := card_le_card hT
    have h7 := hdim j
    unfold defC at h3
    omega
  choose OX hOX hOXd hXk using hX
  have hKL : ∀ u, ¬ K u ≤ Lᗮ := by
    intro u hle
    have h1 : L ≤ span ℝ (f '' (slotsAt G δ u : Set _)) := by
      have := orthogonal_le hle
      rw [orthogonal_orthogonal, orthogonal_orthogonal] at this
      exact this
    have h2 := hfB u
    rw [sup_eq_right.2 h1, hfall] at h2
    omega
  have hY : ∀ u, ∃ O : Set (σ → E), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ Lᗮ + #({u} : Finset σ) ≤
        finrank ℝ ↥(Lᗮ ⊔ span ℝ ((fun i => projParam K i p) '' (({u} : Finset σ) : Set σ))) + 0 := by
    intro u
    refine exists_open_dense_rado K Lᗮ {u} 0 fun T hT => ?_
    rcases Finset.subset_singleton_iff.1 hT with rfl | rfl
    · rw [qsum_empty, sup_bot_eq, card_empty]; omega
    rw [qsum_singleton, card_singleton, add_zero, add_comm]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h =>
      hKL u (by rw [h]; exact le_sup_right))
  choose OY hOY hOYd hYk using hY
  have hOx : Dense ((⋂ j, OX j) ∩ ⋂ u, OY u) :=
    Dense.inter_of_isOpen_left (dense_iInter_of_isOpen hOX hOXd)
      (dense_iInter_of_isOpen hOY hOYd) (isOpen_iInter_of_finite hOX)
  obtain ⟨px, hpX, hpY⟩ := hOx.nonempty
  set x₀ : σ → E := fun u => projParam K u px with hx₀
  refine ⟨x₀, fun j => ?_, fun u => ?_, ?_⟩
  · refine le_antisymm (finrank_sup_span_le _ _ _) ?_
    simpa using hXk j px (Set.mem_iInter.1 hpX j)
  · intro h0
    have hmem : x₀ u ∈ Lᗮ := (mem_orthogonal_singleton_iff_inner_right).2 h0
    have := hYk u px (Set.mem_iInter.1 hpY u)
    rw [coe_singleton, Set.image_singleton, card_singleton, add_zero] at this
    rw [sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hmem)] at this
    omega
  · -- every `f s` is orthogonal to the intersection
    set Wi := ⨅ j, V j ⊔ span ℝ (x₀ '' (G j : Set σ))
    have hle : span ℝ (f '' ((univ : Finset (Σ j, Fin (δ j))) : Set _)) ≤ Wiᗮ := by
      rw [span_le]
      rintro _ ⟨s, -, rfl⟩
      rw [SetLike.mem_coe, mem_orthogonal]
      intro z hz
      have hz' : z ∈ V s.1 ⊔ span ℝ (x₀ '' (G s.1 : Set σ)) := (mem_iInf _).1 hz s.1
      have hsub : V s.1 ⊔ span ℝ (x₀ '' (G s.1 : Set σ)) ≤ (ℝ ∙ f s)ᗮ := by
        refine sup_le (fun v hv => ?_) ?_
        · rw [mem_orthogonal_singleton_iff_inner_right, inner_eq_zero_symm]
          exact (mem_orthogonal _ _).1 (hfQ s) v hv
        · rw [span_le]
          rintro _ ⟨u, hu, rfl⟩
          rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right]
          have hxK : x₀ u ∈ K u := projParam_mem K u px
          have hfs : f s ∈ span ℝ (f '' (slotsAt G δ u : Set _)) :=
            subset_span ⟨s, by simpa [slotsAt] using hu, rfl⟩
          exact (mem_orthogonal _ _).1 hxK _ hfs
      rw [inner_eq_zero_symm]
      exact (mem_orthogonal_singleton_iff_inner_right).1 (hsub hz')
    have h1 := Submodule.finrank_mono hle
    rw [hfall, card_univ, Fintype.card_sigma] at h1
    simp only [Fintype.card_fin] at h1
    have h2 := Wi.finrank_add_finrank_orthogonal
    omega

end Main

end RelCore

end AdmissiblePrescribable
