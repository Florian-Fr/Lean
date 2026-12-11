module

public import TopComb.Prescribable.Defs
public import TopComb.Por.Occurs

@[expose] public section

/-!
# Exact dimensions, monotonicity in `N`, and padding of faces

`TopPrescribable` and `AffPrescribable` (`Prescribable/Defs.lean`) ask for faces of dimensions
`≤ dᵢ`. Many papers ask for `dim σᵢ = dᵢ` exactly (for example arXiv:1702.05466, §2). This file
defines the exact notions and proves that they are equivalent to the `≤`-forms.

* `pushVert e`: the inclusion `Δ_M → Δ_N` onto the face spanned by `e(Fin (M+1))`, for an
  injection `e` of vertex sets (extension by zero); `pushJ e` is the induced inclusion of deleted
  joins `J r M → J r N`, which commutes with `tupAct` (`IsSrMap.comp_pushJ`).
* Monotonicity in `N`: `TopPrescribableAt.mono`, `AffPrescribableAt.mono`, and the exact forms
  `TopPrescribableEqAt.mono`, `AffPrescribableEqAt.mono` (via any vertex injection:
  `….of_push`).
* Padding: `exists_pad` enlarges pairwise disjoint faces with `|σᵢ| ≤ dᵢ + 1` to pairwise disjoint
  faces `τᵢ ⊇ σᵢ` with `|τᵢ| = dᵢ + 1`, if `∑ (dᵢ + 1) ≤ N + 1`. Images of larger faces contain
  those of smaller ones (`ImagesMeet.mono`).
* `DisjFacesEq`, `TopPrescribableEqAt`, `TopPrescribableEq`, `AffPrescribableEqAt`,
  `AffPrescribableEq`, and the equivalences `topPrescribableEq_iff`, `affPrescribableEq_iff`
  with the `≤`-forms.
* The point-set form of affine prescribability (`affPrescribableEq_iff_points`), via
  `affMap_image_face`: the image of a face under an affine map is the convex hull of the images
  of its vertices.
* Continuous prescribability implies affine prescribability (`TopPrescribableEq.affPrescribableEq`
  and the other forms).
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-! ### Face inclusions along injections of vertex sets -/

/-- The inclusion `Δ_M → Δ_N` onto the face spanned by `e(Fin (M + 1))`, for an injection `e` of
vertex sets: extension by zero. -/
def pushVert {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1)) (x : Fin (M + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  Function.extend e x 0

/-- The inclusion `J r M → J r N` of deleted joins induced by `pushVert e`. -/
def pushJ {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1)) (z : Fin r → Fin (M + 1) → ℝ) :
    Fin r → Fin (N + 1) → ℝ :=
  fun i => pushVert e (z i)

section Push

variable {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1))

@[simp] theorem pushVert_apply (x : Fin (M + 1) → ℝ) (v : Fin (M + 1)) :
    pushVert e x (e v) = x v :=
  e.injective.extend_apply x 0 v

theorem pushVert_apply_of_forall_ne {x : Fin (M + 1) → ℝ} {w : Fin (N + 1)}
    (hw : ∀ v, e v ≠ w) : pushVert e x w = 0 := by
  simp only [pushVert]
  rw [Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hw v hv]
  rfl

theorem continuous_pushVert : Continuous (pushVert e) := by
  refine continuous_pi fun w => ?_
  by_cases hw : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := hw
    simp only [pushVert_apply]
    exact continuous_apply v
  · push Not at hw
    simp only [pushVert_apply_of_forall_ne e hw]
    exact continuous_const

theorem pushVert_nonneg {x : Fin (M + 1) → ℝ} (hx : ∀ v, 0 ≤ x v) (w : Fin (N + 1)) :
    0 ≤ pushVert e x w := by
  by_cases hw : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := hw
    rw [pushVert_apply]
    exact hx v
  · push Not at hw
    rw [pushVert_apply_of_forall_ne e hw]

/-- Sums over the image of `e` are sums over the face: `∑_w g (pushVert e x w) • q w` is
`∑_v g (x v) • q (e v)` when `g 0 = 0`. -/
theorem sum_pushVert_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : Fin (M + 1) → ℝ)
    (q : Fin (N + 1) → E) : ∑ w, pushVert e x w • q w = ∑ v, x v • q (e v) :=
  (Fintype.sum_of_injective e e.injective _ _ (fun w hw => by
    rw [pushVert_apply_of_forall_ne e fun v hv => hw ⟨v, hv⟩, zero_smul])
    fun v => by rw [pushVert_apply]).symm

theorem sum_pushVert (x : Fin (M + 1) → ℝ) : ∑ w, pushVert e x w = ∑ v, x v := by
  simpa using sum_pushVert_smul e x (fun _ => (1 : ℝ))

theorem supp_pushVert (x : Fin (M + 1) → ℝ) : supp (pushVert e x) = (supp x).map e := by
  ext w
  rw [mem_supp, mem_map]
  by_cases hw : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := hw
    rw [pushVert_apply]
    constructor
    · intro h
      exact ⟨v, mem_supp.2 h, rfl⟩
    · rintro ⟨v', hv', he⟩
      rw [← e.injective he]
      exact mem_supp.1 hv'
  · push Not at hw
    rw [pushVert_apply_of_forall_ne e hw]
    constructor
    · intro h
      exact absurd rfl h
    · rintro ⟨v, -, he⟩
      exact absurd he (hw v)

theorem pushVert_mem_Simplex {x : Fin (M + 1) → ℝ} (hx : x ∈ Simplex M) :
    pushVert e x ∈ Simplex N :=
  ⟨pushVert_nonneg e hx.1, (sum_pushVert e x).trans hx.2⟩

theorem pushVert_mem_face {σ : Finset (Fin (M + 1))} {x : Fin (M + 1) → ℝ} (hx : x ∈ face σ) :
    pushVert e x ∈ face (σ.map e) :=
  ⟨pushVert_mem_Simplex e hx.1, by rw [supp_pushVert]; exact map_subset_map.2 hx.2⟩

/-- An affine map composed with a face inclusion is the affine map of the restricted vertex
images. -/
theorem affMap_pushVert (p : Fin (N + 1) → Fin d → ℝ) (x : Fin (M + 1) → ℝ) :
    affMap p (pushVert e x) = affMap (p ∘ e) x :=
  sum_pushVert_smul e x p

theorem continuous_pushJ : Continuous (pushJ (r := r) e) :=
  continuous_pi fun i => (continuous_pushVert e).comp (continuous_apply i)

theorem pushJ_mem_J {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ J r M) : pushJ e z ∈ J r N := by
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨fun i => pushVert_nonneg e (h0 i), ?_, fun i j hij => ?_⟩
  · simp only [pushJ, sum_pushVert]
    exact h1
  · simp only [pushJ, supp_pushVert, disjoint_map]
    exact h2 i j hij

theorem pushJ_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (M + 1) → ℝ) :
    pushJ e (tupAct π z) = tupAct π (pushJ e z) :=
  rfl

/-- An `𝔖_r`-map on `J r N` restricts to an `𝔖_r`-map on `J r M` along `pushJ e`. -/
theorem IsSrMap.comp_pushJ {D : ℕ} {Y : Set (Fin r → Fin D → ℝ)}
    {f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin D → ℝ} (hf : IsSrMap tupAct tupAct (J r N) Y f) :
    IsSrMap tupAct tupAct (J r M) Y (f ∘ pushJ e) :=
  ⟨hf.1.comp (continuous_pushJ e).continuousOn fun _ hz => pushJ_mem_J e hz,
    fun _ hz => hf.2.1 (pushJ_mem_J e hz),
    fun π z hz => by
      simp only [Function.comp_apply, pushJ_tupAct]
      exact hf.2.2 π _ (pushJ_mem_J e hz)⟩

end Push

/-! ### Faces, images, and their transport -/

theorem face_mono {N : ℕ} {σ τ : Finset (Fin (N + 1))} (h : σ ⊆ τ) : face σ ⊆ face τ :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

/-- Images of larger faces contain those of smaller ones. -/
theorem ImagesMeet.mono {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ τ : Fin r → Finset (Fin (N + 1))} (h : ImagesMeet f σ) (hστ : ∀ i, σ i ⊆ τ i) :
    ImagesMeet f τ := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun i => Set.image_mono (face_mono (hστ i)) (hy i)⟩

theorem ImagesMeet.push {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1))
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (M + 1))}
    (h : ImagesMeet (f ∘ pushVert e) σ) : ImagesMeet f fun i => (σ i).map e := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  exact ⟨pushVert e x, pushVert_mem_face e hx, rfl⟩

theorem DisjFaces.map {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1)) {dd : Fin r → ℕ}
    {σ : Fin r → Finset (Fin (M + 1))} (h : DisjFaces dd σ) :
    DisjFaces dd fun i => (σ i).map e :=
  ⟨fun i => ⟨(h.1 i).1.map, by rw [card_map]; exact (h.1 i).2⟩,
    fun i j hij => by rw [disjoint_map]; exact h.2 i j hij⟩

/-! ### Exact dimensions -/

/-- `σ₁, …, σ_r` are pairwise disjoint faces of `Δ_N` with `dim σᵢ = dᵢ`, i.e. `|σᵢ| = dᵢ + 1`. -/
def DisjFacesEq {N : ℕ} (dd : Fin r → ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, #(σ i) = dd i + 1) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)

/-- Every continuous map `Δ_N → ℝ^d` maps `r` pairwise disjoint faces of dimensions exactly
`d₁, …, d_r` to sets with a common point. -/
def TopPrescribableEqAt (r d N : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) →
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFacesEq dd σ ∧ ImagesMeet f σ

/-- `(d₁, …, d_r)` is *Tverberg prescribable* for `r` and `d` with exact dimensions
`dim σᵢ = dᵢ`. -/
def TopPrescribableEq (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∃ N, TopPrescribableEqAt r d N dd

/-- Every affine map `Δ_N → ℝ^d` maps `r` pairwise disjoint faces of dimensions exactly
`d₁, …, d_r` to sets with a common point. -/
def AffPrescribableEqAt (r d N : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ p : Fin (N + 1) → Fin d → ℝ, ∃ σ : Fin r → Finset (Fin (N + 1)),
    DisjFacesEq dd σ ∧ ImagesMeet (affMap p) σ

/-- `(d₁, …, d_r)` is *affinely Tverberg prescribable* for `r` and `d` with exact dimensions
`dim σᵢ = dᵢ`. -/
def AffPrescribableEq (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∃ N, AffPrescribableEqAt r d N dd

theorem DisjFacesEq.disjFaces {N : ℕ} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : DisjFacesEq dd σ) : DisjFaces dd σ :=
  ⟨fun i => ⟨card_pos.1 (by rw [h.1 i]; omega), (h.1 i).le⟩, h.2⟩

/-- Pairwise disjoint faces with `|σᵢ| = dᵢ + 1` need `∑ (dᵢ + 1) ≤ N + 1` vertices. -/
theorem DisjFacesEq.sum_le {N : ℕ} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : DisjFacesEq dd σ) : ∑ i, (dd i + 1) ≤ N + 1 := by
  classical
  have hcard : #(univ.biUnion σ) = ∑ i, #(σ i) :=
    card_biUnion fun i _ j _ hij => h.2 i j hij
  have h2 : #(univ.biUnion σ) ≤ N + 1 := by simpa using card_le_univ (univ.biUnion σ)
  simp only [← h.1]
  omega

theorem DisjFacesEq.map {M N : ℕ} (e : Fin (M + 1) ↪ Fin (N + 1)) {dd : Fin r → ℕ}
    {σ : Fin r → Finset (Fin (M + 1))} (h : DisjFacesEq dd σ) :
    DisjFacesEq dd fun i => (σ i).map e :=
  ⟨fun i => by rw [card_map]; exact h.1 i,
    fun i j hij => by rw [disjoint_map]; exact h.2 i j hij⟩

/-! ### Padding -/

/-- Pairwise disjoint subsets of prescribed sizes `m i` of a finite set `U` with
`∑ m i ≤ #U`. -/
theorem exists_pairwise_disjoint_subsets {α : Type*} [DecidableEq α] :
    ∀ {r : ℕ} (U : Finset α) (m : Fin r → ℕ), ∑ i, m i ≤ #U →
      ∃ P : Fin r → Finset α, (∀ i, P i ⊆ U) ∧ (∀ i, #(P i) = m i) ∧
        ∀ i j, i ≠ j → Disjoint (P i) (P j)
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, U, m, h => by
    rw [Fin.sum_univ_succ] at h
    obtain ⟨P0, hP0U, hP0⟩ := exists_subset_card_eq (s := U) (n := m 0) (by omega)
    obtain ⟨P, hPU, hP, hPd⟩ := exists_pairwise_disjoint_subsets (U \ P0)
      (fun i => m i.succ) (by rw [card_sdiff_of_subset hP0U, hP0]; omega)
    have hP0P : ∀ i, Disjoint P0 (P i) := fun i =>
      disjoint_of_subset_right (hPU i) disjoint_sdiff
    refine ⟨Fin.cons P0 P, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · cases i using Fin.cases with
      | zero => exact hP0U
      | succ i => exact (hPU i).trans sdiff_subset
    · cases i using Fin.cases with
      | zero => exact hP0
      | succ i => exact hP i
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hP0P j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hP0P i).symm
        | succ j => exact hPd i j fun h => hij (by rw [h])

/-- **Padding.** Pairwise disjoint faces with `|σᵢ| ≤ dᵢ + 1` extend to pairwise disjoint faces
`τᵢ ⊇ σᵢ` with `|τᵢ| = dᵢ + 1`, provided `∑ (dᵢ + 1) ≤ N + 1`. -/
theorem exists_pad {N : ℕ} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : ∀ i, #(σ i) ≤ dd i + 1) (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hN : ∑ i, (dd i + 1) ≤ N + 1) :
    ∃ τ : Fin r → Finset (Fin (N + 1)), DisjFacesEq dd τ ∧ ∀ i, σ i ⊆ τ i := by
  classical
  set U : Finset (Fin (N + 1)) := univ \ univ.biUnion σ with hU_def
  have hcardB : #(univ.biUnion σ) = ∑ i, #(σ i) :=
    card_biUnion fun i _ j _ hij => hdisj i j hij
  have hU : #U = N + 1 - ∑ i, #(σ i) := by
    rw [hU_def, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcardB]
  have hsum : ∑ i, (dd i + 1 - #(σ i)) + ∑ i, #(σ i) = ∑ i, (dd i + 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hσ i)
  obtain ⟨P, hPU, hP, hPd⟩ :=
    exists_pairwise_disjoint_subsets U (fun i => dd i + 1 - #(σ i)) (by omega)
  have hPσ : ∀ i j, Disjoint (P i) (σ j) := fun i j =>
    disjoint_of_subset_left (hPU i) (disjoint_left.2 fun v hv hvσ =>
      (mem_sdiff.1 hv).2 (mem_biUnion.2 ⟨j, mem_univ _, hvσ⟩))
  refine ⟨fun i => σ i ∪ P i, ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => subset_union_left⟩
  · rw [card_union_of_disjoint (hPσ i i).symm, hP i]
    have := hσ i
    omega
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hdisj i j hij, (hPσ j i).symm⟩, hPσ i j, hPd i j hij⟩

/-- Pairwise disjoint faces with `dim σᵢ ≤ dᵢ` extend to faces with `dim τᵢ = dᵢ` when
`∑ (dᵢ + 1) ≤ N + 1`. -/
theorem DisjFaces.exists_disjFacesEq {N : ℕ} {dd : Fin r → ℕ}
    {σ : Fin r → Finset (Fin (N + 1))} (h : DisjFaces dd σ) (hN : ∑ i, (dd i + 1) ≤ N + 1) :
    ∃ τ : Fin r → Finset (Fin (N + 1)), DisjFacesEq dd τ ∧ ∀ i, σ i ⊆ τ i :=
  exists_pad (fun i => (h.1 i).2) h.2 hN

/-! ### Monotonicity in `N` -/

section Mono

variable {M N : ℕ} {dd : Fin r → ℕ}

theorem TopPrescribableAt.of_push (e : Fin (M + 1) ↪ Fin (N + 1))
    (h : TopPrescribableAt r d M dd) : TopPrescribableAt r d N dd := by
  intro f hf
  obtain ⟨σ, hσ, hm⟩ := h (f ∘ pushVert e)
    (hf.comp (continuous_pushVert e).continuousOn fun _ hx => pushVert_mem_Simplex e hx)
  exact ⟨_, hσ.map e, hm.push e⟩

theorem TopPrescribableEqAt.of_push (e : Fin (M + 1) ↪ Fin (N + 1))
    (h : TopPrescribableEqAt r d M dd) : TopPrescribableEqAt r d N dd := by
  intro f hf
  obtain ⟨σ, hσ, hm⟩ := h (f ∘ pushVert e)
    (hf.comp (continuous_pushVert e).continuousOn fun _ hx => pushVert_mem_Simplex e hx)
  exact ⟨_, hσ.map e, hm.push e⟩

theorem affMap_comp_pushVert (e : Fin (M + 1) ↪ Fin (N + 1)) (p : Fin (N + 1) → Fin d → ℝ) :
    affMap p ∘ pushVert e = affMap (p ∘ e) :=
  funext fun x => affMap_pushVert e p x

theorem AffPrescribableAt.of_push (e : Fin (M + 1) ↪ Fin (N + 1))
    (h : AffPrescribableAt r d M dd) : AffPrescribableAt r d N dd := by
  intro p
  obtain ⟨σ, hσ, hm⟩ := h (p ∘ e)
  rw [← affMap_comp_pushVert] at hm
  exact ⟨_, hσ.map e, hm.push e⟩

theorem AffPrescribableEqAt.of_push (e : Fin (M + 1) ↪ Fin (N + 1))
    (h : AffPrescribableEqAt r d M dd) : AffPrescribableEqAt r d N dd := by
  intro p
  obtain ⟨σ, hσ, hm⟩ := h (p ∘ e)
  rw [← affMap_comp_pushVert] at hm
  exact ⟨_, hσ.map e, hm.push e⟩

/-- **Monotonicity in `N`**: restrict maps on `Δ_N` to the face `Δ_M`. -/
theorem TopPrescribableAt.mono (h : TopPrescribableAt r d M dd) (hMN : M ≤ N) :
    TopPrescribableAt r d N dd :=
  h.of_push (Fin.castLEEmb (by omega))

theorem TopPrescribableEqAt.mono (h : TopPrescribableEqAt r d M dd) (hMN : M ≤ N) :
    TopPrescribableEqAt r d N dd :=
  h.of_push (Fin.castLEEmb (by omega))

theorem AffPrescribableAt.mono (h : AffPrescribableAt r d M dd) (hMN : M ≤ N) :
    AffPrescribableAt r d N dd :=
  h.of_push (Fin.castLEEmb (by omega))

theorem AffPrescribableEqAt.mono (h : AffPrescribableEqAt r d M dd) (hMN : M ≤ N) :
    AffPrescribableEqAt r d N dd :=
  h.of_push (Fin.castLEEmb (by omega))

end Mono

/-! ### Exact versus `≤` dimensions -/

section Bridge

variable {N : ℕ} {dd : Fin r → ℕ}

theorem TopPrescribableEqAt.topPrescribableAt (h : TopPrescribableEqAt r d N dd) :
    TopPrescribableAt r d N dd := fun f hf => by
  obtain ⟨σ, hσ, hm⟩ := h f hf
  exact ⟨σ, hσ.disjFaces, hm⟩

/-- Padding turns faces of dimensions `≤ dᵢ` into faces of dimensions `= dᵢ`. -/
theorem TopPrescribableAt.topPrescribableEqAt (h : TopPrescribableAt r d N dd)
    (hN : ∑ i, (dd i + 1) ≤ N + 1) : TopPrescribableEqAt r d N dd := fun f hf => by
  obtain ⟨σ, hσ, hm⟩ := h f hf
  obtain ⟨τ, hτ, hστ⟩ := hσ.exists_disjFacesEq hN
  exact ⟨τ, hτ, hm.mono hστ⟩

theorem AffPrescribableEqAt.affPrescribableAt (h : AffPrescribableEqAt r d N dd) :
    AffPrescribableAt r d N dd := fun p => by
  obtain ⟨σ, hσ, hm⟩ := h p
  exact ⟨σ, hσ.disjFaces, hm⟩

theorem AffPrescribableAt.affPrescribableEqAt (h : AffPrescribableAt r d N dd)
    (hN : ∑ i, (dd i + 1) ≤ N + 1) : AffPrescribableEqAt r d N dd := fun p => by
  obtain ⟨σ, hσ, hm⟩ := h p
  obtain ⟨τ, hτ, hστ⟩ := hσ.exists_disjFacesEq hN
  exact ⟨τ, hτ, hm.mono hστ⟩

/-- Exact prescribability is equivalent to prescribability with dimensions `≤ dᵢ`. -/
theorem topPrescribableEq_iff : TopPrescribableEq r d dd ↔ TopPrescribable r d dd :=
  ⟨fun ⟨N, h⟩ => ⟨N, h.topPrescribableAt⟩, fun ⟨N, h⟩ =>
    ⟨max N (∑ i, (dd i + 1)), (h.mono (le_max_left _ _)).topPrescribableEqAt
      (by have := le_max_right N (∑ i, (dd i + 1)); omega)⟩⟩

/-- Exact affine prescribability is equivalent to affine prescribability with dimensions
`≤ dᵢ`. -/
theorem affPrescribableEq_iff : AffPrescribableEq r d dd ↔ AffPrescribable r d dd :=
  ⟨fun ⟨N, h⟩ => ⟨N, h.affPrescribableAt⟩, fun ⟨N, h⟩ =>
    ⟨max N (∑ i, (dd i + 1)), (h.mono (le_max_left _ _)).affPrescribableEqAt
      (by have := le_max_right N (∑ i, (dd i + 1)); omega)⟩⟩

/-! ### Continuous versus affine -/

theorem continuous_affMap (p : Fin (N + 1) → Fin d → ℝ) : Continuous (affMap p) := by
  unfold affMap
  fun_prop

theorem TopPrescribableAt.affPrescribableAt (h : TopPrescribableAt r d N dd) :
    AffPrescribableAt r d N dd := fun p => h (affMap p) (continuous_affMap p).continuousOn

theorem TopPrescribableEqAt.affPrescribableEqAt (h : TopPrescribableEqAt r d N dd) :
    AffPrescribableEqAt r d N dd := fun p => h (affMap p) (continuous_affMap p).continuousOn

/-- Every (continuously) prescribable tuple is affinely prescribable. -/
theorem TopPrescribable.affPrescribable (h : TopPrescribable r d dd) : AffPrescribable r d dd :=
  let ⟨N, hN⟩ := h
  ⟨N, hN.affPrescribableAt⟩

/-- Every (continuously) prescribable tuple is affinely prescribable, exact dimensions. -/
theorem TopPrescribableEq.affPrescribableEq (h : TopPrescribableEq r d dd) :
    AffPrescribableEq r d dd :=
  let ⟨N, hN⟩ := h
  ⟨N, hN.affPrescribableEqAt⟩

end Bridge

/-! ### The point-set form of affine prescribability -/

/-- The image of the face `σ` under the affine map with vertex images `p v` is the convex hull
of `p(σ)`. -/
theorem affMap_image_face {N : ℕ} (p : Fin (N + 1) → Fin d → ℝ) (σ : Finset (Fin (N + 1))) :
    affMap p '' face σ = convexHull ℝ (p '' (σ : Set (Fin (N + 1)))) := by
  ext y
  rw [mem_convexHull_image_iff]
  constructor
  · rintro ⟨x, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
    exact ⟨x, h0, fun v hv => notMem_supp.1 fun h => hv (mem_coe.2 (hs h)), h1, rfl⟩
  · rintro ⟨w, h0, hA, h1, rfl⟩
    refine ⟨w, ⟨⟨h0, h1⟩, fun v hv => ?_⟩, rfl⟩
    by_contra h
    exact mem_supp.1 hv (hA v (by rwa [mem_coe]))

theorem affPrescribableEqAt_iff_points {N : ℕ} {dd : Fin r → ℕ} :
    AffPrescribableEqAt r d N dd ↔ ∀ p : Fin (N + 1) → Fin d → ℝ,
      ∃ X : Fin r → Finset (Fin (N + 1)), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i, #(X i) = dd i + 1) ∧
        (⋂ i, convexHull ℝ (p '' (X i : Set (Fin (N + 1))))).Nonempty := by
  simp only [AffPrescribableEqAt, DisjFacesEq, ImagesMeet, affMap_image_face,
    Set.Nonempty, Set.mem_iInter]
  exact forall_congr' fun p => exists_congr fun X => by tauto

/-- **The point-set form** (arXiv:1702.05466, §2): `(d₁, …, d_r)` is affinely prescribable iff
every sufficiently long sequence of points of `ℝ^d` has pairwise disjoint index sets `Xᵢ` with
`|Xᵢ| = dᵢ + 1` whose convex hulls share a point. -/
theorem affPrescribableEq_iff_points {dd : Fin r → ℕ} :
    AffPrescribableEq r d dd ↔ ∃ M, ∀ p : Fin M → Fin d → ℝ,
      ∃ X : Fin r → Finset (Fin M), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ i, #(X i) = dd i + 1) ∧ (⋂ i, convexHull ℝ (p '' (X i : Set (Fin M)))).Nonempty := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N + 1, affPrescribableEqAt_iff_points.1 h⟩
  · rintro ⟨M, hM⟩
    rcases M with _ | N
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨0, fun _ => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, 0,
          fun i => i.elim0⟩⟩
      · obtain ⟨X, -, hX, -⟩ := hM fun v => v.elim0
        have := hX ⟨0, hr⟩
        rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)] at this
        omega
    · exact ⟨N, affPrescribableEqAt_iff_points.2 hM⟩

end TopComb

end
