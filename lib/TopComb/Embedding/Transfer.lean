module

public import TopComb.Embedding.Spaces
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

/-!
# Transfers between embedding spaces

Continuous equivariant maps between the spaces of arXiv:2010.11996 carry coindex lower bounds along.
Postcomposition with a linear isometry `ℝ^d → ℝ^e` shows that the coindex of `Emb_d(X, ℝ^d)` is
monotone in `d`; precomposition with an embedding (or, for almost-embeddings, with a continuous map
that separates points with disjoint supports) compares the spaces of two domains. The section also
records the remark of Section 1 that the reflection of the first `ℓ` coordinates acts freely on
`Emb_ℓ(X, ℝ^d)` exactly when `X` does not embed into `ℝ^{d-ℓ}`.
-/

noncomputable section

open Topology

namespace TopComb.Embedding

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- A continuous map that intertwines two involutions carries coindex lower bounds. -/
theorem coindexGE_of_semiconj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : X → X} {σ : Y → Y} (g : C(X, Y)) (hg : ∀ x, g (τ x) = σ (g x)) {m : ℕ}
    (h : CoindexGE τ m) : CoindexGE σ m := by
  obtain ⟨f, hf⟩ := h
  exact ⟨g.comp f, fun x => by simp [hf, hg]⟩

/-- Postcomposition with a linear isometry, as a map of embedding spaces. -/
def embPostcomp (X : Type*) [TopologicalSpace X] {d e : ℕ} (L : E d →ₗᵢ[ℝ] E e) :
    C(Emb X d, Emb X e) :=
  ⟨fun f => ⟨(⟨L, L.continuous⟩ : C(E d, E e)).comp f.val,
      L.isometry.isEmbedding.comp f.property⟩,
    ((ContinuousMap.continuous_postcomp (⟨L, L.continuous⟩ : C(E d, E e))).comp
      continuous_subtype_val).subtype_mk _⟩

/-- The coindex of `Emb_d(X, ℝ^d)` with the antipodal action is monotone in `d`: postcompose
with a linear isometry `ℝ^d → ℝ^e`. The padding step in Corollary 1.1 of arXiv:2010.11996. -/
theorem coindexGE_emb_mono {X : Type*} [TopologicalSpace X] {d e m : ℕ} (hde : d ≤ e)
    (h : CoindexGE (embFlip X d d) m) : CoindexGE (embFlip X e e) m := by
  obtain ⟨L⟩ : Nonempty (E d →ₗᵢ[ℝ] E e) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  refine coindexGE_of_semiconj (embPostcomp X L) (fun f => ?_) h
  apply Subtype.ext
  ext1 x
  simp [embPostcomp]

/-- Precomposition with an embedding `Y → X`, as a map of embedding spaces. -/
def embPrecomp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (d : ℕ)
    (g : C(Y, X)) (hg : IsEmbedding g) : C(Emb X d, Emb Y d) :=
  ⟨fun f => ⟨f.val.comp g, f.property.comp hg⟩,
    ((ContinuousMap.continuous_precomp g).comp continuous_subtype_val).subtype_mk _⟩

/-- An embedding `Y → X` carries coindex lower bounds from `Emb_ℓ(X, ℝ^d)` to
`Emb_ℓ(Y, ℝ^d)`. -/
theorem coindexGE_emb_of_isEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d ℓ m : ℕ} (g : C(Y, X)) (hg : IsEmbedding g) (h : CoindexGE (embFlip X d ℓ) m) :
    CoindexGE (embFlip Y d ℓ) m :=
  coindexGE_of_semiconj (embPrecomp d g hg) (fun _ => rfl) h

/-- Precomposition with a continuous map `|K| → X` that separates points with disjoint supports,
as a map from embeddings of `X` to almost-embeddings of `K`. -/
def embToAembCompOfDisjoint {N : ℕ} (K : Cx N) {X : Type*} [TopologicalSpace X] (d : ℕ)
    (g : C(K.space, X)) (hg : ∀ x y : K.space, Disjoint (supp x.val) (supp y.val) → g x ≠ g y) :
    C(Emb X d, AEmb K d) :=
  ⟨fun f => ⟨f.val.comp g, fun x y hxy he => hg x y hxy (f.property.injective he)⟩,
    ((ContinuousMap.continuous_precomp g).comp continuous_subtype_val).subtype_mk _⟩

/-- A continuous map `|K| → X` that separates points with disjoint supports carries coindex lower
bounds from `Emb_ℓ(X, ℝ^d)` to `AEmb_ℓ(K, ℝ^d)`. Used for the manifold `ℂP²` in Corollary 1.1
of arXiv:2010.11996, with `KuehnelBanchoff.kuehnelBanchoffMap`. -/
theorem coindexGE_aemb_of_disjoint {N : ℕ} (K : Cx N) {X : Type*} [TopologicalSpace X]
    {d ℓ m : ℕ} (g : C(K.space, X))
    (hg : ∀ x y : K.space, Disjoint (supp x.val) (supp y.val) → g x ≠ g y)
    (h : CoindexGE (embFlip X d ℓ) m) : CoindexGE (aembFlip K d ℓ) m :=
  coindexGE_of_semiconj (embToAembCompOfDisjoint K d g hg) (fun _ => rfl) h

/-- An injective map on `|K|` separates points with disjoint supports, since the support of a
point of `|K|` is nonempty. -/
theorem ne_of_disjoint_of_injective {N : ℕ} {K : Cx N} {X : Type*} {g : K.space → X}
    (hg : Function.Injective g) (x y : K.space) (hxy : Disjoint (supp x.val) (supp y.val)) :
    g x ≠ g y := fun he => by
  have h : x = y := hg he
  subst y
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex
    (show x.val ∈ Simplex N from ⟨x.property.1, x.property.2.1⟩)
  exact Finset.disjoint_left.mp hxy hv hv

/-- A continuous injection `|K| → X` carries coindex lower bounds from `Emb_ℓ(X, ℝ^d)` to
`AEmb_ℓ(K, ℝ^d)`. Used for the manifold `ℝP²` in Corollary 1.1 of arXiv:2010.11996. -/
theorem coindexGE_aemb_of_injective {N : ℕ} (K : Cx N) {X : Type*} [TopologicalSpace X]
    {d ℓ m : ℕ} (g : C(K.space, X)) (hg : Function.Injective g)
    (h : CoindexGE (embFlip X d ℓ) m) : CoindexGE (aembFlip K d ℓ) m :=
  coindexGE_aemb_of_disjoint K g (ne_of_disjoint_of_injective hg) h

/-- The inclusion `ℝ^{d-ℓ} → ℝ^d` onto the last `d - ℓ` coordinates. -/
def lastCoords (d ℓ : ℕ) : E (d - ℓ) →ₗ[ℝ] E d where
  toFun y := WithLp.toLp 2 (fun i => if h : ℓ ≤ i.val then y ⟨i.val - ℓ, by omega⟩ else 0)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' a x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The projection `ℝ^d → ℝ^{d-ℓ}` onto the last `d - ℓ` coordinates. -/
def dropCoords (d ℓ : ℕ) : E d →L[ℝ] E (d - ℓ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin (d - ℓ) => x ⟨i.val + ℓ, by omega⟩)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp }

/-- Section 1 of arXiv:2010.11996: the reflection of the first `ℓ` coordinates has a fixed point
in `Emb(X, ℝ^d)` exactly when `X` embeds into `ℝ^{d-ℓ}`. So the action on `Emb_ℓ(X, ℝ^d)` is
free if and only if `X` does not embed into `ℝ^{d-ℓ}`. -/
theorem embFlip_fixedPoint_iff (X : Type*) [TopologicalSpace X] {d ℓ : ℕ} (hℓ : ℓ ≤ d) :
    (∃ f : Emb X d, embFlip X d ℓ f = f) ↔ ∃ g : C(X, E (d - ℓ)), IsEmbedding g := by
  constructor
  · rintro ⟨f, hf⟩
    have hz (x : X) (i : Fin d) (hi : i.val < ℓ) : f.val x i = 0 := by
      have := congrArg (fun g : Emb X d => g.val x i) hf
      simp only [embFlip_apply, flipFirst_apply, hi, ite_true] at this
      linarith
    refine ⟨(dropCoords d ℓ : C(E d, E (d - ℓ))).comp f.val, ?_⟩
    have hrec (x : X) : lastCoords d ℓ (dropCoords d ℓ (f.val x)) = f.val x := by
      ext i
      by_cases h : ℓ ≤ i.val
      · simp only [lastCoords, dropCoords]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
          PiLp.toLp_apply, h, dite_true]
        have hi : (⟨i.val - ℓ + ℓ, by omega⟩ : Fin d) = i := Fin.ext (by simp only; omega)
        rw [hi]
      · simp [lastCoords, h, hz x i (by omega)]
    have hL : Continuous (lastCoords d ℓ) :=
      LinearMap.continuous_of_finiteDimensional _
    refine IsEmbedding.of_comp ((dropCoords d ℓ).continuous.comp f.val.continuous) hL ?_
    have he : (lastCoords d ℓ) ∘ ((dropCoords d ℓ : C(E d, E (d - ℓ))).comp f.val) = f.val := by
      funext x
      exact hrec x
    rw [he]
    exact f.property
  · rintro ⟨g, hg⟩
    have hL : Continuous (lastCoords d ℓ) := LinearMap.continuous_of_finiteDimensional _
    have hinj : Function.Injective (lastCoords d ℓ) := by
      intro y y' h
      ext j
      have := congrArg (fun v : E d => v ⟨j.val + ℓ, by omega⟩) h
      simp only [lastCoords, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] at this
      rw [dite_eq_left_of_eq_true (by simp), dite_eq_left_of_eq_true (by simp)] at this
      simpa using this
    have hLe : IsEmbedding (lastCoords d ℓ) :=
      (LinearMap.toContinuousLinearMap (lastCoords d ℓ)).isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr hinj) |>.isEmbedding
    refine ⟨⟨(⟨lastCoords d ℓ, hL⟩ : C(E (d - ℓ), E d)).comp g, hLe.comp hg⟩, ?_⟩
    apply Subtype.ext
    ext x i
    simp only [embFlip_apply, flipFirst_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs with hi
    · simp [lastCoords, show ¬ ℓ ≤ i.val by omega]
    · rfl

end TopComb.Embedding
