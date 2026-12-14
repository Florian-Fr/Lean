import TopComb.Embedding.Lower
import TopComb.Embedding.Transfer
import TopComb.Index.Joined

/-!
# Isotopies and nonsingular maps

Lemma 2.1, Lemma 3.1(a), (e), (f), and Lemma 5.1 of arXiv:2010.11996, the remarks of Section 1
on free actions and on odd dimensions, and the chirality criterion of Section 2.

For odd `d`, the reflection `flipFirst d 1` and the antipodal map `-id` of `ℝ^d` differ by the
negation of the last `d − 1` coordinates, an even number of them. Rotations by `θ ∈ [0, π]` in
the coordinate planes `(1, 2), (3, 4), …, (d − 2, d − 1)` (`oddRot`) join the two maps through
linear homeomorphisms, so every embedding is joined to its mirror image `flipFirst d 1 ∘ f`
exactly when it is joined to `−f`.
-/

noncomputable section

open Topology TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Section 1 of arXiv:2010.11996: the action on `Emb_ℓ(X, ℝ^d)` is free if and only if `X`
does not embed into `ℝ^{d-ℓ}`. -/
theorem emb_action_free_iff (X : Type*) [TopologicalSpace X] {d ℓ : ℕ} (hℓ : ℓ ≤ d) :
    (∀ f : Emb X d, embFlip X d ℓ f ≠ f) ↔ ¬ ∃ g : C(X, E (d-ℓ)), IsEmbedding g := by
  rw [← embFlip_fixedPoint_iff X hℓ]
  push Not
  rfl

/-- Lemma 2.1 of arXiv:2010.11996: coindex at least one is equivalent to a path from
an embedding to its coordinate reflection in the compact-open embedding space. -/
theorem lemma_2_1 (X : Type*) [TopologicalSpace X] (d ℓ : ℕ) :
    CoindexGE (embFlip X d ℓ) 1 ↔ ∃ f, Joined f (embFlip X d ℓ f) :=
  coindexGE_one_iff (continuous_embFlip X d ℓ) (embFlip_involutive X d ℓ)

/-- Section 2 of arXiv:2010.11996: all embeddings `X → ℝ^d` are chiral, that is, none is joined
to its mirror image by a path of embeddings, exactly when `coind Emb_1(X, ℝ^d) ≤ 0`. -/
theorem embeddings_chiral_iff (X : Type*) [TopologicalSpace X] (d : ℕ) :
    (∀ f : Emb X d, ¬ Joined f (embFlip X d 1 f)) ↔ ¬ CoindexGE (embFlip X d 1) 1 := by
  rw [lemma_2_1]
  push Not
  rfl

/-- Lemma 3.1(a) of arXiv:2010.11996. -/
theorem lemma_3_1_a (k : ℕ) :
    ∃ B : E 1 →ₗ[ℝ] E k →ₗ[ℝ] E k, Nonsingular B := exists_nonsingular_scalar k

/-- Lemma 3.1(e) of arXiv:2010.11996. -/
theorem lemma_3_1_e (p q : ℕ) :
    ∃ B : E (p+1) →ₗ[ℝ] E (q+1) →ₗ[ℝ] E (p+q+1), Nonsingular B :=
  exists_nonsingular_polynomial p q

/-- Lemma 3.1(f) of arXiv:2010.11996. -/
theorem lemma_3_1_f {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∃ B : E (p+1) →ₗ[ℝ] E (q+1) →ₗ[ℝ] E (p+q), Nonsingular B :=
  exists_nonsingular_complex hp hq

/-- Lemma 5.1 of arXiv:2010.11996. A skew-linear map is encoded as a jointly continuous
family of injective linear maps, odd in its sphere parameter. -/
theorem lemma_5_1 {X : Type*} [TopologicalSpace X] {p q d : ℕ}
    (ι : C(X, E (p+1))) (hι : IsEmbedding ι)
    (S : Sphere q → E (p+1) →ₗ[ℝ] E d)
    (hS : Continuous (fun z : Sphere q × E (p+1) => S z.1 z.2))
    (hodd : ∀ y v, S (-y) v = -S y v)
    (hns : ∀ y, Function.Injective (S y)) : CoindexGE (embFlip X d d) q :=
  coindexGE_emb_of_skewLinear ι hι S hS hodd hns

/-- The numerical lower bound in Lemma 5.1 of arXiv:2010.11996. -/
theorem lemma_5_1_bound {X : Type*} [TopologicalSpace X] {p q d : ℕ}
    (ι : C(X, E (p+1))) (hι : IsEmbedding ι) (hd : p+q+1 ≤ d) :
    CoindexGE (embFlip X d d) q := coindexGE_emb_of_dimension ι hι hd

/-- The coordinate `j` of a point of `ℝ^d`, and `0` for `j ≥ d`. -/
def coordN {d : ℕ} (x : E d) (j : ℕ) : ℝ := if h : j < d then x ⟨j, h⟩ else 0

theorem coordN_val {d : ℕ} (x : E d) (i : Fin d) : coordN x i.val = x i := by
  simp [coordN, i.isLt]

theorem continuous_coordN (d j : ℕ) : Continuous fun x : E d => coordN x j := by
  unfold coordN
  split_ifs with h
  · exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  · exact continuous_const

/-- The negation of the first coordinate of `ℝ^d` followed by the rotations by `θ` in the
coordinate planes `(1, 2), (3, 4), …` (coordinates counted from `0`). For odd `d` this is
`flipFirst d 1` at `θ = 0` and `x ↦ −x` at `θ = π`. -/
def oddRot (d : ℕ) (θ : ℝ) (x : E d) : E d :=
  WithLp.toLp 2 fun i =>
    if i.val = 0 then -x i
    else if i.val % 2 = 1 then Real.cos θ * x i - Real.sin θ * coordN x (i.val + 1)
    else Real.sin θ * coordN x (i.val - 1) + Real.cos θ * x i

theorem oddRot_apply (d : ℕ) (θ : ℝ) (x : E d) (i : Fin d) :
    oddRot d θ x i = if i.val = 0 then -x i
      else if i.val % 2 = 1 then Real.cos θ * x i - Real.sin θ * coordN x (i.val + 1)
      else Real.sin θ * coordN x (i.val - 1) + Real.cos θ * x i := rfl

theorem coordN_oddRot {d j : ℕ} (θ : ℝ) (x : E d) (hj : j < d) :
    coordN (oddRot d θ x) j = if j = 0 then -coordN x j
      else if j % 2 = 1 then Real.cos θ * coordN x j - Real.sin θ * coordN x (j + 1)
      else Real.sin θ * coordN x (j - 1) + Real.cos θ * coordN x j := by
  simp only [coordN, hj, ↓reduceDIte, oddRot_apply]

theorem continuous_oddRot (d : ℕ) : Continuous (Function.uncurry (oddRot d)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hx : Continuous fun p : ℝ × E d => p.2 i :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hc (j : ℕ) : Continuous fun p : ℝ × E d => coordN p.2 j :=
    (continuous_coordN d j).comp continuous_snd
  have hcos : Continuous fun p : ℝ × E d => Real.cos p.1 := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous fun p : ℝ × E d => Real.sin p.1 := Real.continuous_sin.comp continuous_fst
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    exact hx.neg
  · by_cases h1 : i.val % 2 = 1
    · simp only [h0, h1, ↓reduceIte]
      exact (hcos.mul hx).sub (hsin.mul (hc _))
    · simp only [h0, h1, ↓reduceIte]
      exact (hsin.mul (hc _)).add (hcos.mul hx)

/-- For odd `d`, the rotation by `−θ` undoes the rotation by `θ`. -/
theorem oddRot_neg_oddRot {d : ℕ} (hd : Odd d) (θ : ℝ) (x : E d) :
    oddRot d (-θ) (oddRot d θ x) = x := by
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd
  have hsc := Real.sin_sq_add_cos_sq θ
  suffices h : ∀ n < d, coordN (oddRot d (-θ) (oddRot d θ x)) n = coordN x n by
    ext i
    have := h i.val i.isLt
    rwa [coordN_val, coordN_val] at this
  intro n hn
  by_cases h0 : n = 0
  · subst h0
    simp [coordN_oddRot _ _ hn]
  · by_cases h1 : n % 2 = 1
    · have hn1 : n + 1 < d := by omega
      have h0' : ¬ n + 1 = 0 := by omega
      have h1' : ¬ (n + 1) % 2 = 1 := by omega
      simp only [coordN_oddRot _ _ hn, coordN_oddRot _ _ hn1, h0, h0', h1, h1', ↓reduceIte,
        Nat.add_sub_cancel, Real.cos_neg, Real.sin_neg]
      linear_combination coordN x n * hsc
    · have hn1 : n - 1 < d := by omega
      have h0' : ¬ n - 1 = 0 := by omega
      have h1' : (n - 1) % 2 = 1 := by omega
      have hn' : n - 1 + 1 = n := by omega
      simp only [coordN_oddRot _ _ hn, coordN_oddRot _ _ hn1, h0, h0', h1, h1', hn',
        ↓reduceIte, Real.cos_neg, Real.sin_neg]
      linear_combination coordN x n * hsc

/-- For odd `d`, `oddRot d θ` as a homeomorphism of `ℝ^d`. -/
def oddRotHomeomorph {d : ℕ} (hd : Odd d) (θ : ℝ) : E d ≃ₜ E d where
  toFun := oddRot d θ
  invFun := oddRot d (-θ)
  left_inv := oddRot_neg_oddRot hd θ
  right_inv := fun x => by simpa using oddRot_neg_oddRot hd (-θ) x
  continuous_toFun := (continuous_oddRot d).uncurry_left θ
  continuous_invFun := (continuous_oddRot d).uncurry_left (-θ)

theorem oddRot_zero (d : ℕ) (x : E d) : oddRot d 0 x = flipFirst d 1 x := by
  ext i
  rw [oddRot_apply, flipFirst_apply, Real.cos_zero, Real.sin_zero]
  by_cases h0 : i.val = 0
  · simp [h0]
  · have : ¬ i.val < 1 := by omega
    split_ifs <;> ring

theorem oddRot_pi (d : ℕ) (x : E d) : oddRot d Real.pi x = -x := by
  ext i
  rw [oddRot_apply, Real.cos_pi, Real.sin_pi, PiLp.neg_apply]
  split_ifs <;> ring

/-- For odd `d`, every embedding's mirror image `flipFirst d 1 ∘ f` is joined to `−f` in the
compact-open embedding space, by the path `t ↦ oddRot d (π t) ∘ f`. -/
theorem joined_embFlip_one_embFlip_all (X : Type*) [TopologicalSpace X] {d : ℕ} (hd : Odd d)
    (f : Emb X d) : Joined (embFlip X d 1 f) (embFlip X d d f) := by
  have hg : Continuous fun p : unitInterval × X => (Real.pi * (p.1 : ℝ), f.val p.2) :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
      (f.val.continuous.comp continuous_snd)
  let F : C(unitInterval × X, E d) :=
    ⟨Function.uncurry (oddRot d) ∘ fun p => (Real.pi * (p.1 : ℝ), f.val p.2),
      (continuous_oddRot d).comp hg⟩
  have he (t : unitInterval) : IsEmbedding (F.curry t) :=
    (oddRotHomeomorph hd (Real.pi * t)).isEmbedding.comp f.property
  refine ⟨⟨⟨fun t => ⟨F.curry t, he t⟩, F.curry.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    ext x : 1
    change oddRot d (Real.pi * 0) (f.val x) = flipFirst d 1 (f.val x)
    rw [mul_zero, oddRot_zero]
  · apply Subtype.ext
    ext x : 1
    change oddRot d (Real.pi * 1) (f.val x) = flipFirst d d (f.val x)
    rw [mul_one, oddRot_pi, flipFirst_all]

/-- Section 1 of arXiv:2010.11996: for odd `d`, `coind Emb_d(X, ℝ^d) ≥ 1` if and only if
`coind Emb_1(X, ℝ^d) ≥ 1`, since `−f` is also a mirror image of `f`. -/
theorem coindexGE_one_emb_odd (X : Type*) [TopologicalSpace X] {d : ℕ} (hd : Odd d) :
    CoindexGE (embFlip X d d) 1 ↔ CoindexGE (embFlip X d 1) 1 := by
  rw [lemma_2_1, lemma_2_1]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.trans (joined_embFlip_one_embFlip_all X hd f).symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.trans (joined_embFlip_one_embFlip_all X hd f)⟩

/-- Section 1 of arXiv:2010.11996: for odd `d`, `coind Emb_d(X, ℝ^d) = 0` if and only if
embeddings `X → ℝ^d` exist and every one of them is chiral. -/
theorem section_1_odd (X : Type*) [TopologicalSpace X] {d : ℕ} (hd : Odd d) :
    (CoindexGE (embFlip X d d) 0 ∧ ¬ CoindexGE (embFlip X d d) 1) ↔
      (Nonempty (Emb X d) ∧ ∀ f : Emb X d, ¬ Joined f (embFlip X d 1 f)) := by
  have h0 : CoindexGE (embFlip X d d) 0 ↔ Nonempty (Emb X d) := by
    constructor
    · rintro ⟨g, -⟩
      exact ⟨g ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    · rintro ⟨a⟩
      exact ConnectedCover.coindex_zero (τ := ⟨embFlip X d d, continuous_embFlip X d d⟩)
        (embFlip_involutive X d d) a
  rw [h0, coindexGE_one_emb_odd X hd, embeddings_chiral_iff]

end SpacesOfEmbeddings
