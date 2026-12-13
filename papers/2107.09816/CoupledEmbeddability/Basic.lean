module

public import TopComb.Coupled.Biskew
public import TopComb.Coupled.Constructions

@[expose] public section

/-!
# Bilinear maps, biskew maps, and configuration spaces

The results of Section 2 of arXiv:2107.09816 on nonsingular bilinear constructions,
coupled `ℤ/2`-embeddings of spheres, the ordered configuration-space test map, and the slices of
Remark 2.10.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled Topology

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Lemma 2.1 of arXiv:2107.09816: a biskew map has a zero when the two sphere
dimensions have disjoint binary digits. -/
theorem lemma_2_1 {m n : ℕ} (hbits : DisjointBits m n)
    (f : C(Sphere m × Sphere n, E (m+n))) (hf : IsBiskew f) : ∃ z, f z = 0 :=
  hopf hbits f f.continuous hf.1 hf.2

/-- Lemma 2.2 of arXiv:2107.09816, the real polynomial-multiplication construction. -/
theorem lemma_2_2 (m n : ℕ) :
    ∃ B : E (m+1) →ₗ[ℝ] E (n+1) →ₗ[ℝ] E (m+n+1), Nonsingular B :=
  exists_nonsingular_polynomial m n

/-- Lemma 2.2 of arXiv:2107.09816, the complex polynomial-multiplication construction. -/
theorem lemma_2_2_complex {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    ∃ B : E (m+1) →ₗ[ℝ] E (n+1) →ₗ[ℝ] E (m+n), Nonsingular B :=
  exists_nonsingular_complex hm hn

/-- Lemma 2.3 of arXiv:2107.09816: a bilinear map is coupled injective exactly when
it is nonsingular. -/
theorem lemma_2_3 {m n d : ℕ} (B : E (m+1) →ₗ[ℝ] E (n+1) →ₗ[ℝ] E d) :
    IsCoupledEmbedding (fun z => B z.1 z.2) ↔ Nonsingular B :=
  isCoupledEmbedding_bilinear_iff B

/-- Corollary 2.4 of arXiv:2107.09816, expressed by embeddings of the two factors
and a nonsingular bilinear map. -/
theorem corollary_2_4 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b d : ℕ} (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) (hB : Nonsingular B)
    (f : C(X, E a)) (hf : IsEmbedding f) (g : C(Y, E b)) (hg : IsEmbedding g) :
    CoupledEmbeddable X Y d :=
  coupledEmbeddable_of_nonsingular B hB f hf.injective g hg.injective

/-- The numerical bound of Corollary 2.4 of arXiv:2107.09816, with the two positive
embedding dimensions written as `p+1` and `q+1`. -/
theorem corollary_2_4_polynomial {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : ℕ} (f : C(X, E (p+1))) (hf : IsEmbedding f)
    (g : C(Y, E (q+1))) (hg : IsEmbedding g) : CoupledEmbeddable X Y (p+q+1) :=
  coupledEmbeddable_polynomial f hf.injective g hg.injective

/-- Proposition 2.5 of arXiv:2107.09816. -/
theorem proposition_2_5 {m n d : ℕ} :
    CoupledZ2Embeddable m n d ↔
      ∃ f : C(Sphere m × Sphere n, E d), IsBiskew f ∧ ∀ z, f z ≠ 0 :=
  coupledZ2Embeddable_iff

/-- Corollary 2.6 of arXiv:2107.09816. -/
theorem corollary_2_6 {m n : ℕ} (hbits : DisjointBits m n) :
    ¬ CoupledZ2Embeddable m n (m+n) :=
  not_coupledZ2Embeddable_of_disjointBits hbits

/-- Corollary 2.7 of arXiv:2107.09816. -/
theorem corollary_2_7 {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    CoupledZ2Embeddable m n (m+n) :=
  coupledZ2Embeddable_complex hm hn

/-- Lemma 2.9 of arXiv:2107.09816: a coupled embedding gives a nonvanishing
configuration-space map that is odd under either transposition. -/
theorem lemma_2_9 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (f : C(X × Y, E d)) (hf : IsCoupledEmbedding f) :
    ∃ G : C(Conf₂ X × Conf₂ Y, E d),
      (∀ x y, G (Conf₂.swap x, y) = -G (x, y)) ∧
      (∀ x y, G (x, Conf₂.swap y) = -G (x, y)) ∧ ∀ z, G z ≠ 0 :=
  exists_configuration_difference f hf

/-- Remark 2.10 of arXiv:2107.09816, in the injective form: for a coupled embedding, the slice
differences `x ↦ f(x,y₁) - f(x,y₂)` for `y₁ ≠ y₂` and `y ↦ f(x₁,y) - f(x₂,y)` for `x₁ ≠ x₂` are
injective. -/
theorem remark_2_10 {X Y V : Type*} [AddCommGroup V] {f : X × Y → V}
    (hf : IsCoupledEmbedding f) :
    (∀ y₁ y₂ : Y, y₁ ≠ y₂ → Function.Injective (fun x => f (x, y₁) - f (x, y₂))) ∧
      ∀ x₁ x₂ : X, x₁ ≠ x₂ → Function.Injective (fun y => f (x₁, y) - f (x₂, y)) :=
  ⟨fun _ _ hy => hf.injective_sub_left hy, fun _ _ hx => hf.injective_sub_right hx⟩

/-- Proposition 2.13 of arXiv:2107.09816, with the coindex bounds expressed by
equivariant maps from spheres into the configuration spaces. -/
theorem proposition_2_13 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {m n d : ℕ} (f : C(X × Y, E d)) (hf : IsCoupledEmbedding f)
    (hX : CoindexGE (Conf₂.swap (X := X)) m) (hY : CoindexGE (Conf₂.swap (X := Y)) n) :
    ∃ G : C(Sphere m × Sphere n, E d), IsBiskew G ∧ ∀ z, G z ≠ 0 :=
  biskew_of_configuration_coindices f hf hX hY

end CoupledEmbeddability
