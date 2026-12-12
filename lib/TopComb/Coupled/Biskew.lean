module

public import TopComb.Coupled.Basic
public import TopComb.Embedding.Bilinear
public import TopComb.Index.Products.Hopf
public import TopComb.Index.Sphere

@[expose] public section

/-!
# Biskew maps and ordered configuration spaces

The antipodal rectangular difference relates coupled `ℤ/2`-embeddings of two spheres to
nonvanishing biskew maps. Hopf's theorem supplies the disjoint-binary-digit obstruction,
and nonsingular bilinear maps supply constructions. On arbitrary spaces, the rectangular
difference gives a nonvanishing map on the product of the two-point configuration spaces.
These are Propositions 2.5 and 2.13, Corollaries 2.6–2.7, and Lemma 2.9 of arXiv:2107.09816.
-/

noncomputable section

namespace TopComb.Coupled

open Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- A map on a product of spheres is biskew if it is odd in each variable.
The convention of Section 2.1 of arXiv:2107.09816. -/
def IsBiskew {m n d : ℕ} (f : Sphere m × Sphere n → E d) : Prop :=
  (∀ x y, f (-x, y) = -f (x, y)) ∧ (∀ x y, f (x, -y) = -f (x, y))

/-- Coupled injectivity restricted to antipodal pairs, as in Section 2.3 of
arXiv:2107.09816. -/
def IsCoupledZ2Embedding {m n d : ℕ} (f : Sphere m × Sphere n → E d) : Prop :=
  ∀ x y, rectangularDifference f x (-x) y (-y) ≠ 0

/-- Existence of the coupled `ℤ/2`-embeddings in Proposition 2.5 of arXiv:2107.09816. -/
def CoupledZ2Embeddable (m n d : ℕ) : Prop :=
  ∃ f : C(Sphere m × Sphere n, E d), IsCoupledZ2Embedding f

/-- The antipodal rectangular difference used in Proposition 2.5 of arXiv:2107.09816. -/
def antipodalDifference {m n d : ℕ} (f : C(Sphere m × Sphere n, E d)) :
    C(Sphere m × Sphere n, E d) :=
  ⟨fun z => rectangularDifference f z.1 (-z.1) z.2 (-z.2), by
    unfold rectangularDifference
    fun_prop⟩

/-- The antipodal rectangular difference is biskew.
The symmetrization in Proposition 2.5 of arXiv:2107.09816. -/
theorem antipodalDifference_biskew {m n d : ℕ} (f : C(Sphere m × Sphere n, E d)) :
    IsBiskew (antipodalDifference f) := by
  constructor
  · intro x y
    simpa only [antipodalDifference, ContinuousMap.coe_mk, neg_neg] using
      rectangularDifference_swap_left f x (-x) y (-y)
  · intro x y
    simpa only [antipodalDifference, ContinuousMap.coe_mk, neg_neg] using
      rectangularDifference_swap_right f x (-x) y (-y)

/-- For a biskew map, its antipodal rectangular difference is four times the original map.
The identity underlying Proposition 2.5 of arXiv:2107.09816. -/
theorem antipodalDifference_eq_four_smul {m n d : ℕ}
    (f : C(Sphere m × Sphere n, E d)) (hf : IsBiskew f) (x : Sphere m) (y : Sphere n) :
    antipodalDifference f (x, y) = (4 : ℝ) • f (x, y) := by
  change f (x, y) + f (-x, -y) - f (x, -y) - f (-x, y) = _
  rw [hf.1 x (-y), hf.2 x y, hf.1 x y, neg_neg]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- A nonvanishing biskew map is a coupled `ℤ/2`-embedding.
The reverse implication of Proposition 2.5 of arXiv:2107.09816. -/
theorem isCoupledZ2Embedding_of_biskew_nonzero {m n d : ℕ}
    (f : C(Sphere m × Sphere n, E d)) (hf : IsBiskew f) (hz : ∀ z, f z ≠ 0) :
    IsCoupledZ2Embedding f := by
  intro x y h
  change antipodalDifference f (x, y) = 0 at h
  rw [antipodalDifference_eq_four_smul f hf] at h
  exact hz (x, y) ((smul_eq_zero.mp h).resolve_left (by norm_num))

/-- Proposition 2.5 of arXiv:2107.09816: coupled antipodal injectivity is equivalent
to the existence of a nonvanishing biskew map. -/
theorem coupledZ2Embeddable_iff {m n d : ℕ} :
    CoupledZ2Embeddable m n d ↔
      ∃ f : C(Sphere m × Sphere n, E d), IsBiskew f ∧ ∀ z, f z ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨antipodalDifference f, antipodalDifference_biskew f, fun z => hf z.1 z.2⟩
  · rintro ⟨f, hf, hz⟩
    exact ⟨f, isCoupledZ2Embedding_of_biskew_nonzero f hf hz⟩

/-- Corollary 2.6 of arXiv:2107.09816, including zero-dimensional spheres. -/
theorem not_coupledZ2Embeddable_of_disjointBits {m n : ℕ} (hbits : DisjointBits m n) :
    ¬ CoupledZ2Embeddable m n (m+n) := by
  intro h
  obtain ⟨f, hf, hz⟩ := coupledZ2Embeddable_iff.mp h
  obtain ⟨z, hzero⟩ := hopf hbits f f.continuous hf.1 hf.2
  exact hz z hzero

/-- Restriction of a nonsingular bilinear map to unit spheres is a coupled
`ℤ/2`-embedding, as used in Corollary 2.7 of arXiv:2107.09816. -/
theorem coupledZ2Embeddable_of_nonsingular {m n d : ℕ}
    (B : E (m+1) →ₗ[ℝ] E (n+1) →ₗ[ℝ] E d) (hB : TopComb.Embedding.Nonsingular B) :
    CoupledZ2Embeddable m n d := by
  let f : C(Sphere m × Sphere n, E d) :=
    ⟨fun z => B z.1.val z.2.val, (TopComb.Embedding.continuous_bilinear B).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  apply coupledZ2Embeddable_iff.mpr
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    change B (-x.val) y.val = -B x.val y.val
    simp
  · intro x y
    change B x.val (-y.val) = -B x.val y.val
    simp
  · intro z hzero
    rcases hB z.1.val z.2.val hzero with hx | hy
    · have hnorm := z.1.property
      simp [hx] at hnorm
    · have hnorm := z.2.property
      simp [hy] at hnorm

/-- Corollary 2.7 of arXiv:2107.09816: odd-dimensional spheres admit a coupled
`ℤ/2`-embedding in the sum of their dimensions. -/
theorem coupledZ2Embeddable_complex {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    CoupledZ2Embeddable m n (m+n) := by
  obtain ⟨B, hB⟩ := TopComb.Embedding.exists_nonsingular_complex hm hn
  exact coupledZ2Embeddable_of_nonsingular B hB

section Configuration

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The rectangular-difference map on ordered two-point configuration spaces.
The construction in Lemma 2.9 of arXiv:2107.09816. -/
def configurationDifference {d : ℕ} (f : C(X × Y, E d)) :
    C(Conf₂ X × Conf₂ Y, E d) :=
  ⟨fun z => rectangularDifference f z.1.val.1 z.1.val.2 z.2.val.1 z.2.val.2, by
    unfold rectangularDifference
    fun_prop⟩

/-- Interchanging the first ordered configuration negates the map of Lemma 2.9 of
arXiv:2107.09816. -/
theorem configurationDifference_swap_left {d : ℕ} (f : C(X × Y, E d))
    (x : Conf₂ X) (y : Conf₂ Y) :
    configurationDifference f (Conf₂.swap x, y) = -configurationDifference f (x, y) :=
  rectangularDifference_swap_left f x.val.1 x.val.2 y.val.1 y.val.2

/-- Interchanging the second ordered configuration negates the map of Lemma 2.9 of
arXiv:2107.09816. -/
theorem configurationDifference_swap_right {d : ℕ} (f : C(X × Y, E d))
    (x : Conf₂ X) (y : Conf₂ Y) :
    configurationDifference f (x, Conf₂.swap y) = -configurationDifference f (x, y) :=
  rectangularDifference_swap_right f x.val.1 x.val.2 y.val.1 y.val.2

/-- A coupled embedding has a nonvanishing configuration-space rectangular difference.
Lemma 2.9 of arXiv:2107.09816. -/
theorem configurationDifference_ne_zero {d : ℕ} (f : C(X × Y, E d))
    (hf : IsCoupledEmbedding f) (z : Conf₂ X × Conf₂ Y) :
    configurationDifference f z ≠ 0 :=
  hf z.1.val.1 z.1.val.2 z.2.val.1 z.2.val.2 z.1.property z.2.property

/-- Lemma 2.9 of arXiv:2107.09816, with its two equivariance identities written separately. -/
theorem exists_configuration_difference {d : ℕ} (f : C(X × Y, E d))
    (hf : IsCoupledEmbedding f) :
    ∃ G : C(Conf₂ X × Conf₂ Y, E d),
      (∀ x y, G (Conf₂.swap x, y) = -G (x, y)) ∧
      (∀ x y, G (x, Conf₂.swap y) = -G (x, y)) ∧ ∀ z, G z ≠ 0 :=
  ⟨configurationDifference f, configurationDifference_swap_left f,
    configurationDifference_swap_right f, configurationDifference_ne_zero f hf⟩

/-- Sphere witnesses for the two configuration-space coindices give a nonvanishing
biskew map. Proposition 2.13 of arXiv:2107.09816 in the map-existence formulation of coindex. -/
theorem biskew_of_configuration_coindices {m n d : ℕ} (f : C(X × Y, E d))
    (hf : IsCoupledEmbedding f) (hX : CoindexGE (Conf₂.swap (X := X)) m)
    (hY : CoindexGE (Conf₂.swap (X := Y)) n) :
    ∃ G : C(Sphere m × Sphere n, E d), IsBiskew G ∧ ∀ z, G z ≠ 0 := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  let G : C(Sphere m × Sphere n, E d) :=
    (configurationDifference f).comp
      ⟨fun z => (a z.1, b z.2),
        (a.continuous.comp continuous_fst).prodMk (b.continuous.comp continuous_snd)⟩
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    change configurationDifference f (a (-x), b y) = -configurationDifference f (a x, b y)
    rw [ha, configurationDifference_swap_left]
  · intro x y
    change configurationDifference f (a x, b (-y)) = -configurationDifference f (a x, b y)
    rw [hb, configurationDifference_swap_right]
  · intro z
    exact configurationDifference_ne_zero f hf (a z.1, b z.2)

end Configuration

end TopComb.Coupled
