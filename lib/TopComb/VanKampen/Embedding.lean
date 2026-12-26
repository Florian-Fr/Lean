module

public import TopComb.VanKampen.Class
public import TopComb.VanKampen.ConfigurationMap
public import TopComb.HW.SBFinal

@[expose] public section

/-!
# The van Kampen obstruction

Let `K` be a finite simplicial complex of dimension at most `n`. The van Kampen obstruction
`vanKampenClass K n` is the obstruction class (`obstructionClass`) for `r = 2` factors of dimension
`n` and maps to `ℝ^{2n}`: a class in the equivariant cohomology `H^{2n}_{𝔖₂}(Π_2^{(n,n)}(K); ℤ)` of
the simplicial deleted product, the union of the products `σ × τ` of disjoint faces of `K`. (The
exchange of the factors acts on the coefficients by `(-1)^{2n} = 1`, so this is the cohomology
of the quotient by the free involution with untwisted integer coefficients.) It is represented by
the cochain `σ × τ ↦ f(σ) · f(τ)` of the intersection numbers of a map `f : |K| → ℝ^{2n}` in general
position.

* `vanKampenClass_eq_mk`: every map in general position represents the class;
* `restrict_vanKampenClass`: naturality for subcomplexes;
* `vanKampenClass_eq_zero_iff_exists_srMap`, `vanKampenClass_eq_zero_iff_oddSphereMap`,
  `vanKampenClass_eq_zero_iff_ind_le`: for `n ≥ 2` the class vanishes if and only if there is an
  equivariant map of the deleted product to `S^{2n-1}`, or equivalently an odd map
  `Conf₂ |K| → S^{2n-1}`, or `ind (Conf₂ |K|) ≤ 2n - 1`;
* `vanKampenClass_eq_zero_of_injective`: it vanishes if `|K|` embeds topologically in `ℝ^{2n}`,
  for every `n ≥ 1`; and `vanKampenClass_eq_zero_of_disjoint_images`: more generally if there is an
  almost embedding;
* `vanKampen_shapiro_wu`: for `n ≥ 3` the class vanishes if and only if `|K|` embeds in `ℝ^{2n}`,
  topologically or piecewise linearly.

For `n = 2` the vanishing of the class does not imply that `|K|` embeds in `ℝ⁴`: M. H. Freedman,
V. S. Krushkal and P. Teichner, *Van Kampen's embedding obstruction is incomplete for 2-complexes
in ℝ⁴* (1994). This is not formalized here.
-/

noncomputable section

open Finset

namespace TopComb.VanKampen

variable {N n : ℕ} {K K' : Cx N}

theorem two_mul_eq (n : ℕ) : 2 * n = (2 - 1) * (2 * n) :=
  (one_mul _).symm

theorem sum_pair_eq (n : ℕ) : ∑ i, (![n, n] : Fin 2 → ℕ) i = (2 - 1) * (2 * n) := by
  rw [Fin.sum_univ_two, ← two_mul_eq]
  exact (two_mul n).symm

theorem pair_apply (n : ℕ) (i : Fin 2) : (![n, n] : Fin 2 → ℕ) i = n := by
  fin_cases i <;> rfl

/-- **The van Kampen obstruction** of `K` to an embedding in `ℝ^{2n}`, for a finite simplicial
complex `K` of dimension at most `n`: the class in `H^{2n}_{𝔖₂}(Π_2^{(n,n)}(K); ℤ)` of the cochain
`σ × τ ↦ f(σ) · f(τ)` of the intersection numbers of a map `f : |K| → ℝ^{2n}` in general position.
It does not depend on `f` (`vanKampenClass_eq_mk`). -/
def vanKampenClass (K : Cx N) (n : ℕ) : EquivariantCohomology K ![n, n] (2 * n) (2 * n) ℤ :=
  obstructionClass K ![n, n] (2 * n) (2 * n)

/-- The cocycle of the intersection numbers `f(σ) · f(τ)` of a map `f : |K| → ℝ^{2n}`. -/
def intersectionCocycle (K : Cx N) (n : ℕ) (f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ) :
    cocycles K ![n, n] (2 * n) (2 * n) ℤ :=
  ⟨phi K ![n, n] f, phi_mem_cocycles (sum_pair_eq n) (two_mul_eq n) f⟩

theorem isCell_pair_iff {σ : Fin 2 → Finset (Fin (N + 1))} :
    IsCell K ![n, n] (2 * n) σ ↔
      (∀ i, σ i ∈ K.faces) ∧ Disjoint (σ 0) (σ 1) ∧ ∀ i, #(σ i) = n + 1 := by
  constructor
  · rintro ⟨⟨hK, hd, π, hπ⟩, hdim⟩
    refine ⟨hK, hd 0 1 (by decide), ?_⟩
    have h0 := hπ 0
    have h1 := hπ 1
    simp only [pair_apply] at h0 h1
    simp only [prodDim, dims, Fin.sum_univ_two] at hdim
    have p0 := card_pos.2 (K.nonempty_of_mem _ (hK 0))
    have p1 := card_pos.2 (K.nonempty_of_mem _ (hK 1))
    intro i
    fin_cases i
    · change #(σ 0) = n + 1
      omega
    · change #(σ 1) = n + 1
      omega
  · rintro ⟨hK, hd, hc⟩
    refine ⟨⟨hK, fun i j hij => ?_, 1, fun i => ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij
    · simp only [pair_apply]
      exact (hc i).le
    · simp only [prodDim, dims, Fin.sum_univ_two, hc]
      omega

/-- The value of the intersection cocycle on a pair of disjoint `n`-faces is the intersection number
of their images. -/
theorem intersectionCocycle_apply (f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ)
    {σ : Fin 2 → Finset (Fin (N + 1))} (hσ : ∀ i, σ i ∈ K.faces) (hd : Disjoint (σ 0) (σ 1))
    (hn : ∀ i, #(σ i) = n + 1) : (intersectionCocycle K n f).1 σ = interNum f σ := by
  have h : IsCell K ![n, n] ((2 - 1) * (2 * n)) σ := by
    rw [← two_mul_eq]
    exact isCell_pair_iff.2 ⟨hσ, hd, hn⟩
  change phi K ![n, n] f σ = _
  simp only [phi, h, ↓reduceIte]

/-- **Every map in general position represents the van Kampen obstruction** by its cocycle of
intersection numbers. -/
theorem vanKampenClass_eq_mk (hn : 1 ≤ n) {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ}
    (hf : IsGP K ![n, n] f) : vanKampenClass K n = .mk (intersectionCocycle K n f) :=
  obstructionClass_eq_mk le_rfl (by omega) (sum_pair_eq n) (two_mul_eq n) hf

/-- **Naturality for subcomplexes**: the van Kampen obstruction of `K` restricts to that of a
subcomplex. -/
theorem restrict_vanKampenClass (hn : 1 ≤ n) (h : K'.faces ⊆ K.faces) :
    EquivariantCohomology.restrict (isPiCell_of_faces_subset h) (vanKampenClass K n) =
      vanKampenClass K' n :=
  restrict_obstructionClass le_rfl (by omega) (fun i => by rw [pair_apply]; omega) (sum_pair_eq n)
    (sum_pair_eq n) (two_mul_eq n) h _

/-- If the van Kampen obstruction of `K` vanishes, so does that of every subcomplex. -/
theorem vanKampenClass_eq_zero_of_subset (hn : 1 ≤ n) (h : K'.faces ⊆ K.faces)
    (h0 : vanKampenClass K n = 0) : vanKampenClass K' n = 0 := by
  rw [← restrict_vanKampenClass hn h, h0, map_zero]

/-! ### Vanishing and equivariant maps -/

/-- The van Kampen obstruction vanishes if there is an `𝔖₂`-map from the deleted product
`Π_2^{(n,n)}(K)` to `S(W_2^{⊕2n}) ≅ S^{2n-1}`. -/
theorem vanKampenClass_eq_zero_of_srMap (hn : 1 ≤ n)
    (h : ∃ g, IsSrMap tupAct tupAct (PiK K ![n, n]) (SW 2 (2 * n)) g) : vanKampenClass K n = 0 :=
  obstructionClass_eq_zero_of_srMap le_rfl (by omega) (fun i => by rw [pair_apply]; omega)
    (sum_pair_eq n) (two_mul_eq n) h

/-- **The van Kampen obstruction is the only obstruction to an equivariant map**: for `n ≥ 2` it
vanishes if and only if there is an `𝔖₂`-map from the deleted product `Π_2^{(n,n)}(K)` to
`S(W_2^{⊕2n}) ≅ S^{2n-1}`. -/
theorem vanKampenClass_eq_zero_iff_exists_srMap (hn : 2 ≤ n) :
    vanKampenClass K n = 0 ↔
      ∃ g, IsSrMap tupAct tupAct (PiK K ![n, n]) (SW 2 (2 * n)) g :=
  obstructionClass_eq_zero_iff le_rfl (fun i => by rw [pair_apply]; omega) (sum_pair_eq n)
    (two_mul_eq n)

/-- The van Kampen obstruction vanishes if there is a continuous map `Conf₂ |K| → S^{2n-1}` that is
odd for the exchange of the two points. -/
theorem vanKampenClass_eq_zero_of_oddSphereMap (hn : 1 ≤ n)
    (h : HW.OddSphereMap K.space (2 * n)) : vanKampenClass K n = 0 :=
  vanKampenClass_eq_zero_of_srMap hn (HW.exists_srMap_PiK_of_oddSphereMap _ h)

/-- For a complex of dimension at most `n`, `n ≥ 2`, the van Kampen obstruction vanishes if and only
if there is a continuous map `Conf₂ |K| → S^{2n-1}` that is odd for the exchange of the two
points. -/
theorem vanKampenClass_eq_zero_iff_oddSphereMap (hn : 2 ≤ n) (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    vanKampenClass K n = 0 ↔ HW.OddSphereMap K.space (2 * n) :=
  (vanKampenClass_eq_zero_iff_exists_srMap hn).trans (oddSphereMap_iff_exists_srMap hK).symm

/-- For a complex of dimension at most `n`, `n ≥ 2`, the van Kampen obstruction vanishes if and only
if the ℤ/2-index of the configuration space of two points of `|K|` is at most `2n - 1`. -/
theorem vanKampenClass_eq_zero_iff_ind_le (hn : 2 ≤ n) (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    letI := Z2.ofInvolution (Conf₂.swap (X := K.space)) (Conf₂.swap_involutive K.space)
    vanKampenClass K n = 0 ↔ Z2.ind (Conf₂ K.space) ≤ (2 * n - 1 : ℕ) := by
  have h : 2 * n = 2 * n - 1 + 1 := by omega
  rw [vanKampenClass_eq_zero_iff_oddSphereMap hn hK, ← HW.oddSphereMap_succ_iff_ind_le, ← h]

/-! ### Embeddings -/

/-- **The van Kampen obstruction vanishes for almost embeddable complexes**: if there is a
continuous map `f : |K| → ℝ^{2n}` that sends disjoint faces of `K` to disjoint sets, then
`vanKampenClass K n = 0`. -/
theorem vanKampenClass_eq_zero_of_disjoint_images (hn : 1 ≤ n)
    {f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ} (hf : ContinuousOn f K.space)
    (h : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)) :
    vanKampenClass K n = 0 := by
  refine obstructionClass_eq_zero_of_noCoincidence le_rfl (by omega)
    (fun i => by rw [pair_apply]; omega) (sum_pair_eq n) (two_mul_eq n) hf ?_
  rintro σ ⟨-, hσ⟩ hσK ⟨y, hy⟩
  exact Set.disjoint_left.1 (h _ (hσK 0) _ (hσK 1) (hσ 0 1 (by decide))) (hy 0) (hy 1)

/-- **The van Kampen obstruction vanishes for embeddable complexes** (E. R. van Kampen, *Komplexe in
euklidischen Räumen*, 1932): if `|K|` has an injective continuous map to `ℝ^{2n}`, `n ≥ 1`, then
`vanKampenClass K n = 0`. -/
theorem vanKampenClass_eq_zero_of_injective (hn : 1 ≤ n)
    (f : C(K.space, EuclideanSpace ℝ (Fin (2 * n)))) (hf : Function.Injective f) :
    vanKampenClass K n = 0 :=
  vanKampenClass_eq_zero_of_oddSphereMap hn
    (HW.oddSphereMap_of_continuous_injective f f.continuous hf)

/-- A complex whose van Kampen obstruction does not vanish does not embed in `ℝ^{2n}`. -/
theorem not_injective_of_vanKampenClass_ne_zero (hn : 1 ≤ n) (h : vanKampenClass K n ≠ 0)
    (f : C(K.space, EuclideanSpace ℝ (Fin (2 * n)))) : ¬ Function.Injective f :=
  fun hf => h (vanKampenClass_eq_zero_of_injective hn f hf)

/-- **Completeness of the van Kampen obstruction** (E. R. van Kampen 1932, A. Shapiro 1957, W.-T. Wu
1965). For a finite simplicial complex `K` of dimension at most `n`, `n ≥ 3`, the following are
equivalent:

1. the van Kampen obstruction `vanKampenClass K n` vanishes;
2. `|K|` has a piecewise linear embedding in `ℝ^{2n}`;
3. `|K|` has a topological embedding in `ℝ^{2n}`;
4. there is a continuous map `|K| → ℝ^{2n}` that sends disjoint faces of `K` to disjoint sets;
5. there is a continuous map `Conf₂ |K| → S^{2n-1}` that is odd for the exchange of the points.

The implication from 5 to 2 is the PL Haefliger–Weber theorem (`HW.weberStmt`). For `n = 2` the
implication from 1 to 3 does not hold (M. H. Freedman, V. S. Krushkal and P. Teichner, *Van Kampen's
embedding obstruction is incomplete for 2-complexes in ℝ⁴*, 1994). -/
theorem vanKampen_shapiro_wu (hn : 3 ≤ n) (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    List.TFAE [vanKampenClass K n = 0,
      HW.PLEmbeds K (2 * n),
      ∃ f : K.space → EuclideanSpace ℝ (Fin (2 * n)), Topology.IsEmbedding f,
      ∃ f : (Fin (N + 1) → ℝ) → Fin (2 * n) → ℝ, ContinuousOn f K.space ∧
        ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ),
      HW.OddSphereMap K.space (2 * n)] := by
  tfae_have 1 → 5 := (vanKampenClass_eq_zero_iff_oddSphereMap (by omega) hK).1
  tfae_have 5 → 2 := HW.weberStmt N n (2 * n) K hK (by omega)
  tfae_have 2 → 3 := by
    rintro ⟨f, hpl, hinj⟩
    have hc : Continuous fun x : K.space => WithLp.toLp 2 (f x) :=
      (PiLp.continuous_toLp 2 _).comp hpl.isPiecewiseAffineOn.continuousOn.domRestrict
    have : CompactSpace K.space := isCompact_iff_compactSpace.1
      ((isCompact_Simplex N).of_isClosed_subset K.isClosed_space fun x hx => ⟨hx.1, hx.2.1⟩)
    exact ⟨_, (hc.isClosedEmbedding fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (WithLp.toLp_injective 2 hxy))).isEmbedding⟩
  tfae_have 3 → 1 := fun ⟨f, hf⟩ =>
    vanKampenClass_eq_zero_of_injective (by omega) ⟨f, hf.continuous⟩ hf.injective
  tfae_have 2 → 4 := by
    rintro ⟨f, hpl, hinj⟩
    refine ⟨f, hpl.isPiecewiseAffineOn.continuousOn, fun σ hσ τ hτ hd => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := hinj (K.face_subset_space hτ hy) (K.face_subset_space hσ hx) hxy
    obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
    exact Finset.disjoint_left.1 hd (hx.2 hv) (hy.2 hv)
  tfae_have 4 → 1 := fun ⟨f, hf, h⟩ => vanKampenClass_eq_zero_of_disjoint_images (by omega) hf h
  tfae_finish

/-- For `n ≥ 3` the van Kampen obstruction of a complex of dimension at most `n` vanishes if and
only if the complex has a PL embedding in `ℝ^{2n}`. -/
theorem vanKampenClass_eq_zero_iff_plEmbeds (hn : 3 ≤ n) (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    vanKampenClass K n = 0 ↔ HW.PLEmbeds K (2 * n) :=
  (vanKampen_shapiro_wu hn hK).out 1 2

/-- **Topological and piecewise linear embeddability agree** for complexes of dimension at most `n`
in `ℝ^{2n}`, `n ≥ 3`. -/
theorem plEmbeds_iff_exists_isEmbedding (hn : 3 ≤ n) (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) :
    HW.PLEmbeds K (2 * n) ↔
      ∃ f : K.space → EuclideanSpace ℝ (Fin (2 * n)), Topology.IsEmbedding f :=
  (vanKampen_shapiro_wu hn hK).out 2 3

end TopComb.VanKampen

end
