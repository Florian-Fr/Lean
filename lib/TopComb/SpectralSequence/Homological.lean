module

public import TopComb.SpectralSequence.Embedding
import all TauCeti.Algebra.Homology.SpectralSequence.Reindex

/-!
# The homological spectral sequence of an increasing filtration of a chain complex

Let `F` be a decreasing filtration of a cochain complex `K`, and read `K` as a chain complex with
`C_n = K^{-n}` and the increasing filtration `G_p = F^{-p}`. The homological form of the spectral
sequence, `E^r_{p,q} = E_r^{-p,-q}` with the differentials `d^r : E^r_{p,q} → E^r_{p-r,q+r-1}`, is
`TopComb.CochainFiltration.homologicalSpectralSequence`. From the page `E^1` on it is the
homological spectral sequence of TauCeti (`TopComb.CochainFiltration.homologicalPageIsoTauCeti`).

For an increasing filtration `G_p` of a chain complex `L` with degrees in `ℕ`, preserved by the
differential, `TopComb.ChainFiltration.spectralSequence` is the homological spectral sequence. If
`G_{a-1} = 0` and `G_b = L`, then:

* `TopComb.ChainFiltration.firstPageEquiv`: `E¹_{p,q} ≅ H_{p+q}(Q)` for surjective homomorphisms
  `G_p L_n → Q_n` with kernels `G_{p-1} L_n` that commute with the differentials;
* `TopComb.ChainFiltration.IsFiniteBetween.subsingleton_homology`: `H_n(L) = 0` if `E^r_{p,q} = 0`
  for all `p + q = n`;
* `TopComb.ChainFiltration.IsFiniteBetween.exists_diagonalRank_eq`: for finitely generated `L_n`
  there are numbers `e_n ≥ 0` with `∑_{p+q=n} rk E^r_{p,q} = rk H_n(L) + e_n + e_{n+1}`; hence
  `rk H_n(L) ≤ ∑_{p+q=n} rk E^r_{p,q}`
  (`TopComb.ChainFiltration.IsFiniteBetween.finrank_homology_le`);
* `TopComb.ChainFiltration.IsFiniteBetween.bigradedEulerChar_page`: the Euler characteristic of a
  page is that of the homology of `L`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module

universe v

namespace TopComb

variable {R : Type*} [Ring R]

namespace CochainFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

theorem neg_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' (⟨r + 0, 1 - (r + 0)⟩ : ℤ × ℤ)).Rel (Equiv.neg _ i) (Equiv.neg _ j) := by
  obtain ⟨p, q⟩ := i
  obtain ⟨p', q'⟩ := j
  simp only [ComplexShape.up', Equiv.neg_apply, Prod.neg_mk, Prod.mk_add_mk, Prod.mk.injEq]
  lia

/-- **The homological form of the spectral sequence**: `E^r_{p,q} = E_r^{-p,-q}`, with the
differentials `d^r : E^r_{p,q} → E^r_{p-r,q+r-1}`, `r ≥ 0`. -/
def homologicalSpectralSequence :
    SpectralSequence (ModuleCat.{v} R) (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 0 :=
  F.spectralSequence.reindex 0 (Equiv.neg _) neg_rel_iff (by lia)

/-- The isomorphism `E^r_{p,q} ≅ E_r^{-p,-q}`. -/
def homologicalPageIso (r : ℤ) (hr : 0 ≤ r) (i : ℤ × ℤ) :
    (F.homologicalSpectralSequence.page r hr).X i ≅ (F.spectralSequence.page r hr).X (-i) :=
  SpectralSequence.reindexPageXIso 0 _ _ _ _ r r hr (add_zero r) i (-i) rfl

/-- The isomorphisms `E^r_{p,q} ≅ E_r^{-p,-q}` commute with the differentials. -/
theorem homologicalPageIso_comm (r : ℤ) (hr : 0 ≤ r) (i j : ℤ × ℤ) :
    (F.homologicalPageIso r hr i).hom ≫ (F.spectralSequence.page r hr).d (-i) (-j) =
      (F.homologicalSpectralSequence.page r hr).d i j ≫ (F.homologicalPageIso r hr j).hom := by
  have key : ∀ r' (h : r + 0 = r'), (F.homologicalSpectralSequence.page r hr).d i j ≫
      (SpectralSequence.reindexPageXIso 0 (Equiv.neg _) neg_rel_iff (by lia) F.spectralSequence
        r r' hr h j (-j) rfl).hom =
        (SpectralSequence.reindexPageXIso 0 (Equiv.neg _) neg_rel_iff (by lia) F.spectralSequence
          r r' hr h i (-i) rfl).hom ≫ (F.spectralSequence.page r' (by lia)).d (-i) (-j) := by
    rintro _ rfl
    let f := (F.homologicalSpectralSequence.page r hr).d i j
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  exact (key r (add_zero r)).symm

/-- From the page `E^1` on, the entries are those of the homological spectral sequence of TauCeti
for the increasing filtration `p ↦ F^{-p}`. -/
def homologicalPageIsoTauCeti (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    (F.homologicalSpectralSequence.page r (by lia)).X (p, q) ≅
      ((CochainComplex.homologicalFiltrationSpectralSequence (fun t ↦ F.subobject (-t))
        (F.antitone_subobject.comp fun _ _ h ↦ neg_le_neg h)).page r hr).X (p, q) :=
  F.homologicalPageIso r (by lia) (p, q) ≪≫
    (HomologicalComplex.eval _ _ (-p, -q)).mapIso (F.pageIsoOne r hr) ≪≫
      CochainComplex.decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl (-p) (-q)
        (1 - 2 * p - q) (p - 1) (by lia) (by lia) ≪≫
        (CochainComplex.homologicalFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl p q
          _ _ rfl rfl).symm

theorem diagonalRank_homologicalPage (r : ℤ) (hr : 0 ≤ r) (n : ℤ) :
    SpectralSequence.diagonalRank (F.homologicalSpectralSequence.page r hr).X n =
      SpectralSequence.diagonalRank (F.spectralSequence.page r hr).X (-n) := by
  rw [SpectralSequence.diagonalRank, SpectralSequence.diagonalRank, ← finsum_comp_equiv
    (Equiv.neg ℤ)]
  refine finsum_congr fun p ↦ ?_
  refine (F.homologicalPageIso r hr (-p, n - -p)).toLinearEquiv.finrank_eq.trans ?_
  have e : (-(-p, n - -p) : ℤ × ℤ) = (p, -n - p) := Prod.ext (neg_neg p) (by
    change -(n - -p) = -n - p
    lia)
  rw [e]

theorem bigradedEulerChar_homologicalPage (r : ℤ) (hr : 0 ≤ r) :
    SpectralSequence.bigradedEulerChar (F.homologicalSpectralSequence.page r hr).X =
      SpectralSequence.bigradedEulerChar (F.spectralSequence.page r hr).X := by
  rw [SpectralSequence.bigradedEulerChar, SpectralSequence.bigradedEulerChar,
    ← finsum_comp_equiv (Equiv.neg (ℤ × ℤ))]
  refine finsum_congr fun i ↦ ?_
  have e : finrank R ((F.homologicalSpectralSequence.page r hr).X (-i)) =
      finrank R ((F.spectralSequence.page r hr).X i) := by
    rw [(F.homologicalPageIso r hr (-i)).toLinearEquiv.finrank_eq, neg_neg]
  have e' : (-i.1 + -i.2).negOnePow = (i.1 + i.2).negOnePow := by
    rw [← neg_add, Int.negOnePow_neg]
  exact congrArg₂ (fun (u : ℤˣ) (k : ℕ) ↦ (u : ℤ) * (k : ℤ)) e' e

end CochainFiltration

/-- **Increasing filtrations of a chain complex** `L` of modules with degrees in `ℕ`: submodules
`G_p L_n`, increasing in `p` and preserved by the differential. -/
@[ext]
structure ChainFiltration (L : ChainComplex (ModuleCat.{v} R) ℕ) where
  /-- The submodule `G_p L_n`. -/
  sub : ℤ → ∀ n, Submodule R (L.X n)
  mono : ∀ {p q : ℤ}, p ≤ q → ∀ n, sub p n ≤ sub q n
  d_mem : ∀ (p : ℤ) (n m : ℕ) (x : L.X n), x ∈ sub p n → L.d n m x ∈ sub p m

namespace ChainFiltration

variable {L : ChainComplex (ModuleCat.{v} R) ℕ} (G : ChainFiltration L)

/-- The decreasing filtration `F^p = G_{-p}` of the cochain complex `K` with `K^{-n} = L_n`. -/
def cochain : CochainFiltration (L.extend ComplexShape.embeddingDownNat) :=
  CochainFiltration.ofChainNat G.sub G.mono G.d_mem

/-- **The homological spectral sequence** of an increasing filtration of a chain complex, from the
page `E^0` on, with the differentials `d^r : E^r_{p,q} → E^r_{p-r,q+r-1}`. -/
abbrev spectralSequence :
    SpectralSequence (ModuleCat.{v} R) (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 0 :=
  G.cochain.homologicalSpectralSequence

/-- The filtration is `0 = G_{a-1} ⊆ G_a ⊆ ⋯ ⊆ G_b = L`. -/
structure IsFiniteBetween (a b : ℤ) : Prop where
  /-- `G_{a-1}` is zero. -/
  bot : ∀ n, G.sub (a - 1) n = ⊥
  /-- `G_b` is the whole complex. -/
  top : ∀ n, G.sub b n = ⊤

variable {G} {a b : ℤ} (h : G.IsFiniteBetween a b)

include h

theorem IsFiniteBetween.cochain : G.cochain.IsFiniteBetween (-b) (-a) :=
  CochainFiltration.isFiniteBetween_ofEmbedding (fun p ↦ G.sub (-p))
    (fun h ↦ G.mono (neg_le_neg h)) (fun p ↦ G.d_mem (-p))
    (fun n ↦ (congrArg (fun p ↦ G.sub p n) (neg_neg b)).trans (h.top n))
    (fun n ↦ (congrArg (fun p ↦ G.sub p n) (show -(-a + 1) = a - 1 by lia)).trans (h.bot n))

theorem IsFiniteBetween.subsingleton_page (r : ℤ) (hr : 0 ≤ r) {p : ℤ} (hp : p < a ∨ b < p)
    (q : ℤ) : Subsingleton ((G.spectralSequence.page r hr).X (p, q)) :=
  have := h.cochain.subsingleton_page r hr (p := -p) (by lia) (-q)
  (G.cochain.homologicalPageIso r hr (p, q)).toLinearEquiv.injective.subsingleton

omit h in
variable (G) in
/-- **The first page.** Let `φ_n : G_p L_n → Q_n` be surjective homomorphisms with kernels
`G_{p-1} L_n` that commute with the differentials. Then `E¹_{p,q} ≅ H_{p+q}(Q)`. -/
def firstPageEquiv {Q : ChainComplex (ModuleCat.{v} R) ℕ} {p : ℤ}
    (φ : ∀ n, G.sub p n →ₗ[R] Q.X n)
    (hφ : ∀ n m (x : G.sub p n), Q.d n m (φ n x) = φ m ⟨L.d n m x.1, G.d_mem p n m x.1 x.2⟩)
    (hs : ∀ n, Function.Surjective (φ n)) (hk : ∀ n x, φ n x = 0 ↔ x.1 ∈ G.sub (p - 1) n)
    {q : ℤ} {n : ℕ} (hn : p + q = n) :
    (G.spectralSequence.page 1).X (p, q) ≃ₗ[R] Q.homology n := by
  have hp : - -p = p := neg_neg p
  let S (p : ℤ) (n : ℕ) : Submodule R (L.X n) := G.sub (-p) n
  let φ' (n : ℕ) : S (-p) n →ₗ[R] Q.X n := φ n ∘ₗ Submodule.inclusion (G.mono hp.le n)
  have hφ' : ∀ n m (x : S (-p) n),
      Q.d n m (φ' n x) = φ' m ⟨L.d n m x.1, G.d_mem (- -p) n m x.1 x.2⟩ := fun n m x ↦ hφ n m _
  have hs' : ∀ n, Function.Surjective (φ' n) := fun n x ↦ by
    obtain ⟨y, rfl⟩ := hs n x
    exact ⟨⟨y.1, G.mono hp.ge n y.2⟩, rfl⟩
  have hk' : ∀ n x, φ' n x = 0 ↔ x.1 ∈ S (-p + 1) n := fun n x ↦ by
    refine (hk n _).trans ?_
    rw [show S (-p + 1) n = G.sub (p - 1) n from congrArg (fun p ↦ G.sub p n) (by lia)]
    rfl
  let e₁ := CochainFiltration.firstPageEquivOfEmbedding ComplexShape.embeddingDownNat (S := S)
    (p := -p) (q := -q) (i := n) (fun h ↦ G.mono (neg_le_neg h)) (fun p ↦ G.d_mem (-p)) φ' hφ' hs'
      hk' (show -p + -q = -(n : ℤ) by lia)
  exact (G.cochain.homologicalPageIso 1 zero_le_one (p, q)).toLinearEquiv ≪≫ₗ e₁

/-- If the entries `E^r_{p,q}`, `p + q = n`, of some page vanish, then `H_n(L) = 0`. -/
theorem IsFiniteBetween.subsingleton_homology (r : ℤ) (hr : 0 ≤ r) (n : ℕ)
    (h₀ : ∀ p q : ℤ, p + q = n → Subsingleton ((G.spectralSequence.page r hr).X (p, q))) :
    Subsingleton (L.homology n) :=
  have := h.cochain.subsingleton_homology r hr (-(n : ℤ)) fun p q hd ↦ by
    have := h₀ (-p) (-q) (by lia)
    have e : (-(-p, -q) : ℤ × ℤ) = (p, q) := Prod.ext (neg_neg p) (neg_neg q)
    exact e ▸ (G.cochain.homologicalPageIso r hr (-p, -q)).toLinearEquiv.symm.injective.subsingleton
  (homologyExtendEquiv ComplexShape.embeddingDownNat L (n := -(n : ℤ))
    rfl).symm.injective.subsingleton

section Ranks

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R]
  (hL : ∀ n, Module.Finite R (L.X n)) (r : ℤ) (hr : 0 ≤ r)

include hL

/-- **The ranks of a page and of the homology**: there are numbers `e_n ≥ 0`, `n ∈ ℤ`, with
`∑_{p+q=n} rk E^r_{p,q} = rk H_n(L) + e_n + e_{n+1}` for all `n ≥ 0`, and
`∑_{p+q=n} rk E^r_{p,q} = e_n + e_{n+1}` for `n < 0`. -/
theorem IsFiniteBetween.exists_diagonalRank_eq : ∃ e : ℤ → ℕ,
    (∀ n : ℕ, SpectralSequence.diagonalRank (G.spectralSequence.page r hr).X n =
      finrank R (L.homology n) + e n + e (n + 1)) ∧
    ∀ n < 0,
      SpectralSequence.diagonalRank (G.spectralSequence.page r hr).X n = e n + e (n + 1) := by
  obtain ⟨e, he⟩ := h.cochain.exists_diagonalRank_eq
    (CochainFiltration.finite_extend_X ComplexShape.embeddingDownNat L) r hr
  refine ⟨fun n ↦ e (-n), fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [CochainFiltration.diagonalRank_homologicalPage, he,
      (homologyExtendEquiv ComplexShape.embeddingDownNat L (n := -(n : ℤ)) rfl).finrank_eq]
    simp only [neg_add, sub_eq_add_neg]
  · have := subsingleton_extend_homology ComplexShape.embeddingDownNat L (n := -n) fun i hi ↦ by
      change -(i : ℤ) = -n at hi
      lia
    rw [CochainFiltration.diagonalRank_homologicalPage, he, finrank_zero_of_subsingleton, zero_add]
    simp only [neg_add, sub_eq_add_neg]

/-- `rk H_n(L) ≤ ∑_{p+q=n} rk E^r_{p,q}`. -/
theorem IsFiniteBetween.finrank_homology_le (n : ℕ) : finrank R (L.homology n) ≤
    SpectralSequence.diagonalRank (G.spectralSequence.page r hr).X n := by
  obtain ⟨e, he, -⟩ := h.exists_diagonalRank_eq hL r hr
  rw [he]
  lia

/-- **The Euler characteristic of a page**: for a bounded chain complex the sum of all
`(-1)^{p+q} rk E^r_{p,q}` is `∑ (-1)ⁿ rk H_n(L)`. -/
theorem IsFiniteBetween.bigradedEulerChar_page (d : ℕ) (hL' : ∀ m, d < m → Subsingleton (L.X m)) :
    SpectralSequence.bigradedEulerChar (G.spectralSequence.page r hr).X =
      ∑ᶠ n : ℕ, ((n : ℤ).negOnePow : ℤ) * finrank R (L.homology n) := by
  rw [CochainFiltration.bigradedEulerChar_homologicalPage, h.cochain.bigradedEulerChar_page
    (CochainFiltration.finite_extend_X ComplexShape.embeddingDownNat L) r hr (-d) 0]
  · refine (finsum_negOnePow_extend_homology ComplexShape.embeddingDownNat L).trans ?_
    exact finsum_congr fun n ↦ by
      rw [show ComplexShape.embeddingDownNat.f n = -(n : ℤ) from rfl, Int.negOnePow_neg]
  · intro m hm
    by_cases hm' : ∃ i : ℕ, -(i : ℤ) = m
    · obtain ⟨i, rfl⟩ := hm'
      have := hL' i (by lia)
      exact (CochainFiltration.extendEquiv ComplexShape.embeddingDownNat L (i := i)
        rfl).symm.injective.subsingleton
    · exact subsingleton_extend_X _ _ fun i hi ↦ hm' ⟨i, hi⟩

end Ranks

end ChainFiltration

end TopComb
