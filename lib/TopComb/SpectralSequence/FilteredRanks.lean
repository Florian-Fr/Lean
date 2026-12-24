module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
public import TopComb.SpectralSequence.Convergence
public import TopComb.SpectralSequence.Ranks

/-!
# Ranks and Euler characteristics for a filtered cochain complex

Let `F` be a finite decreasing filtration of a cochain complex `K` of modules, `(E_r)` its spectral
sequence, from the page `E₀` on (`TopComb.CochainFiltration.spectralSequence`). It converges to the
cohomology of `K` (`TopComb.CochainFiltration.IsFiniteBetween.convergence`), so the statements of
`TopComb.SpectralSequence.Ranks` hold for it. If the terms of `K` are finitely generated over a
Noetherian ring with additive ranks, for example over a field or over `ℤ`, then for every page
`E_n`, `n ≥ 0`:

* `rk Hᵈ(K) ≤ ∑_{p+q=d} rk E_n^{p,q}`
  (`TopComb.CochainFiltration.IsFiniteBetween.finrank_homology_le`), and
  `∑_{p+q=d} rk E_n^{p,q} - ∑_{p+q=d-1} rk E_n^{p,q} - ∑_{p+q=d+1} rk E_n^{p,q}` is at most
  `rk Hᵈ(K) - rk Hᵈ⁻¹(K) - rk Hᵈ⁺¹(K)`
  (`TopComb.CochainFiltration.IsFiniteBetween.le_finrank_homology_sub`);
* the Euler characteristics of `E_n`, of the cohomology and, for a bounded complex, of `K` agree
  (`TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page`,
  `TopComb.CochainFiltration.IsFiniteBetween.bigradedEulerChar_page_eq_eulerChar`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 16.2 and 16.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module

universe v

namespace TopComb

namespace CochainFiltration

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} {F : CochainFiltration K}
  {a b : ℤ} (h : F.IsFiniteBetween a b)

include h in
theorem IsFiniteBetween.subsingleton_graded {p : ℤ} (hp : p < a ∨ b < p) (d : ℤ) :
    Subsingleton (F.homologySub p d ⧸
      (F.homologySub (p + 1) d).submoduleOf (F.homologySub p d)) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf, Submodule.comap_subtype_eq_top]
  rcases hp with hp | hp
  · rw [h.homologySub_eq_top (show p + 1 ≤ a by lia)]
    exact le_top
  · rw [h.homologySub_eq_bot hp]
    exact bot_le

include h in
theorem IsFiniteBetween.nonempty_gradedEquiv (r : ℤ) (hr : 0 ≤ r) (hr' : b - a < r) (p q d : ℤ)
    (hd : p + q = d) : Nonempty ((F.spectralSequence.page r hr).X (p, q) ≃ₗ[R]
      (F.homologySub p d ⧸ (F.homologySub (p + 1) d).submoduleOf (F.homologySub p d))) := by
  by_cases hp : p < a ∨ b < p
  · have := h.subsingleton_graded hp d
    have := h.subsingleton_page r hr hp q
    exact ⟨0, 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · exact ⟨h.gradedEquiv r hr p q d hd (by lia) (by lia)⟩

/-- **The spectral sequence of a finite filtration converges to the cohomology** of the complex. The
filtration of `Hᵈ(K)` is given by the images of the `Hᵈ(F^p)`. -/
def IsFiniteBetween.convergence :
    SpectralSequence.Convergence F.spectralSequence (fun d ↦ K.homology d) a b where
  fil := F.homologySub
  anti h := F.homologySub_anti h
  eq_top := h.homologySub_eq_top le_rfl
  eq_bot := h.homologySub_eq_bot (by lia)
  subsingleton_page r hr _ q hp := h.subsingleton_page r hr hp q
  graded r hr hr' p q d hd := (h.nonempty_gradedEquiv r hr hr' p q d hd).some

include h in
/-- If the entries `E_n^{p,q}`, `p + q = d`, of some page vanish, then `Hᵈ(K) = 0`. -/
theorem IsFiniteBetween.subsingleton_homology (n : ℤ) (hn : 0 ≤ n) (d : ℤ)
    (h₀ : ∀ p q, p + q = d → Subsingleton ((F.spectralSequence.page n hn).X (p, q))) :
    Subsingleton (K.homology d) :=
  h.convergence.subsingleton n hn d h₀

/-- If `Kᵈ` is finitely generated over a Noetherian ring, then so are the entries `E_n^{p,q}`,
`p + q = d`. -/
theorem finite_page [IsNoetherianRing R] (F : CochainFiltration K) (n : ℤ) (hn : 0 ≤ n)
    (i : ℤ × ℤ) (hK : Module.Finite R (K.X (i.1 + i.2))) :
    Module.Finite R ((F.spectralSequence.page n hn).X i) :=
  Module.Finite.of_surjective _ (F.surjective_pageClass n i.1 i.2 _ hn rfl)

/-- If `Kᵈ = 0`, then `E_n^{p,q} = 0` for `p + q = d`. -/
theorem subsingleton_page_of_subsingleton (F : CochainFiltration K) (n : ℤ) (hn : 0 ≤ n)
    (i : ℤ × ℤ) (hK : Subsingleton (K.X (i.1 + i.2))) :
    Subsingleton ((F.spectralSequence.page n hn).X i) :=
  (F.surjective_pageClass n i.1 i.2 _ hn rfl).subsingleton

include h in
/-- For a bounded complex only finitely many entries of a page have positive rank. -/
theorem IsFiniteBetween.finite_finrankSupport_page [Nontrivial R] (n : ℤ) (hn : 0 ≤ n) (c d : ℤ)
    (hK : ∀ m, m < c ∨ d < m → Subsingleton (K.X m)) :
    (GradedObject.finrankSupport (F.spectralSequence.page n hn).X).Finite := by
  refine (((Finset.Icc a b) ×ˢ (Finset.Icc c d)).finite_toSet.preimage
    (f := fun i : ℤ × ℤ ↦ (i.1, i.1 + i.2)) ?_).subset fun i hi ↦ ?_
  · rintro ⟨p, q⟩ - ⟨p', q'⟩ - e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext e₁ (by simp only at e₁ e₂; lia)
  · by_contra hi'
    refine hi ?_
    have : Subsingleton ((F.spectralSequence.page n hn).X i) := by
      by_cases hp : i.1 < a ∨ b < i.1
      · exact h.subsingleton_page n hn hp i.2
      · refine F.subsingleton_page_of_subsingleton n hn i (hK _ ?_)
        by_contra hc
        refine hi' ?_
        simp only [Set.mem_preimage, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
        lia
    exact finrank_zero_of_subsingleton

section Ranks

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{v} R]
  (hK : ∀ m, Module.Finite R (K.X m)) (n : ℤ) (hn : 0 ≤ n)

include h hK

/-- **The ranks of a page and of the cohomology**: there are numbers `e_d ≥ 0` with
`∑_{p+q=d} rk E_n^{p,q} = rk Hᵈ(K) + e_d + e_{d-1}` for all `d`. -/
theorem IsFiniteBetween.exists_diagonalRank_eq : ∃ e : ℤ → ℕ, ∀ d,
    SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X d =
      finrank R (K.homology d) + e d + e (d - 1) :=
  h.convergence.exists_diagonalRank_eq n hn fun i ↦ F.finite_page n hn i (hK _)

/-- `rk Hᵈ(K) ≤ ∑_{p+q=d} rk E_n^{p,q}`. -/
theorem IsFiniteBetween.finrank_homology_le (d : ℤ) : finrank R (K.homology d) ≤
    SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X d :=
  h.convergence.finrank_le n hn (fun i ↦ F.finite_page n hn i (hK _)) d

/-- The number `rk Hᵈ(K) - rk Hᵈ⁻¹(K) - rk Hᵈ⁺¹(K)` is at least the corresponding expression for the
sums of the ranks of the entries of the page `E_n` over the diagonals `d`, `d - 1` and `d + 1`. -/
theorem IsFiniteBetween.le_finrank_homology_sub (d : ℤ) :
    (SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X d : ℤ) -
        SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X (d - 1) -
          SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X (d + 1) ≤
      (finrank R (K.homology d) : ℤ) - finrank R (K.homology (d - 1)) -
        finrank R (K.homology (d + 1)) :=
  h.convergence.le_finrank_sub n hn (fun i ↦ F.finite_page n hn i (hK _)) d

/-- The limit page: `rk Hᵈ(K) = ∑_{p+q=d} rk E_r^{p,q}` for a filtration `K = F^a ⊇ ⋯ ⊇ F^{b+1} = 0`
and `r > b - a`. -/
theorem IsFiniteBetween.finrank_homology_eq (hr : b - a < n) (d : ℤ) : finrank R (K.homology d) =
    SpectralSequence.diagonalRank (F.spectralSequence.page n hn).X d :=
  h.convergence.finrank_eq_diagonalRank n hn (fun i ↦ F.finite_page n hn i (hK _)) n le_rfl hr d

/-- **The Euler characteristic of a page**: for a bounded complex the sum of all
`(-1)^{p+q} rk E_n^{p,q}` is the Euler characteristic of the cohomology of `K`. -/
theorem IsFiniteBetween.bigradedEulerChar_page (c d : ℤ)
    (hK' : ∀ m, m < c ∨ d < m → Subsingleton (K.X m)) :
    SpectralSequence.bigradedEulerChar (F.spectralSequence.page n hn).X = K.homologyEulerChar :=
  h.convergence.bigradedEulerChar_eq n hn (fun i ↦ F.finite_page n hn i (hK _))
    (h.finite_finrankSupport_page n hn c d hK')

/-- **The Euler characteristic of a page and of the complex**: for a bounded complex the sum of all
`(-1)^{p+q} rk E_n^{p,q}` is the Euler characteristic `∑ (-1)ᵈ rk Kᵈ`. -/
theorem IsFiniteBetween.bigradedEulerChar_page_eq_eulerChar (c d : ℤ)
    (hK' : ∀ m, m < c ∨ d < m → Subsingleton (K.X m)) :
    SpectralSequence.bigradedEulerChar (F.spectralSequence.page n hn).X = K.eulerChar := by
  have : K.IsStrictlyGE c := (CochainComplex.isStrictlyGE_iff _ _).2 fun m hm ↦
    have := hK' m (Or.inl hm)
    ModuleCat.isZero_of_subsingleton _
  have : K.IsStrictlyLE d := (CochainComplex.isStrictlyLE_iff _ _).2 fun m hm ↦
    have := hK' m (Or.inr hm)
    ModuleCat.isZero_of_subsingleton _
  rw [h.bigradedEulerChar_page hK n hn c d hK',
    CochainComplex.eulerChar_eq_homologyEulerChar K hK c d]

end Ranks

end CochainFiltration

end TopComb
