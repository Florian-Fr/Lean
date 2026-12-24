module

public import CombinatorialAlgebraicTopology.Chapter16.Section1

/-!
# Chapter 16, Section 2: the spectral sequence of a filtration

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.2, pp. 276–280.

Let `F` be a filtration of a cochain complex `K` with differential `∂*`, as in Section 16.1; here
`F.sub p i` is the submodule `Cⁱₚ` of `Kⁱ`. The tableaux `E_n^{*,*}`, `n ≥ 0`, with the
differentials `d_n` of bidegree `(n, 1 - n)` are the pages `F.spectralSequence.page n` of
`TopComb.CochainFiltration.spectralSequence`, whose entry at `(p, q)` is
`(F.spectralSequence.page n).X (p, q)`. The submodules `Z_n^{p,q}` and `B_n^{p,q}` are
`F.Z n p (p + q)` and `F.B n p (p + q)`; they are indexed by `p` and the total degree `d = p + q`.
The element of `E_n^{p,q}` represented by a cochain `x ∈ Z_n^{p,q}` is
`F.pageClass n hn p q d hd x`.

For a filtration `𝒞 = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ` the tableaux `E_n^{*,*}` with `n > t` are all isomorphic, since
`d_n = 0`; each of them is the stable tableau `E_∞^{*,*}`.
-/

@[expose] public section

open TopComb TopComb.CochainFiltration CategoryTheory HomologicalComplex Module Simplicial Opposite

namespace CombinatorialAlgebraicTopology

universe u v w

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

/-! ### Cocycles and coboundaries of the step `n` -/

/-- **Display (16.2)** (p. 278): `Z_n^{p,q} = C_p^{p+q} ∩ (∂*)⁻¹(C_{p+n}^{p+q+1})`. -/
theorem display_16_2 (n p q : ℤ) (x : K.X (p + q)) : x ∈ F.Z n p (p + q) ↔
    x ∈ F.sub p (p + q) ∧ K.d (p + q) (p + q + 1) x ∈ F.sub (p + n) (p + q + 1) := Iff.rfl

/-- **Display (16.3)** (p. 278): `B_n^{p,q} = C_p^{p+q} ∩ ∂*(C_{p-n}^{p+q-1})`. -/
theorem display_16_3 (n p q : ℤ) (x : K.X (p + q)) : x ∈ F.B n p (p + q) ↔
    x ∈ F.sub p (p + q) ∧ ∃ w ∈ F.sub (p - n) (p + q - 1), K.d (p + q - 1) (p + q) w = x := Iff.rfl

/-- The convention for `n = -1` (p. 278): `Z_{-1}^{p,q} = C_p^{p+q}` and
`B_{-1}^{p,q} = ∂*(C_{p+1}^{p+q-1})`. Both equalities follow from the formulas (16.2) and (16.3) for
`n = -1`. -/
theorem convention_neg_one (p q : ℤ) : F.Z (-1) p (p + q) = F.sub p (p + q) ∧
    F.B (-1) p (p + q) =
      (F.sub (p + 1) (p + q - 1)).map (K.d (p + q - 1) (p + q)).hom :=
  ⟨F.Z_of_nonpos (by lia) p _, by rw [F.B_of_nonpos (by lia), sub_neg_eq_add]⟩

/-- The submodules `Z_∞^{p,q} = Ker ∂* ∩ C_p^{p+q}` and `B_∞^{p,q} = Im ∂* ∩ C_p^{p+q}`
(p. 278). -/
theorem limit_cocycles (p q : ℤ) (x : K.X (p + q)) :
    (x ∈ F.ZInf p (p + q) ↔ x ∈ F.sub p (p + q) ∧ K.d (p + q) (p + q + 1) x = 0) ∧
      (x ∈ F.BInf p (p + q) ↔ x ∈ F.sub p (p + q) ∧ ∃ w, K.d (p + q - 1) (p + q) w = x) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The inclusions `B_{-1} ⊆ B_0 ⊆ B_1 ⊆ ⋯ ⊆ B_∞ ⊆ Z_∞ ⊆ ⋯ ⊆ Z_1 ⊆ Z_0 ⊆ Z_{-1}` (p. 278). -/
theorem inclusions (p q : ℤ) {m n : ℤ} (h : m ≤ n) :
    F.B m p (p + q) ≤ F.B n p (p + q) ∧ F.B n p (p + q) ≤ F.BInf p (p + q) ∧
      F.BInf p (p + q) ≤ F.ZInf p (p + q) ∧ F.ZInf p (p + q) ≤ F.Z n p (p + q) ∧
        F.Z n p (p + q) ≤ F.Z m p (p + q) :=
  ⟨F.B_mono h p _, F.B_le_BInf n p _, F.BInf_le_ZInf p _, F.ZInf_le_Z n p _, F.Z_anti h p _⟩

/-- **Display (16.4)** (p. 278): `∂*(Z_n^{p,q}) ⊆ Z_n^{p+n,q-n+1}`. The total degree of the right
hand side is `p + q + 1`. -/
theorem display_16_4 (n p q : ℤ) {x : K.X (p + q)} (hx : x ∈ F.Z n p (p + q)) :
    K.d (p + q) (p + q + 1) x ∈ F.Z n (p + n) (p + q + 1) :=
  d_mem_Z hx

/-- **Display (16.5)** (p. 278): `∂*(Z_{n-1}^{p+1,q-1} + B_{n-1}^{p,q})` is contained in
`Z_{n-1}^{p+n+1,q-n} + B_{n-1}^{p+n,q-n+1}`. -/
theorem display_16_5 (n p q : ℤ) {x : K.X (p + q)}
    (hx : x ∈ F.Z (n - 1) (p + 1) (p + q) ⊔ F.B (n - 1) p (p + q)) :
    K.d (p + q) (p + q + 1) x ∈
      F.Z (n - 1) (p + n + 1) (p + q + 1) ⊔ F.B (n - 1) (p + n) (p + q + 1) :=
  d_mem_W hx

/-! ### The tableaux -/

/-- **Display (16.6)** (p. 279), for `0 ≤ n < ∞`: there are isomorphisms
`Z_n^{p,q} / (Z_{n-1}^{p+1,q-1} + B_{n-1}^{p,q}) ≅ E_n^{p,q}`, where the total degree is
`d = p + q`, and under these isomorphisms the differential `d_n : E_n^{p,q} → E_n^{p+n,q-n+1}` is
induced by `∂*`. -/
theorem display_16_6 (n : ℤ) (hn : 0 ≤ n) :
    ∃ e : ∀ p q d : ℤ, p + q = d →
        ((F.Z n p d ⧸ (F.Z (n - 1) (p + 1) d ⊔ F.B (n - 1) p d).submoduleOf (F.Z n p d)) ≃ₗ[R]
          (F.spectralSequence.page n).X (p, q)),
      ∀ (p q d : ℤ) (h : p + q = d) (q' : ℤ) (h' : p + n + q' = d + 1) (x : F.Z n p d),
        (F.spectralSequence.page n).d (p, q) (p + n, q') (e p q d h (Submodule.Quotient.mk x)) =
          e (p + n) q' (d + 1) h' (Submodule.Quotient.mk ⟨K.d d (d + 1) x.1, d_mem_Z x.2⟩) :=
  ⟨fun p q d h ↦ F.pageEquiv n p q d hn h,
    fun p q d h q' h' x ↦ F.page_d_pageClass n p q d hn h x q' h'⟩

/-- **Display (16.7)** (p. 279): `E_{n+1}^{p,q}` is the cohomology of the tableau `E_n^{*,*}` with
the differential `d_n` at `(p, q)`. -/
theorem display_16_7 (n : ℤ) (hn : 0 ≤ n) (p q : ℤ) :
    Nonempty ((F.spectralSequence.page n).homology (p, q) ≃ₗ[R]
      (F.spectralSequence.page (n + 1)).X (p, q)) :=
  ⟨(F.spectralSequence.iso n (n + 1) (p, q)).toLinearEquiv⟩

/-- The differential `d_n` has the bidegree `(n, 1 - n)` (p. 277): the components of `d_n` between
other entries are zero. -/
theorem bidegree (n : ℤ) (hn : 0 ≤ n) {p q p' q' : ℤ} (h : ¬ (p + n = p' ∧ q + (1 - n) = q')) :
    (F.spectralSequence.page n).d (p, q) (p', q') = 0 :=
  (F.spectralSequence.page n).shape _ _ fun h' ↦
    h ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- **Display (16.8)** (p. 279): `E_0^{p,q} ≅ C_p^{p+q} / C_{p+1}^{p+q}`, and `d_0` is induced by
the differential `∂*`. -/
theorem display_16_8 :
    ∃ e : ∀ p q d : ℤ, p + q = d →
        ((F.sub p d ⧸ (F.sub (p + 1) d).submoduleOf (F.sub p d)) ≃ₗ[R]
          (F.spectralSequence.page 0).X (p, q)),
      ∀ (p q d : ℤ) (h : p + q = d) (x : F.sub p d),
        (F.spectralSequence.page 0).d (p, q) (p, q + 1) (e p q d h (Submodule.Quotient.mk x)) =
          e p (q + 1) (d + 1) (by lia)
            (Submodule.Quotient.mk ⟨K.d d (d + 1) x.1, F.d_mem p d (d + 1) x.2⟩) := by
  refine ⟨fun p q d h ↦ F.zerothPageEquiv h, fun p q d h x ↦ ?_⟩
  have h₀ (p d : ℤ) (y : F.sub p d) : y.1 ∈ F.Z 0 p d := (F.Z_of_nonpos le_rfl p d).symm ▸ y.2
  have key : ∀ p' (_ : p + 0 = p') (hd : p' + (q + 1) = d + 1) (y : F.sub p' (d + 1))
      (_ : y.1 = K.d d (d + 1) x.1),
      (F.spectralSequence.page 0).d (p, q) (p', q + 1)
        (F.zerothPageEquiv h (Submodule.Quotient.mk x)) =
          F.zerothPageEquiv hd (Submodule.Quotient.mk y) := by
    rintro _ rfl hd y hy
    rw [show (Submodule.Quotient.mk x : F.Gr p d) =
        Submodule.Quotient.mk ⟨(⟨x.1, h₀ p d x⟩ : F.Z 0 p d).1, x.2⟩ from rfl,
      show (Submodule.Quotient.mk y : F.Gr (p + 0) (d + 1)) =
        Submodule.Quotient.mk ⟨(⟨y.1, h₀ _ _ y⟩ : F.Z 0 (p + 0) (d + 1)).1, y.2⟩ from rfl]
    refine (congrArg _ (F.zerothPageEquiv_mk h ⟨x.1, h₀ p d x⟩)).trans ?_
    refine (F.page_d_pageClass 0 p q d le_rfl h ⟨x.1, h₀ p d x⟩ (q + 1) hd).trans ?_
    refine Eq.trans (congrArg (F.pageClass 0 le_rfl (p + 0) (q + 1) (d + 1) hd)
      (Subtype.ext hy.symm : F.zD 0 p d ⟨x.1, h₀ p d x⟩ = ⟨y.1, h₀ _ _ y⟩))
      (F.zerothPageEquiv_mk hd ⟨y.1, h₀ _ _ y⟩).symm
  exact key p (add_zero p) _ _ rfl

/-- **Display (16.9)** (p. 279): `E_1^{p,q} ≅ H^{p+q}(𝒞_p, 𝒞_{p+1})`, the cohomology of the complex
`F.grComplex p` with the terms `C_p^i / C_{p+1}^i` and the differential induced by `∂*`. -/
theorem display_16_9 (p q : ℤ) :
    (∀ i : ℤ, (F.grComplex p).X i =
      ModuleCat.of R (F.sub p i ⧸ (F.sub (p + 1) i).submoduleOf (F.sub p i))) ∧
    Nonempty ((F.spectralSequence.page 1).X (p, q) ≃ₗ[R] (F.grComplex p).homology (p + q)) :=
  ⟨fun _ ↦ rfl, ⟨F.firstPageEquiv rfl⟩⟩

/-- **Displays (16.8) and (16.9) for cell filtrations** (pp. 276 and 279): for the filtration
`𝒞ⱼ = C*(X, Xⱼ₋₁)` one has `E_0^{p,q} ≅ C^{p+q}(X_p, X_{p-1})` and
`E_1^{p,q} ≅ H^{p+q}(X_p, X_{p-1})`. Here `cellStage G p` is the subcomplex `X_{p-1}` of `X_p`. -/
theorem display_16_8_cells (M : Type w) [AddCommGroup M] [Module R M] {X : SSet.{u}}
    (G : ℤ →o X.Subcomplex) (p q : ℤ) (d : ℕ) (hd : p + q = d) :
    Nonempty (((cellFiltration R M G).spectralSequence.page 0).X (p, q) ≃ₗ[R]
      (cellCochains R M (G p : SSet.{u}) (cellStage G p)).X d) ∧
    Nonempty (((cellFiltration R M G).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (cellCochains R M (G p : SSet.{u}) (cellStage G p)).homology d) :=
  ⟨⟨cellPageZeroEquiv R M G p hd⟩, ⟨cellPageOneEquiv R M G p hd⟩⟩

variable {F}

/-- The case `t = 1` (pp. 279–280). For a filtration `𝒞 = 𝒞₀ ⊇ 𝒞₁` all differentials `d_n`, `n ≥ 2`,
are zero. The differential `d_1 : E_1^{0,q} → E_1^{1,q}` is given on representatives by the rule of
the connecting homomorphism `H^q(𝒞₀, 𝒞₁) → H^{q+1}(𝒞₁)`: the class of a cochain `x` with
`∂* x ∈ 𝒞₁` goes to the class of `∂* x`. -/
theorem two_step_filtration (h : F.IsFiniteBetween 0 1) :
    (∀ n, ∀ hn : 2 ≤ n, ∀ i j, (F.spectralSequence.page n (by lia)).d i j = 0) ∧
    ∀ (q : ℤ) (x : F.Z 1 0 q), (F.spectralSequence.page 1).d (0, q) (0 + 1, q)
      (F.pageClass 1 zero_le_one 0 q q (zero_add q) x) =
        F.pageClass 1 zero_le_one (0 + 1) q (q + 1) (by lia)
          ⟨K.d q (q + 1) x.1, d_mem_Z x.2⟩ :=
  ⟨fun n hn i j ↦ h.page_d_eq_zero n (by lia) (by lia) i j,
    fun q x ↦ F.page_d_pageClass 1 0 q q zero_le_one (zero_add q) x q (by lia)⟩

/-! ### Convergence -/

variable {t : ℤ}

/-- **Stabilization** (p. 280): for a filtration `𝒞 = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ` the entries of all tableaux
outside the columns `0 ≤ p ≤ t` are zero, and the differentials `d_n` with `n > t` are zero, so that
`E_{n+1}^{p,q} ≅ E_n^{p,q}`. The stable entries are
`E_∞^{p,q} = Z_∞^{p,q} / (Z_∞^{p+1,q-1} + B_∞^{p,q})`. -/
theorem stabilization (h : F.IsFiniteBetween 0 t) (n : ℤ) (hn : 0 ≤ n) :
    (∀ p q, p < 0 ∨ t < p → Subsingleton ((F.spectralSequence.page n).X (p, q))) ∧
    (t < n → (∀ i j, (F.spectralSequence.page n).d i j = 0) ∧
      ∀ p q d, p + q = d → Nonempty
        ((F.ZInf p d ⧸ (F.ZInf (p + 1) d ⊔ F.BInf p d).submoduleOf (F.ZInf p d)) ≃ₗ[R]
          (F.spectralSequence.page n).X (p, q))) := by
  refine ⟨fun p q hp ↦ h.subsingleton_page n hn hp q, fun hn' ↦
    ⟨h.page_d_eq_zero n hn (by lia), fun p q d hd ↦ ?_⟩⟩
  obtain ⟨e₁⟩ := h.nonempty_gradedEquiv n hn (by lia) p q d hd
  obtain ⟨e₂, -⟩ := F.exists_entryInfGradedEquiv p d
  exact ⟨e₂ ≪≫ₗ e₁.symm⟩

/-- **Display (16.10)** (p. 280): `E_∞^{p,q} ≅ F^p H^{p+q}(𝒞) / F^{p+1} H^{p+q}(𝒞)`, where
`F^p H^d(𝒞) = F.homologySub p d` is the image of `H^d(𝒞_p) → H^d(𝒞)`; the stable tableau `E_∞` is
any `E_n` with `n > t`. -/
theorem display_16_10 (h : F.IsFiniteBetween 0 t) (n : ℤ) (hn : 0 ≤ n) (hn' : t < n) (p q : ℤ) :
    F.homologySub p (p + q) = LinearMap.range (homologyMap (F.incl p) (p + q)).hom ∧
    Nonempty ((F.spectralSequence.page n).X (p, q) ≃ₗ[R] (F.homologySub p (p + q) ⧸
      (F.homologySub (p + 1) (p + q)).submoduleOf (F.homologySub p (p + q)))) :=
  ⟨rfl, h.nonempty_gradedEquiv n hn (by lia) p q _ rfl⟩

/-- **The extension problems** (p. 280): there are exact sequences
`0 → F^{p+1} H^d(𝒞) → F^p H^d(𝒞) → E_∞^{p,q} → 0` for `p + q = d`, starting with
`F^{t+1} H^d(𝒞) = 0` and ending with `F⁰ H^d(𝒞) = H^d(𝒞)`. -/
theorem extension_problem (h : F.IsFiniteBetween 0 t) (n : ℤ) (hn : 0 ≤ n) (hn' : t < n) (d : ℤ) :
    F.homologySub (t + 1) d = ⊥ ∧ F.homologySub 0 d = ⊤ ∧
    ∀ p q, p + q = d → F.homologySub (p + 1) d ≤ F.homologySub p d ∧
      ∃ π : F.homologySub p d →ₗ[R] (F.spectralSequence.page n).X (p, q),
        Function.Surjective π ∧ ∀ ξ, π ξ = 0 ↔ ξ.1 ∈ F.homologySub (p + 1) d := by
  refine ⟨h.homologySub_eq_bot (by lia) d, h.homologySub_eq_top le_rfl d, fun p q hd ↦
    ⟨F.homologySub_anti (by lia) d, ?_⟩⟩
  obtain ⟨e⟩ := h.nonempty_gradedEquiv n hn (by lia) p q d hd
  refine ⟨e.symm.toLinearMap ∘ₗ Submodule.mkQ _, e.symm.surjective.comp
    (Submodule.mkQ_surjective _), fun ξ ↦ ?_⟩
  exact (LinearEquiv.map_eq_zero_iff e.symm).trans (Submodule.Quotient.mk_eq_zero _)

/-- **Display (16.1)** (p. 277): over a field, `H^d(𝒞) ≅ ⨁_{p+q=d} E_∞^{p,q}`. For a filtration
`𝒞 = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ` only the entries with `0 ≤ p ≤ t` are different from zero, and `E_∞` is any `E_n`
with `n > t`. -/
theorem display_16_1 {k : Type*} [DivisionRing k] {K : CochainComplex (ModuleCat.{v} k) ℤ}
    {F : CochainFiltration K} {t : ℕ} (h : F.IsFiniteBetween 0 t) (n : ℤ) (hn : 0 ≤ n)
    (hn' : t < n) (d : ℤ) :
    Nonempty (K.homology d ≃ₗ[k]
      ∀ p : Fin (t + 1), (F.spectralSequence.page n).X ((p : ℤ), d - p)) := by
  have h' : F.IsFiniteBetween 0 (0 + (t : ℤ)) := by rwa [zero_add]
  obtain ⟨e⟩ := h'.exists_homology_equiv_pi n hn hn' d
  have key : ∀ a b : ℤ, a = b → Nonempty ((F.spectralSequence.page n).X (a, d - a) ≃ₗ[k]
      (F.spectralSequence.page n).X (b, d - b)) := by
    rintro a _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact ⟨e ≪≫ₗ LinearEquiv.piCongrRight fun p ↦ (key _ _ (zero_add (p : ℤ))).some⟩

end CombinatorialAlgebraicTopology
