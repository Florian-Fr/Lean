module

public import TopComb.SpectralSequence.Pages
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

/-!
# The first page, the limit page and the cohomology of a filtered cochain complex

Let `F` be a decreasing filtration of a cochain complex `K` of modules
(`TopComb.CochainFiltration`), with the spectral sequence of `TopComb.SpectralSequence.Pages`.

* `TopComb.CochainFiltration.firstPageEquivOfSurjective`: for a surjective map of complexes
  `g : F^p → Q` with kernel `F^{p+1}`, `E₁^{p,q} ≅ H^{p+q}(Q)`; in particular
  `E₁^{p,q} ≅ H^{p+q}(F^p/F^{p+1})` (`TopComb.CochainFiltration.firstPageEquiv`).
* `TopComb.CochainFiltration.IsFiniteBetween.subsingleton_page`: for
  `K = F^a ⊇ ⋯ ⊇ F^{b+1} = 0` the entries `E_r^{p,q}` vanish for `p < a` and for `p > b`, and
  `d_r = 0` for `r > b - a`
  (`TopComb.CochainFiltration.IsFiniteBetween.page_d_eq_zero`).
* `TopComb.CochainFiltration.homologySub`: the filtration of `Hⁿ(K)` by the images `F^p Hⁿ` of
  `Hⁿ(F^p)`.
* `TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv`: for `r > b - a` there are isomorphisms
  `E_r^{p,q} ≅ F^p H^{p+q} / F^{p+1} H^{p+q}`, where the element represented by a cocycle `x ∈ F^p`
  goes to the class of `x`, and
  `TopComb.CochainFiltration.IsFiniteBetween.entryInfEquiv`: `E_r^{p,q}` is
  `E_∞^{p,q} = Z_∞^{p,q} / (Z_∞^{p+1,q-1} + B_∞^{p,q})`.
* `TopComb.CochainFiltration.IsFiniteBetween.exists_homology_equiv_pi`: over a division ring
  `Hⁿ(K)` is isomorphic to the direct sum of the entries `E_r^{p,n-p}`, `r > b - a`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

namespace CochainFiltration

section Ring

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} (F : CochainFiltration K)

/-! ### The first page -/

section FirstPage

variable {F} {p q n : ℤ} {Q : CochainComplex (ModuleCat.{v} R) ℤ} (g : F.piece p ⟶ Q)
  (hs : ∀ n, Function.Surjective (g.f n)) (hk : ∀ n (x : F.sub p n), g.f n x = 0 ↔
    x.1 ∈ F.sub (p + 1) n)

include hk in
theorem d_comp_inclusion_eq_zero (n : ℤ) (x : F.Z 1 p n) : Q.d n (n + 1)
    (((g.f n).hom ∘ₗ Submodule.inclusion (F.Z_le_sub 1 p n)) x) = 0 :=
  (ConcreteCategory.congr_hom (g.comm n (n + 1)) (Submodule.inclusion (F.Z_le_sub 1 p n) x)).trans
    ((hk (n + 1) _).2 x.2.2)

include hs in
theorem exists_firstPageEquiv (hn : p + q = n) :
    ∃ e : (F.spectralSequence.page 1).X (p, q) ≃ₗ[R] Q.homology n, ∀ x,
      e (F.pageClass 1 zero_le_one p q n hn x) = Q.moduleCatHomologyClass (by simp)
        ((g.f n).hom ∘ₗ Submodule.inclusion (F.Z_le_sub 1 p n))
          (d_comp_inclusion_eq_zero g hk n) x := by
  refine exists_linearEquiv_of_ker_eq _ _ (F.surjective_pageClass 1 p q n zero_le_one hn) ?_
    fun x ↦ (F.pageClass_eq_zero_iff 1 p q n zero_le_one hn x).trans ?_
  · refine Q.moduleCatHomologyClass_surjective _ _ _ fun ξ hξ ↦ ?_
    obtain ⟨x, rfl⟩ := hs n ξ
    have h := (ConcreteCategory.congr_hom (g.comm n (n + 1)) x).symm.trans hξ
    exact ⟨⟨x.1, x.2, (hk (n + 1) _).1 h⟩, rfl⟩
  · rw [Q.moduleCatHomologyClass_eq_zero_iff _ _ _ (p := n - 1) (by simp), mem_W_iff x.2,
      sub_add_cancel, (hs (n - 1)).exists]
    have hd (w : F.sub p (n - 1)) : Q.d (n - 1) n (g.f (n - 1) w) =
        g.f n ⟨K.d (n - 1) n w.1, F.d_mem p _ _ w.2⟩ :=
      ConcreteCategory.congr_hom (g.comm (n - 1) n) w
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨⟨w, hw⟩, (hd _).trans (Eq.symm (sub_eq_zero.1 ?_))⟩
      exact ((g.f n).hom.map_sub ⟨x.1, x.2.1⟩ ⟨_, _⟩).symm.trans ((hk n _).2 h)
    · rintro ⟨w, h⟩
      refine ⟨w.1, w.2, (hk n (⟨x.1, x.2.1⟩ - ⟨K.d (n - 1) n w.1, F.d_mem p _ _ w.2⟩)).1 ?_⟩
      exact ((g.f n).hom.map_sub _ _).trans (sub_eq_zero.2 ((hd w).symm.trans h).symm)

/-- **The first page**: for a surjective map of complexes `g : F^p → Q` with kernel `F^{p+1}` there
is an isomorphism `E₁^{p,q} ≅ H^{p+q}(Q)`. -/
def firstPageEquivOfSurjective (hn : p + q = n) :
    (F.spectralSequence.page 1).X (p, q) ≃ₗ[R] Q.homology n :=
  (exists_firstPageEquiv g hs hk hn).choose

/-- The isomorphism of `TopComb.CochainFiltration.firstPageEquivOfSurjective` maps the element
represented by a cochain `x ∈ F^p` with `d x ∈ F^{p+1}` to the class of `g x`. -/
theorem firstPageEquivOfSurjective_pageClass (hn : p + q = n) (x : F.Z 1 p n) :
    firstPageEquivOfSurjective g hs hk hn (F.pageClass 1 zero_le_one p q n hn x) =
      Q.moduleCatHomologyClass (by simp) ((g.f n).hom ∘ₗ Submodule.inclusion (F.Z_le_sub 1 p n))
        (d_comp_inclusion_eq_zero g hk n) x :=
  (exists_firstPageEquiv g hs hk hn).choose_spec x

variable (F) in
/-- **The first page** `E₁^{p,q} ≅ H^{p+q}(F^p/F^{p+1})`. -/
def firstPageEquiv (hn : p + q = n) :
    (F.spectralSequence.page 1).X (p, q) ≃ₗ[R] (F.grComplex p).homology n :=
  firstPageEquivOfSurjective (F.grπ p) (fun _ ↦ Submodule.mkQ_surjective _)
    (fun _ x ↦ gr_mk_eq_zero_iff x) hn

end FirstPage

section ZerothPage

variable {p q n : ℤ}

/-- **The page `E₀`**: `E₀^{p,q} ≅ F^p K^{p+q} / F^{p+1} K^{p+q}`. -/
def zerothPageEquiv (hn : p + q = n) :
    F.Gr p n ≃ₗ[R] (F.spectralSequence.page 0).X (p, q) :=
  (LinearEquiv.ofBijective (Submodule.liftQ _ (F.zeroEntry hn) fun x hx ↦ by
    subst hn; exact (gr_mk_eq_zero_iff x).2 hx) (by
      subst hn
      constructor
      · rw [← LinearMap.ker_eq_bot]
        exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦ (gr_mk_eq_zero_iff x).1 hx
      · intro η
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ η
        exact ⟨Submodule.Quotient.mk x, rfl⟩)).trans
    (HomologicalComplex.eval _ _ (p, q) |>.mapIso F.pageZeroIso.symm).toLinearEquiv

/-- `TopComb.CochainFiltration.zerothPageEquiv` on representatives. -/
theorem zerothPageEquiv_mk (hn : p + q = n) (x : F.Z 0 p n) :
    F.zerothPageEquiv hn (Submodule.Quotient.mk ⟨x.1, x.2.1⟩) =
      F.pageClass 0 le_rfl p q n hn x := by
  refine F.injective_pageZeroIso (p, q) ?_
  rw [pageZeroIso_hom_pageClass]
  exact ConcreteCategory.congr_hom (congrArg (fun u ↦ u.f (p, q)) F.pageZeroIso.inv_hom_id) _

end ZerothPage

/-! ### Vanishing -/

/-- If `F^p Kⁿ = F^{p+1} Kⁿ`, then `E_r^{p,q} = 0` for `p + q = n` and all `r ≥ 0`. -/
theorem subsingleton_page {p n : ℤ} (h : F.sub p n ≤ F.sub (p + 1) n) (r : ℤ) (hr : 0 ≤ r)
    (q : ℤ) (hn : p + q = n) : Subsingleton ((F.spectralSequence.page r hr).X (p, q)) := by
  refine subsingleton_of_forall_eq 0 fun η ↦ ?_
  obtain ⟨x, rfl⟩ := F.surjective_pageClass r p q n hr hn η
  exact (F.pageClass_eq_zero_iff r p q n hr hn x).2 ((mem_W_iff x.2).2
    ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact h x.2.1⟩)

variable {F}

theorem IsFiniteBetween.subsingleton_page {a b : ℤ} (h : F.IsFiniteBetween a b) (r : ℤ)
    (hr : 0 ≤ r) {p : ℤ} (hp : p < a ∨ b < p) (q : ℤ) :
    Subsingleton ((F.spectralSequence.page r hr).X (p, q)) :=
  F.subsingleton_page (by
    rcases hp with hp | hp
    · rw [h.eq_top (show p + 1 ≤ a by lia)]
      exact le_top
    · rw [h.eq_bot hp]
      exact bot_le) r hr q rfl

/-- The differentials `d_r`, `r > b - a`, of a filtration `K = F^a ⊇ ⋯ ⊇ F^{b+1} = 0` are
zero. -/
theorem IsFiniteBetween.page_d_eq_zero {a b : ℤ} (h : F.IsFiniteBetween a b) (r : ℤ)
    (hr : 0 ≤ r) (hrt : b - a < r) (i j : ℤ × ℤ) : (F.spectralSequence.page r hr).d i j = 0 := by
  by_cases hij : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
  · have h₁ : i.1 + r = j.1 := congrArg Prod.fst hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    rcases lt_or_ge i.1 a with hi | hi
    · have := h.subsingleton_page r hr (Or.inl hi) i.2
      rw [show x = 0 from Subsingleton.elim (α := (F.spectralSequence.page r hr).X (i.1, i.2)) _ _,
        map_zero, map_zero]
    · have := h.subsingleton_page r hr (p := j.1) (Or.inr (by lia)) j.2
      exact Subsingleton.elim (α := (F.spectralSequence.page r hr).X (j.1, j.2)) _ _
  · exact HomologicalComplex.shape _ _ _ hij

/-! ### The filtration of the cohomology -/

variable (F)

/-- The submodule `F^p Hⁿ(K)` of `Hⁿ(K)`: the image of `Hⁿ(F^p)`. -/
def homologySub (p n : ℤ) : Submodule R (K.homology n) :=
  LinearMap.range (homologyMap (F.incl p) n).hom

/-- The class in `Hⁿ(K)` of a cocycle in `F^p`. -/
def cocycleClass (p n : ℤ) : F.ZInf p n →ₗ[R] K.homology n :=
  K.moduleCatHomologyClass (m := n + 1) (by simp) (F.ZInf p n).subtype fun z ↦ z.2.2

/-- The class of a cocycle does not depend on the step of the filtration. -/
theorem cocycleClass_eq_iff {p p' n : ℤ} (x : F.ZInf p n) (y : F.ZInf p' n) :
    F.cocycleClass p n x = F.cocycleClass p' n y ↔ ∃ w, K.d (n - 1) n w = x.1 - y.1 := by
  have key {p : ℤ} (x : F.ZInf p n) : F.cocycleClass p n x =
      K.moduleCatHomologyClass (m := n + 1) (by simp) (LinearMap.ker (K.d n (n + 1)).hom).subtype
        (fun z ↦ z.2) ⟨x.1, x.2.2⟩ := by
    refine Eq.trans ?_ ((homologyMap_moduleCatHomologyClass (K := K) (m := n + 1) (by simp)
      (F.ZInf p n).subtype (fun z ↦ z.2.2) (𝟙 K)
      (LinearMap.ker (K.d n (n + 1)).hom).subtype (fun z ↦ z.2)
        (Submodule.inclusion inf_le_right) (fun _ ↦ rfl) x))
    rw [homologyMap_id]
    rfl
  rw [key, key, ← sub_eq_zero, ← map_sub]
  exact K.moduleCatHomologyClass_eq_zero_iff _ _ _ (by simp) _

theorem cocycleClass_eq_zero_iff {p n : ℤ} (x : F.ZInf p n) :
    F.cocycleClass p n x = 0 ↔ ∃ w, K.d (n - 1) n w = x.1 :=
  K.moduleCatHomologyClass_eq_zero_iff _ _ _ (by simp) x

theorem range_cocycleClass (p n : ℤ) :
    LinearMap.range (F.cocycleClass p n) = F.homologySub p n := by
  have key (z : F.ZInf p n) : homologyMap (F.incl p) n
      ((F.piece p).moduleCatHomologyClass (m := n + 1) (by simp)
        (Submodule.inclusion inf_le_left : F.ZInf p n →ₗ[R] F.sub p n)
        (fun z ↦ Subtype.ext z.2.2) z) = F.cocycleClass p n z :=
    homologyMap_moduleCatHomologyClass (K := F.piece p) _
      (Submodule.inclusion inf_le_left : F.ZInf p n →ₗ[R] F.sub p n) _ (F.incl p) _ _
        LinearMap.id (fun _ ↦ rfl) z
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, key z⟩
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨z, rfl⟩ := (F.piece p).moduleCatHomologyClass_surjective (m := n + 1) (n := n) (by simp)
      (Submodule.inclusion inf_le_left : F.ZInf p n →ₗ[R] F.sub p n)
      (fun z ↦ Subtype.ext z.2.2) (fun x hx ↦ ⟨⟨x.1, x.2, congrArg Subtype.val hx⟩, rfl⟩) ξ
    exact ⟨z, (key z).symm⟩

theorem mem_homologySub_iff {p n : ℤ} {ξ : K.homology n} :
    ξ ∈ F.homologySub p n ↔ ∃ x, F.cocycleClass p n x = ξ := by
  rw [← range_cocycleClass]
  rfl

theorem cocycleClass_mem (p n : ℤ) (x : F.ZInf p n) :
    F.cocycleClass p n x ∈ F.homologySub p n := F.mem_homologySub_iff.2 ⟨x, rfl⟩

theorem homologySub_anti {p p' : ℤ} (h : p ≤ p') (n : ℤ) :
    F.homologySub p' n ≤ F.homologySub p n := by
  intro ξ hξ
  obtain ⟨x, rfl⟩ := F.mem_homologySub_iff.1 hξ
  exact F.mem_homologySub_iff.2 ⟨⟨x.1, F.anti h n x.2.1, x.2.2⟩,
    (F.cocycleClass_eq_iff _ _).2 ⟨0, by rw [map_zero, sub_self]⟩⟩

variable {F} {a b : ℤ} (h : F.IsFiniteBetween a b)

include h

theorem IsFiniteBetween.homologySub_eq_top {p : ℤ} (hp : p ≤ a) (n : ℤ) :
    F.homologySub p n = ⊤ := by
  refine eq_top_iff.2 fun ξ _ ↦ F.mem_homologySub_iff.2 ?_
  exact K.moduleCatHomologyClass_surjective _ _ _
    (fun x hx ↦ ⟨⟨x, h.eq_top hp n ▸ Submodule.mem_top, hx⟩, rfl⟩) ξ

theorem IsFiniteBetween.homologySub_eq_bot {p : ℤ} (hp : b < p) (n : ℤ) :
    F.homologySub p n = ⊥ := by
  refine eq_bot_iff.2 fun ξ hξ ↦ ?_
  obtain ⟨x, rfl⟩ := F.mem_homologySub_iff.1 hξ
  have hx : x.1 = 0 := (Submodule.mem_bot R).1 (h.eq_bot hp n ▸ x.2.1)
  rw [show x = 0 from Subtype.ext hx, map_zero]
  exact zero_mem _

/-! ### The limit page -/

theorem IsFiniteBetween.Z_eq_ZInf {r p : ℤ} (hr : b < p + r) (n : ℤ) :
    F.Z r p n = F.ZInf p n :=
  le_antisymm (fun _ hx ↦ ⟨hx.1, (Submodule.mem_bot R).1 (h.eq_bot hr (n + 1) ▸ hx.2)⟩)
    (F.ZInf_le_Z r p n)

theorem IsFiniteBetween.B_eq_BInf {r p : ℤ} (hr : p ≤ a + r) (n : ℤ) : F.B r p n = F.BInf p n :=
  le_antisymm (F.B_le_BInf r p n) fun _ ⟨hx, w, hw⟩ ↦
    ⟨hx, w, h.eq_top (show p - r ≤ a by lia) (n - 1) ▸ Submodule.mem_top, hw⟩

theorem IsFiniteBetween.W_eq {r p : ℤ} (hr : b < p + r) (hr' : p < a + r) (n : ℤ) :
    F.W r p n = F.ZInf (p + 1) n ⊔ F.BInf p n := by
  rw [W, h.Z_eq_ZInf (show b < p + 1 + (r - 1) by lia), h.B_eq_BInf (show p ≤ a + (r - 1) by lia)]

variable (r : ℤ) (hr : 0 ≤ r) (p q n : ℤ) (hn : p + q = n) (hr₁ : b < p + r)
  (hr₂ : p < a + r)

include hr₁ hr₂ in
theorem IsFiniteBetween.exists_entryInfEquiv :
    ∃ e : F.EntryInf p n ≃ₗ[R] (F.spectralSequence.page r hr).X (p, q),
      ∀ x : F.ZInf p n, e (Submodule.Quotient.mk x) =
        F.pageClass r hr p q n hn ⟨x.1, F.ZInf_le_Z r p n x.2⟩ := by
  refine exists_linearEquiv_of_ker_eq (Submodule.mkQ _)
    (F.pageClass r hr p q n hn ∘ₗ Submodule.inclusion (F.ZInf_le_Z r p n))
      (Submodule.mkQ_surjective _) ?_ fun x ↦ ?_
  · refine (F.surjective_pageClass r p q n hr hn).comp fun x ↦ ?_
    exact ⟨⟨x.1, h.Z_eq_ZInf hr₁ n ▸ x.2⟩, rfl⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans
      (Iff.trans ?_ (F.pageClass_eq_zero_iff r p q n hr hn _).symm)
    rw [h.W_eq hr₁ hr₂]
    rfl

/-- **The limit page by elements**: for `r > b - a`, more precisely for `b < p + r` and
`p < a + r`, the entry `E_r^{p,q}` is `E_∞^{p,q} = Z_∞^{p,q} / (Z_∞^{p+1,q-1} + B_∞^{p,q})`. -/
def IsFiniteBetween.entryInfEquiv :
    F.EntryInf p n ≃ₗ[R] (F.spectralSequence.page r hr).X (p, q) :=
  (h.exists_entryInfEquiv r hr p q n hn hr₁ hr₂).choose

theorem IsFiniteBetween.entryInfEquiv_mk (x : F.ZInf p n) :
    h.entryInfEquiv r hr p q n hn hr₁ hr₂ (Submodule.Quotient.mk x) =
      F.pageClass r hr p q n hn ⟨x.1, F.ZInf_le_Z r p n x.2⟩ :=
  (h.exists_entryInfEquiv r hr p q n hn hr₁ hr₂).choose_spec x

omit h in
variable (F) in
theorem exists_entryInfGradedEquiv (p n : ℤ) :
    ∃ e : F.EntryInf p n ≃ₗ[R]
        (F.homologySub p n ⧸ (F.homologySub (p + 1) n).submoduleOf (F.homologySub p n)),
      ∀ x : F.ZInf p n, e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨F.cocycleClass p n x, F.cocycleClass_mem p n x⟩ := by
  refine exists_linearEquiv_of_ker_eq (Submodule.mkQ _)
    (Submodule.mkQ _ ∘ₗ (F.cocycleClass p n).codRestrict _ (F.cocycleClass_mem p n))
      (Submodule.mkQ_surjective _) ((Submodule.mkQ_surjective _).comp ?_) fun x ↦ ?_
  · rintro ⟨ξ, hξ⟩
    obtain ⟨x, rfl⟩ := F.mem_homologySub_iff.1 hξ
    exact ⟨x, rfl⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans
      (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
    change x.1 ∈ F.ZInf (p + 1) n ⊔ F.BInf p n ↔ F.cocycleClass p n x ∈ F.homologySub (p + 1) n
    rw [mem_homologySub_iff]
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hx
      refine ⟨⟨y, hy⟩, (F.cocycleClass_eq_iff _ _).2 ?_⟩
      obtain ⟨w, hw⟩ := hz.2
      refine ⟨-w, ?_⟩
      rw [map_neg]
      refine (congrArg Neg.neg hw).trans ?_
      change -z = y - x.1
      rw [← e]
      abel
    · rintro ⟨y, hy⟩
      obtain ⟨w, hw⟩ := (F.cocycleClass_eq_iff _ _).1 hy.symm
      refine Submodule.mem_sup.2 ⟨y.1, y.2, x.1 - y.1, ⟨?_, w, hw⟩, add_sub_cancel _ _⟩
      exact sub_mem x.2.1 (F.anti (by lia) n y.2.1)

/-- **Convergence**: for `r > b - a`, more precisely for `b < p + r` and `p < a + r`, the entry
`E_r^{p,q}` is isomorphic to the graded piece `F^p H^{p+q} / F^{p+1} H^{p+q}` of the filtration of
the cohomology of `K` by the images of the cohomology of the `F^p`. -/
def IsFiniteBetween.gradedEquiv : (F.spectralSequence.page r hr).X (p, q) ≃ₗ[R]
    (F.homologySub p n ⧸ (F.homologySub (p + 1) n).submoduleOf (F.homologySub p n)) :=
  (h.entryInfEquiv r hr p q n hn hr₁ hr₂).symm ≪≫ₗ (F.exists_entryInfGradedEquiv p n).choose

/-- The isomorphism `TopComb.CochainFiltration.IsFiniteBetween.gradedEquiv` maps the element
represented by a cocycle `x ∈ F^p` to the class of `x`. -/
theorem IsFiniteBetween.gradedEquiv_pageClass (x : F.ZInf p n) :
    h.gradedEquiv r hr p q n hn hr₁ hr₂
        (F.pageClass r hr p q n hn ⟨x.1, F.ZInf_le_Z r p n x.2⟩) =
      Submodule.Quotient.mk ⟨F.cocycleClass p n x, F.cocycleClass_mem p n x⟩ := by
  rw [← h.entryInfEquiv_mk r hr p q n hn hr₁ hr₂, gradedEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact (F.exists_entryInfGradedEquiv p n).choose_spec x

include hr₁ hr₂ in
/-- The element of `E_r^{p,q}`, `r > b - a`, represented by a cocycle `x ∈ F^p` is zero if and
only if the class of `x` lies in `F^{p+1} H^{p+q}(K)`. -/
theorem IsFiniteBetween.pageClass_eq_zero_iff_cocycleClass_mem (x : F.ZInf p n) :
    F.pageClass r hr p q n hn ⟨x.1, F.ZInf_le_Z r p n x.2⟩ = 0 ↔
      F.cocycleClass p n x ∈ F.homologySub (p + 1) n := by
  rw [← (h.gradedEquiv r hr p q n hn hr₁ hr₂).map_eq_zero_iff, h.gradedEquiv_pageClass,
    Submodule.Quotient.mk_eq_zero]
  rfl

end Ring

/-! ### Coefficients in a division ring -/

/-- Splitting off the last component of a finite product of modules. -/
def initLastLinearEquiv (k : Type*) [Semiring k] {j : ℕ} (M : Fin (j + 1) → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] :
    (∀ i, M i) ≃ₗ[k] M (Fin.last j) × ∀ i : Fin j, M i.castSucc where
  toFun f := (f (Fin.last j), fun i ↦ f i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := Fin.snocEquiv M
  left_inv := (Fin.snocEquiv M).right_inv
  right_inv := (Fin.snocEquiv M).left_inv

/-- Over a division ring, a module `V` with a decreasing sequence of submodules
`V = V₀ ⊇ V₁ ⊇ ⋯ ⊇ V_{t+1} = 0` is isomorphic to the direct sum of the quotients
`V_p / V_{p+1}`. -/
theorem exists_equiv_pi_quotient {k : Type*} [DivisionRing k] {M : Type*} [AddCommGroup M]
    [Module k M] (V : ℕ → Submodule k M) (hV : Antitone V) (m : ℕ) (h₀ : V 0 = ⊤) (hm : V m = ⊥) :
    Nonempty (M ≃ₗ[k] ∀ p : Fin m, V p ⧸ (V (p + 1)).submoduleOf (V p)) := by
  suffices h : ∀ j, j ≤ m → Nonempty (M ≃ₗ[k]
      (∀ p : Fin j, V p ⧸ (V (p + 1)).submoduleOf (V p)) × V j) by
    obtain ⟨e⟩ := h m le_rfl
    have : Subsingleton (V m) := by rw [hm]; infer_instance
    have : Unique (V m) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨e ≪≫ₗ (LinearEquiv.prodUnique : (_ × V m) ≃ₗ[k] _)⟩
  intro j
  induction j with
  | zero => exact fun _ ↦ ⟨(LinearEquiv.ofTop _ h₀).symm ≪≫ₗ
      (LinearEquiv.uniqueProd (R := k) (M := V 0)
        (M₂ := ∀ p : Fin 0, V p ⧸ (V (p + 1)).submoduleOf (V p))).symm⟩
  | succ j ih =>
    intro hj
    obtain ⟨e⟩ := ih (by lia)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((V (j + 1)).submoduleOf (V j))
    let e₁ : V j ≃ₗ[k] (V j ⧸ (V (j + 1)).submoduleOf (V j)) × V (j + 1) :=
      (Submodule.prodEquivOfIsCompl _ _ hC.symm).symm ≪≫ₗ
        ((Submodule.quotientEquivOfIsCompl _ _ hC).symm.prodCongr
          (Submodule.submoduleOfEquivOfLe (hV (Nat.le_succ j))))
    let e₂ : ((∀ p : Fin j, V p ⧸ (V (p + 1)).submoduleOf (V p)) ×
        (V j ⧸ (V (j + 1)).submoduleOf (V j))) ≃ₗ[k]
          ∀ p : Fin (j + 1), V p ⧸ (V (p + 1)).submoduleOf (V p) :=
      LinearEquiv.prodComm _ _ _ ≪≫ₗ
        (initLastLinearEquiv k fun p : Fin (j + 1) ↦ V p ⧸ (V (p + 1)).submoduleOf (V p)).symm
    exact ⟨e ≪≫ₗ (LinearEquiv.refl _ _).prodCongr e₁ ≪≫ₗ
      (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ e₂.prodCongr (LinearEquiv.refl _ _)⟩

/-- **The cohomology over a division ring**: for a filtration `K = F^a ⊇ ⋯ ⊇ F^{a+t+1} = 0`
and `r > t`, `Hⁿ(K)` is isomorphic to the direct sum of the entries `E_r^{p,q}` with `p + q = n`,
`a ≤ p ≤ a + t`. -/
theorem IsFiniteBetween.exists_homology_equiv_pi {k : Type*} [DivisionRing k]
    {K : CochainComplex (ModuleCat.{v} k) ℤ} {F : CochainFiltration K} {a : ℤ}
    {t : ℕ} (h : F.IsFiniteBetween a (a + t)) (r : ℤ) (hr : 0 ≤ r) (hrt : t < r) (n : ℤ) :
    Nonempty (K.homology n ≃ₗ[k]
      ∀ p : Fin (t + 1), (F.spectralSequence.page r hr).X (a + p, n - (a + p))) := by
  obtain ⟨e⟩ := exists_equiv_pi_quotient (fun p : ℕ ↦ F.homologySub (a + p) n)
    (fun _ _ h ↦ F.homologySub_anti (by lia) n) (t + 1)
      (h.homologySub_eq_top (by simp) n)
    (h.homologySub_eq_bot (by push_cast; lia) n)
  refine ⟨e ≪≫ₗ LinearEquiv.piCongrRight fun p ↦ ?_⟩
  have h' := (h.gradedEquiv r hr (a + p) (n - (a + p)) n (by lia) (by lia) (by lia)).symm
  rwa [add_assoc] at h'

end CochainFiltration

end TopComb
