module

public import Mathlib.Algebra.Module.Projective
public import TopComb.SpectralSequence.Convergence
public import TopComb.SpectralSequence.Ranks

/-!
# Diagonals of the second page with at most two entries

Let `F` be a finite decreasing filtration of a cochain complex `K` of modules, with the spectral
sequence `E_r^{p,q}` of `TopComb.SpectralSequence.Pages`.

* `TopComb.CochainFiltration.nonempty_page_equiv`: if the entries of `E₂` that are sources or
  targets of differentials to or from `E₂^{p,q}` are zero, then `E_r^{p,q} ≅ E₂^{p,q}` for `r ≥ 2`.
* `TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_of_subsingleton`: the filtration of
  `Hⁿ(K)` is constant between two steps if the entries of `E₂` between them on the diagonal
  `p + q = n` are zero.
* `TopComb.CochainFiltration.IsFiniteBetween.nonempty_homology_equiv_prod`: if only two entries on
  the diagonal are different from zero, no differentials go to them or start from them, and the
  entry in the smaller column is projective, then `Hⁿ(K)` is the product of the two entries.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

/-- If the terms before and after the term with the index `j` are zero, then the homology at `j` is
isomorphic to this term. -/
theorem nonempty_homology_equiv_of_subsingleton {R : Type*} [Ring R] {κ : Type*}
    {c : ComplexShape κ} (A : HomologicalComplex (ModuleCat.{v} R) c) (j : κ)
    (h₁ : c.Rel (c.prev j) j → Subsingleton (A.X (c.prev j)))
    (h₂ : c.Rel j (c.next j) → Subsingleton (A.X (c.next j))) :
    Nonempty (A.homology j ≃ₗ[R] A.X j) := by
  have hf : (A.sc j).f = 0 := by
    change A.d (c.prev j) j = 0
    by_cases h : c.Rel (c.prev j) j
    · have := h₁ h
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
    · exact A.shape _ _ h
  have hg : (A.sc j).g = 0 := by
    change A.d j (c.next j) = 0
    by_cases h : c.Rel j (c.next j)
    · have := h₂ h
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
    · exact A.shape _ _ h
  exact ⟨(ShortComplex.HomologyData.ofZeros (A.sc j) hf hg).left.homologyIso.toLinearEquiv⟩

namespace CochainFiltration

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ} {F : CochainFiltration K}

/-- **Entries without differentials**: if `E₂^{p-s,q+s-1} = 0` and `E₂^{p+s,q-s+1} = 0` for all
`s ≥ 2`, then `E_r^{p,q} ≅ E₂^{p,q}` for all `r ≥ 2`. -/
theorem nonempty_page_equiv {p q : ℤ}
    (h₁ : ∀ s : ℤ, 2 ≤ s →
      Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p - s, q + s - 1)))
    (h₂ : ∀ s : ℤ, 2 ≤ s →
      Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p + s, q - s + 1)))
    (r : ℤ) (hr : 2 ≤ r) :
    Nonempty ((F.spectralSequence.page r (zero_le_two.trans hr)).X (p, q) ≃ₗ[R]
      (F.spectralSequence.page 2 zero_le_two).X (p, q)) := by
  induction r, hr using Int.leInduction with
  | base => exact ⟨.refl R _⟩
  | succ r hr ih =>
    obtain ⟨e⟩ := ih
    suffices hf : Nonempty
        (((F.spectralSequence.page r (zero_le_two.trans hr)).homology (p, q)) ≃ₗ[R]
          (F.spectralSequence.page r (zero_le_two.trans hr)).X (p, q)) by
      obtain ⟨f⟩ := hf
      exact ⟨(F.spectralSequence.iso r (r + 1) (p, q) rfl
        (zero_le_two.trans hr)).toLinearEquiv.symm ≪≫ₗ f ≪≫ₗ e⟩
    refine nonempty_homology_equiv_of_subsingleton _ _ (fun h => ?_) fun h => ?_
    · have e₁ : ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q)) = (p - r, q + r - 1) := by
        have h : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q) + (r, 1 - r) = (p, q) := h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
        exact Prod.ext (by dsimp only; lia) (by dsimp only; lia)
      have := SpectralSequence.subsingleton_page_of_le F.spectralSequence (p - r, q + r - 1) 2
        zero_le_two (h₁ r hr) r hr
      exact Eq.mpr (congrArg (fun i => Subsingleton
        ((F.spectralSequence.page r (zero_le_two.trans hr)).X i)) e₁) this
    · have e₁ : ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (p, q)) = (p + r, q - r + 1) := by
        have h : (p, q) + (r, 1 - r) = (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (p, q) := h
        exact h.symm.trans (Prod.ext rfl (show q + (1 - r) = q - r + 1 by ring))
      have := SpectralSequence.subsingleton_page_of_le F.spectralSequence (p + r, q - r + 1) 2
        zero_le_two (h₂ r hr) r hr
      exact Eq.mpr (congrArg (fun i => Subsingleton
        ((F.spectralSequence.page r (zero_le_two.trans hr)).X i)) e₁) this

namespace IsFiniteBetween

variable {a b : ℤ} (h : F.IsFiniteBetween a b)

include h

/-- If `E₂^{p,n-p} = 0`, then `F^p Hⁿ = F^{p+1} Hⁿ`. -/
theorem homologySub_succ_eq {p n : ℤ}
    (hp : Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p, n - p))) :
    F.homologySub p n = F.homologySub (p + 1) n := by
  refine le_antisymm ?_ (F.homologySub_anti (by lia) n)
  rcases lt_or_ge p a with hpa | hpa
  · rw [h.homologySub_eq_top (show p + 1 ≤ a by lia)]
    exact le_top
  rcases lt_or_ge b p with hpb | hpb
  · rw [h.homologySub_eq_bot hpb]
    exact bot_le
  have hr : 2 ≤ b - a + 2 := by lia
  have := SpectralSequence.subsingleton_page_of_le F.spectralSequence (p, n - p) 2 zero_le_two hp
    (b - a + 2) hr
  have := (h.gradedEquiv (b - a + 2) (zero_le_two.trans hr) p (n - p) n (by lia) (by lia)
    (by lia)).symm.injective.subsingleton
  exact Submodule.comap_subtype_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 this)

/-- If `E₂^{x,n-x} = 0` for `p ≤ x < p'`, then `F^p Hⁿ = F^{p'} Hⁿ`. -/
theorem homologySub_eq_of_subsingleton {p p' n : ℤ} (hpp' : p ≤ p')
    (hp : ∀ x, p ≤ x → x < p' →
      Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (x, n - x))) :
    F.homologySub p n = F.homologySub p' n := by
  induction p', hpp' using Int.leInduction with
  | base => rfl
  | succ p' hpp' ih =>
    rw [ih fun x hx hx' => hp x hx (by lia)]
    exact h.homologySub_succ_eq (hp p' hpp' (by lia))

/-- If `E₂^{x,n-x} = 0` for `x < p`, then `F^p Hⁿ = Hⁿ`. -/
theorem homologySub_eq_top_of_subsingleton {p n : ℤ} (hp : ∀ x < p,
    Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (x, n - x))) :
    F.homologySub p n = ⊤ := by
  rcases le_total p a with hpa | hpa
  · exact h.homologySub_eq_top hpa n
  · rw [← h.homologySub_eq_of_subsingleton hpa fun x _ hx => hp x hx]
    exact h.homologySub_eq_top le_rfl n

/-- If `E₂^{x,n-x} = 0` for `x ≥ p`, then `F^p Hⁿ = 0`. -/
theorem homologySub_eq_bot_of_subsingleton {p n : ℤ} (hp : ∀ x, p ≤ x →
    Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (x, n - x))) :
    F.homologySub p n = ⊥ := by
  rcases le_total p (b + 1) with hpb | hpb
  · rw [h.homologySub_eq_of_subsingleton hpb fun x hx _ => hp x hx]
    exact h.homologySub_eq_bot (by lia) n
  · exact h.homologySub_eq_bot (by lia) n

/-- If all entries of `E₂` on the diagonal `p + q = n` are zero, then `Hⁿ(K) = 0`. -/
theorem subsingleton_homology_of_forall {n : ℤ} (hp : ∀ x,
    Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (x, n - x))) :
    Subsingleton (K.homology n) := by
  have h₁ := h.homologySub_eq_top_of_subsingleton (p := a) fun x _ => hp x
  have h₂ := h.homologySub_eq_bot_of_subsingleton (p := a) fun x _ => hp x
  refine subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot R).1 ?_
  rw [← h₂, h₁]
  exact Submodule.mem_top

/-- **Two entries on a diagonal.** Suppose that on the diagonal `p + q = n` all entries of `E₂`
except `E₂^{p₁,q₁}` and `E₂^{p₂,q₂}`, `p₁ < p₂`, are zero, that for each of these two entries that
is not zero the entries of `E₂` that are sources or targets of differentials to or from it are zero,
and that `E₂^{p₁,q₁}` is projective. Then `Hⁿ(K) ≅ E₂^{p₁,q₁} × E₂^{p₂,q₂}`. -/
theorem nonempty_homology_equiv_prod {n p₁ p₂ : ℤ} (hp : p₁ < p₂)
    (h₀ : ∀ x, x ≠ p₁ → x ≠ p₂ →
      Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (x, n - x)))
    (h₁ : ∀ p, p = p₁ ∨ p = p₂ →
      Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p, n - p)) ∨ ∀ s : ℤ, 2 ≤ s →
        Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p - s, n - p + s - 1)) ∧
          Subsingleton ((F.spectralSequence.page 2 zero_le_two).X (p + s, n - p - s + 1)))
    [Module.Projective R ((F.spectralSequence.page 2 zero_le_two).X (p₁, n - p₁))] :
    Nonempty (K.homology n ≃ₗ[R] (F.spectralSequence.page 2 zero_le_two).X (p₁, n - p₁) ×
      (F.spectralSequence.page 2 zero_le_two).X (p₂, n - p₂)) := by
  obtain ⟨r, hr, hr₁, hr₂, hr₃, hr₄⟩ : ∃ r : ℤ, 2 ≤ r ∧ b < p₁ + r ∧ p₁ < a + r ∧ b < p₂ + r ∧
      p₂ < a + r :=
    ⟨max 2 (max (b - p₁ + 1) (max (p₁ - a + 1) (max (b - p₂ + 1) (p₂ - a + 1)))), by lia, by lia,
      by lia, by lia, by lia⟩
  have hr0 := (zero_le_two (α := ℤ)).trans hr
  -- the graded pieces are the entries of the second page
  have key : ∀ p, p = p₁ ∨ p = p₂ → b < p + r → p < a + r →
      Nonempty ((F.homologySub p n ⧸
        (F.homologySub (p + 1) n).submoduleOf (F.homologySub p n)) ≃ₗ[R]
          (F.spectralSequence.page 2 zero_le_two).X (p, n - p)) := by
    intro p hp hr₁ hr₂
    refine Nonempty.map (fun e => (h.gradedEquiv r hr0 p (n - p) n (by lia) hr₁ hr₂).symm ≪≫ₗ e) ?_
    rcases h₁ p hp with h₂ | h₂
    · have := SpectralSequence.subsingleton_page_of_le F.spectralSequence (p, n - p) 2 zero_le_two
        h₂ r hr
      exact ⟨LinearEquiv.ofBijective 0 ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    · exact nonempty_page_equiv (fun s hs => (h₂ s hs).1) (fun s hs => (h₂ s hs).2) r hr
  obtain ⟨e₁⟩ := key p₁ (Or.inl rfl) hr₁ hr₂
  obtain ⟨e₂⟩ := key p₂ (Or.inr rfl) hr₃ hr₄
  have ht : F.homologySub p₁ n = ⊤ :=
    h.homologySub_eq_top_of_subsingleton fun x hx => h₀ x (by lia) (by lia)
  have hm : F.homologySub (p₁ + 1) n = F.homologySub p₂ n :=
    h.homologySub_eq_of_subsingleton (by lia) fun x hx hx' => h₀ x (by lia) (by lia)
  have hb : F.homologySub (p₂ + 1) n = ⊥ :=
    h.homologySub_eq_bot_of_subsingleton fun x hx => h₀ x (by lia) (by lia)
  rw [ht, hm] at e₁
  rw [hb] at e₂
  let V := F.homologySub p₂ n
  -- the projection to the quotient by the smaller step
  let g : K.homology n →ₗ[R] (F.spectralSequence.page 2 zero_le_two).X (p₁, n - p₁) :=
    e₁.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ (LinearEquiv.ofTop ⊤ rfl).symm.toLinearMap
  have hg : Function.Surjective g :=
    e₁.surjective.comp ((Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _))
  have hker : LinearMap.ker g = V := by
    ext x
    rw [LinearMap.mem_ker]
    exact (e₁.map_eq_zero_iff).trans (Submodule.Quotient.mk_eq_zero _)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have e₃ : V ≃ₗ[R] (F.spectralSequence.page 2 zero_le_two).X (p₂, n - p₂) :=
    (Submodule.quotEquivOfEqBot _ (by
      rw [Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype])).symm ≪≫ₗ e₂
  have hex : Function.Exact V.subtype g := LinearMap.exact_iff.2 (by
    rw [hker, Submodule.range_subtype])
  exact ⟨(hex.splitSurjectiveEquiv V.injective_subtype ⟨s, hs⟩).1 ≪≫ₗ
    (LinearEquiv.prodComm R _ _) ≪≫ₗ (LinearEquiv.refl R _).prodCongr e₃⟩

end IsFiniteBetween

end CochainFiltration

end TopComb
