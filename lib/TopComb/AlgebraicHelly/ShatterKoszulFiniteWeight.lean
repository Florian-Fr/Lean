module

public import TopComb.AlgebraicHelly.ShatterTopSurvivor
public import TopComb.AlgebraicHelly.ShatterLinearBicomplex
public import TopComb.SpectralSequence.Convergence

/-! # Maximum-weight survival through the finite filtration

The top-column permanent cycle argument uses the E₂ page of the
filtered total complex and its convergence to the graded cohomology.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

universe u v w z

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F]

/-- Restrict the spectral sequence to its second and later pages. -/
def shatterE2OfFiltration {K : CochainComplex (ModuleCat.{v} F) ℤ}
    (G : CochainFiltration K) : E₂CohomologicalSpectralSequence (ModuleCat.{v} F) where
  page r hr := G.spectralSequence.page r (by omega)
  iso r r' i hrr hr := G.spectralSequence.iso r r' i hrr (by omega)

/-- Nontriviality of a permanent top-column entry forces nontriviality of
the total cohomology. This uses the checked finite-filtration
convergence, not an abstract survival or convergence hypothesis. -/
theorem shatter_top_survivor_total {K : CochainComplex (ModuleCat.{v} F) ℤ}
    (G : CochainFiltration K) {a b : ℤ} (hfin : G.IsFiniteBetween a b)
    (m q j : ℤ)
    (hcolumns : ∀ p q' : ℤ, p < -m → Subsingleton ((G.spectralSequence.page 2).X (p,q')))
    (hweight : ∀ p q' : ℤ, j-m+q < j+p+q' →
      Subsingleton ((G.spectralSequence.page 2).X (p,q')))
    (hentry : Nontrivial ((G.spectralSequence.page 2).X (-m,q))) :
    Nontrivial (K.homology (-m+q)) := by
  let E := shatterE2OfFiltration G
  let : Nontrivial ((E.page 2).X (-m,q)) := hentry
  let n := (b+m).toNat + (-m-a).toNat + 1
  have hs := shatter_topKoszul_survivor E m q j hcolumns hweight n
  let r := shatterPageNumber 2 n
  have hr : 0 ≤ r := by dsimp [r]; rw [shatterPageNumber_eq]; omega
  have h₁ : b < -m+r := by dsimp [r,n]; rw [shatterPageNumber_eq]; omega
  have h₂ : -m < a+r := by dsimp [r,n]; rw [shatterPageNumber_eq]; omega
  let : Nontrivial ((G.spectralSequence.page r hr).X (-m,q)) := hs
  let e := hfin.gradedEquiv r hr (-m) q (-m+q) rfl h₁ h₂
  let : Nontrivial (G.homologySub (-m) (-m+q) ⧸
      (G.homologySub (-m+1) (-m+q)).submoduleOf (G.homologySub (-m) (-m+q))) :=
    e.injective.nontrivial
  let : Nontrivial (G.homologySub (-m) (-m+q)) :=
    (Submodule.Quotient.mk_surjective ((G.homologySub (-m+1) (-m+q)).submoduleOf
      (G.homologySub (-m) (-m+q)))).nontrivial
  exact (Subtype.val_injective (p := fun x : K.homology (-m+q) => x ∈ G.homologySub (-m) (-m+q))).nontrivial

/-- Taking an integer maximum of the weights of the nontrivial graded
cohomology entries requires only an upper bound, not a choice of a basis. -/
theorem shatter_exists_max_weight {P : ℕ → ℤ → Type v} (B : ℤ)
    (hB : ∀ (j : ℕ) (q : ℤ), Nontrivial (P j q) → (j:ℤ)+q ≤ B)
    (hn : ∃ (j : ℕ) (q : ℤ), Nontrivial (P j q)) :
    ∃ (j : ℕ) (q : ℤ), Nontrivial (P j q) ∧
      ∀ (j' : ℕ) (q' : ℤ), (j:ℤ)+q < (j':ℤ)+q' → Subsingleton (P j' q') := by
  let W : ℤ → Prop := fun a => ∃ (j : ℕ) (q : ℤ), a = (j:ℤ)+q ∧ Nontrivial (P j q)
  have hb : ∃ a, ∀ b, W b → b ≤ a := by
    refine ⟨B,?_⟩
    rintro _ ⟨j,q,rfl,h⟩
    exact hB j q h
  have he : ∃ a, W a := by
    obtain ⟨j,q,h⟩ := hn
    exact ⟨_,j,q,rfl,h⟩
  obtain ⟨b,⟨j,q,rfl,h⟩,hb'⟩ := Int.exists_greatest_of_bdd hb he
  refine ⟨j,q,h,fun j' q' hlt => ?_⟩
  by_contra hh
  exact (not_le.mpr hlt) (hb' _ ⟨j',q',rfl,not_subsingleton_iff_nontrivial.mp hh⟩)

/-- The weight bound follows from a finite maximum and the iterated
Koszul filtration, once the top-column class and larger-weight vanishing
on the second page have been constructed. The two page premises isolate
the exterior-algebra and E₂ identifications needed in the application. -/
theorem shatter_weight_bound_of_top_page
    (P Q : ℕ → CochainComplex (ModuleCat.{v} F) ℤ)
    (G : ∀ j, CochainFiltration (Q j)) (m : ℕ) (B d : ℤ)
    (hB : ∀ (j : ℕ) (q : ℤ), Nontrivial ((P j).homology q) → (j:ℤ)+q ≤ B)
    (hfin : ∀ j, (G j).IsFiniteBetween (-(m:ℤ)) 0)
    (hfull : ∀ (j : ℕ) (q : ℤ), d < (j:ℤ)+q → Subsingleton ((Q j).homology q))
    (htop : ∀ (j : ℕ) (q : ℤ), Nontrivial ((P j).homology q) →
      (∀ (j' : ℕ) (q' : ℤ), (j:ℤ)+q < (j':ℤ)+q' → Subsingleton ((P j').homology q')) →
      Nontrivial (((G (j+m)).spectralSequence.page 2).X (-(m:ℤ),q)))
    (hweight : ∀ (j : ℕ) (q : ℤ),
      (∀ (j' : ℕ) (q' : ℤ), (j:ℤ)+q < (j':ℤ)+q' → Subsingleton ((P j').homology q')) →
      ∀ p q', (j:ℤ)+q < (j+m:ℕ)+p+q' →
      Subsingleton (((G (j+m)).spectralSequence.page 2).X (p,q'))) :
    ∀ (j : ℕ) (q : ℤ), d < (j:ℤ)+q → Subsingleton ((P j).homology q) := by
  intro j q hd
  by_contra hn
  obtain ⟨j₀,q₀,hnt,hmax⟩ := shatter_exists_max_weight (P := fun j q => (P j).homology q)
    B hB ⟨j,q,not_subsingleton_iff_nontrivial.mp hn⟩
  have hle : (j:ℤ)+q ≤ (j₀:ℤ)+q₀ := by
    by_contra! hlt
    exact hn (hmax j q hlt)
  have H := shatter_top_survivor_total (G (j₀+m)) (hfin (j₀+m)) (m:ℤ) q₀
    (j₀+m:ℕ) (fun p q' hp => (hfin (j₀+m)).subsingleton_page 2 (by decide) (Or.inl hp) q')
    (fun p q' hp => hweight j₀ q₀ hmax p q' (by push_cast at hp ⊢; omega))
    (htop j₀ q₀ hnt hmax)
  exact (not_subsingleton_iff_nontrivial.mpr H)
    (hfull _ _ (by push_cast; omega))

end TopComb.AlgebraicHelly
