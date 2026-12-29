module

public import TopComb.AlgebraicHelly.ShatterSpectralTransfer

/-! # A top-column spectral-sequence class survives

A nonzero class in an extreme Koszul column survives if all its incoming
and outgoing positions vanish on the initial page. At maximal internal
degree plus total degree, every outgoing position has larger weight.
The spectral-sequence page recurrence supplies the conclusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module

universe u v

namespace TopComb.AlgebraicHelly

variable {F : Type u} [Field F] {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

/-- A zero page entry stays zero on the next page. -/
theorem shatter_subsingleton_spectral_succ
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    [Subsingleton ((E.page r hr).X i)] :
    Subsingleton ((E.page (r+1) (by omega)).X i) := by
  let K := E.page r hr
  have hinj : Function.Injective (K.iCycles i).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let : Subsingleton (K.cycles i) := hinj.subsingleton
  have hs : Function.Surjective (K.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  let : Subsingleton (K.homology i) := hs.subsingleton
  have hs' : Function.Surjective (E.iso r (r+1) i rfl hr).hom.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact hs'.subsingleton

/-- A zero entry on the initial page stays zero on arbitrary later pages. -/
theorem shatter_subsingleton_spectral_from_start
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    [Subsingleton ((E.page r₀ le_rfl).X i)] :
    Subsingleton ((E.page r hr).X i) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = shatterPageNumber r₀ n :=
    ⟨(r-r₀).toNat,by rw [shatterPageNumber_eq]; omega⟩
  induction n with
  | zero =>
    change Subsingleton ((E.page r₀ le_rfl).X i)
    infer_instance
  | succ n ih =>
    let : Subsingleton ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i) :=
      ih (shatterPageNumber_ge _ _)
    exact shatter_subsingleton_spectral_succ E _ _ i

/-- The exact page quotient is injective if the incoming differential
also vanishes. -/
theorem shatterPageQuotient_injective
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : ι)
    (hout : (E.page r hr).d i ((c r).next i) = 0)
    (hin : (E.page r hr).d ((c r).prev i) i = 0) :
    Function.Injective (shatterPageQuotient E r hr i hout) := by
  apply LinearMap.ker_eq_bot.mp
  rw [shatter_ker_pageQuotient,hin]
  exact LinearMap.range_zero

/-- A nontrivial initial entry remains nontrivial when all possible
incoming and outgoing positions vanish on the initial page. -/
theorem shatter_spectral_survivor
    (E : SpectralSequence (ModuleCat.{v} F) c r₀) (i : ι)
    (hsrc : ∀ r : ℤ, r₀ ≤ r → Subsingleton ((E.page r₀ le_rfl).X ((c r).prev i)))
    (htgt : ∀ r : ℤ, r₀ ≤ r → Subsingleton ((E.page r₀ le_rfl).X ((c r).next i)))
    [Nontrivial ((E.page r₀ le_rfl).X i)] (n : ℕ) :
    Nontrivial ((E.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i) := by
  have hout : ShatterNoOutgoing E i := by
    intro r hr
    let := htgt r hr
    let := shatter_subsingleton_spectral_from_start E r hr ((c r).next i)
    apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _
  have hin (r : ℤ) (hr : r₀ ≤ r) : (E.page r hr).d ((c r).prev i) i = 0 := by
    let := hsrc r hr
    let := shatter_subsingleton_spectral_from_start E r hr ((c r).prev i)
    apply ModuleCat.hom_ext
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have hj : Function.Injective (shatterBottomMap E i hout n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih =>
      exact (shatterPageQuotient_injective E _ _ i (hout _ _) (hin _ _)).comp ih
  exact hj.nontrivial

/-- At fixed internal degree j, all outgoing positions from the top
column at weight j-m+q have larger total weight; all incoming positions
are outside that column range. Thus a nontrivial E₂-entry there
survives on every later page. -/
theorem shatter_topKoszul_survivor
    (E : E₂CohomologicalSpectralSequence (ModuleCat.{v} F))
    (m q j : ℤ)
    (hcolumns : ∀ p q' : ℤ, p < -m → Subsingleton ((E.page 2).X (p,q')))
    (hweight : ∀ p q' : ℤ, j-m+q < j+p+q' → Subsingleton ((E.page 2).X (p,q')))
    [Nontrivial ((E.page 2).X (-m,q))] (n : ℕ) :
    Nontrivial ((E.page (shatterPageNumber 2 n) (shatterPageNumber_ge _ _)).X (-m,q)) := by
  apply shatter_spectral_survivor E (-m,q)
  · intro r hr
    have hp : (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).prev (-m,q) = (-m-r,q+r-1) := by
      apply ComplexShape.prev_eq'
      change (-m-r,q+r-1) + (r,1-r) = (-m,q)
      exact Prod.ext (by change -m-r+r = -m; omega) (by change q+r-1+(1-r) = q; omega)
    change Subsingleton ((E.page 2).X ((ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).prev (-m,q)))
    rw [hp]
    exact hcolumns _ _ (by omega)
  · intro r hr
    have hp : (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).next (-m,q) = (-m+r,q-r+1) := by
      apply ComplexShape.next_eq'
      change (-m,q) + (r,1-r) = (-m+r,q-r+1)
      exact Prod.ext (by change -m+r = -m+r; rfl) (by change q+(1-r) = q-r+1; omega)
    change Subsingleton ((E.page 2).X ((ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)).next (-m,q)))
    rw [hp]
    exact hweight _ _ (by omega)

end TopComb.AlgebraicHelly
