module

public import TopComb.Cohomology.SpherePeriodCup
public import TauCeti.Algebra.Homology.Boundaries
public import TauCeti.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The periodicity class of a spherical complex

Let a bounded complex of projective integral representations have the
homology of an oriented sphere. We construct its Euler class by connecting
the unit first through the augmentation and then through the differentials.
The complex may have nonzero terms above the sphere dimension. Descending
from the last term shows that the top boundaries do not affect the class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti.TateCohomology

namespace TopComb.SpherePeriod

variable {G : Type} [Group G]

local notation "Z" => (𝟙_ (Rep ℤ G))

variable {c : ComplexShape ℕ} (C : HomologicalComplex (Rep ℤ G) c)

/-- The boundaries in a complex. -/
abbrev boundaries (i : ℕ) : Rep ℤ G := kernel (C.homologyπ i)

/-- The sequence from cycles to homology. -/
abbrev homologySequence (i : ℕ) := ShortComplex.kernelSequence (C.homologyπ i)

theorem homologySequence_exact (i : ℕ) : (homologySequence C i).ShortExact :=
  TauCeti.kernelSequence_shortExact _

/-- The sequence from cycles to the boundaries in the next degree. -/
abbrev cycleSequence (i j : ℕ) :=
  ShortComplex.mk (C.iCycles i) (C.toBoundaries i j) (C.iCycles_toBoundaries i j)

theorem cycleSequence_exact {i j : ℕ} (h : c.Rel i j) :
    (cycleSequence C i j).ShortExact where
  mono_f := inferInstanceAs (Mono (C.iCycles i))
  exact := ShortComplex.exact_of_g_is_cokernel _ (C.toBoundariesIsCokernel h)
  epi_g := C.epi_toBoundaries h

/-- Boundaries are free as abelian groups even if there are infinitely many cells. -/
theorem free_boundaries (i : ℕ) [Module.Free ℤ (C.X i).V] :
    Module.Free ℤ (boundaries C i).V :=
  Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    (kernel.ι (C.homologyπ i) ≫ C.iCycles i).hom.toLinearMap
    ((Rep.mono_iff_injective _).mp inferInstance)

/-- At a vanishing homology group the inclusion of boundaries is invertible. -/
def boundaryIso (i : ℕ) (h : IsZero (C.homology i)) : boundaries C i ≅ C.cycles i :=
  @asIso _ _ _ _ (homologySequence C i).f ((homologySequence_exact C i).isIso_f_iff.mpr h)

/-- In particular an orientation gives a free integral homology group. -/
theorem free_oriented {N : Rep ℤ G} (e : N ≅ Z) : Module.Free ℤ N.V :=
  Module.Free.of_equiv ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapIso e.symm).toLinearEquiv

variable [Fintype G] {n : ℕ} (K : ChainComplex (Rep ℤ G) ℕ)

/-- A bounded projective chain complex with integral homology concentrated
in degrees zero and `n`. The identifications with the trivial representation
give the augmentation and the orientation. -/
structure Oriented (n : ℕ) where
  positive : 0 < n
  bounded : ∃ m : ℕ, ∀ i > m, IsZero (K.X i)
  projective : ∀ i, Projective (K.X i)
  free : ∀ i, Module.Free ℤ (K.X i).V
  augmentation : K.homology 0 ≅ Z
  orientation : K.homology n ≅ Z
  vanish : ∀ i, i ≠ 0 → i ≠ n → IsZero (K.homology i)

namespace Oriented

variable {K} (h : Oriented K n)

include h in
theorem top_acyclic : Acyclic (boundaries K n) := by
  obtain ⟨m, hm⟩ := h.bounded
  suffices ∀ k i : ℕ, m ≤ i + k → n ≤ i → Acyclic (boundaries K i) from
    this m n (by omega) le_rfl
  intro k
  induction k with
  | zero =>
    intro i hi _
    have := K.epi_toBoundaries (i := i + 1) (j := i) rfl
    have := (IsZero.of_epi (K.toBoundaries (i + 1) i) (hm _ (by omega))).projective
    exact acyclic_projective _
  | succ k ih =>
    intro i hi hn
    have hb := ih (i + 1) (by omega) (by omega)
    have hz := hb.of_iso (boundaryIso K (i + 1) (h.vanish _ (by omega) (by omega))).symm
    have := h.free i
    have hf := free_boundaries K i
    have := h.projective (i + 1)
    exact @acyclic_quotient G _ _ (cycleSequence K (i + 1) i)
      (cycleSequence_exact K (i := i + 1) (j := i) rfl) hf hz (acyclic_projective (K.X (i + 1)))

omit [Fintype G] in
private theorem ground_projective (h : Oriented K n) : Projective (K.cycles 0) :=
  Projective.of_iso (asIso (K.iCycles 0)).symm (h.projective 0)

/-- The initial class in degree zero determined by the augmentation. -/
def initial : tateCohomology (K.homology 0) 0 :=
  (tateCohomologyFunctor 0).map h.augmentation.inv cupUnit

/-- The transgression up to any positive degree not exceeding `n`, with
values in the cycles. -/
def lift (h : Oriented K n) : (i : ℕ) → 0 < i → i ≤ n → tateCohomology (K.cycles i) ((i : ℤ) + 1)
  | 0, hi, _ => (Nat.not_lt_zero _ hi).elim
  | 1, _, _ =>
      TateCohomology.δ (cycleSequence_exact K (i := 1) (j := 0) rfl) 1
        (TateCohomology.δ (homologySequence_exact K 0) 0 h.initial)
  | i + 2, _, hi =>
      TateCohomology.δ (cycleSequence_exact K (i := i + 2) (j := i + 1) rfl) (↑(i + 1 : ℕ) + 1)
        ((tateCohomologyFunctor (↑(i + 1 : ℕ) + 1)).map
          (boundaryIso K (i + 1) (h.vanish _ (by omega) (by omega))).inv
          (lift h (i + 1) (by omega) (by omega)))

include h in
private theorem next_period {i : ℕ} {p : ℤ} {e : tateCohomology (boundaries K i) p}
    (he : IsPeriod e) :
    IsPeriod (TateCohomology.δ (cycleSequence_exact K (i := i + 1) (j := i) rfl) p e) := by
  have := h.free i
  have := h.projective (i + 1)
  exact @IsPeriod.connect G _ _ p (cycleSequence K (i + 1) i)
    (cycleSequence_exact K (i := i + 1) (j := i) rfl) (free_boundaries K i)
    (acyclic_projective (K.X (i + 1))) e he

theorem lift_period (i : ℕ) (hi : 0 < i) (hn : i ≤ n) : IsPeriod (h.lift i hi hn) := by
  match i with
  | 0 => omega
  | 1 =>
    have := h.ground_projective
    have h₀ : IsPeriod h.initial := isPeriod_unit.iso h.augmentation.symm
    have h₁ := @IsPeriod.connect G _ _ 0 (homologySequence K 0) (homologySequence_exact K 0)
      (free_oriented h.augmentation) (acyclic_projective (K.cycles 0)) h.initial h₀
    exact h.next_period (i := 0) h₁
  | i + 2 =>
    exact h.next_period (i := i + 1) ((lift_period (i + 1) (by omega) (by omega)).iso
      (boundaryIso K (i + 1) (h.vanish _ (by omega) (by omega))).symm)

/-- The integral Euler class of the spherical resolution, obtained by
transgression through cycles and then evaluation on the orientation. -/
def euler : tateCohomology Z ((n : ℤ) + 1) :=
  (tateCohomologyFunctor ((n : ℤ) + 1)).map h.orientation.hom
    ((tateCohomologyFunctor ((n : ℤ) + 1)).map (K.homologyπ n)
      (h.lift n h.positive le_rfl))

/-- The Euler class of an oriented spherical projective complex gives
periodicity on all Tate groups and with all coefficients. -/
theorem euler_period : IsPeriod h.euler := by
  have ht := @IsPeriod.quotient G _ _ ((n : ℤ) + 1) (homologySequence K n)
    (homologySequence_exact K n) (free_oriented h.orientation) h.top_acyclic
    (h.lift n h.positive le_rfl) (h.lift_period n h.positive le_rfl)
  exact ht.iso h.orientation

end Oriented

end TopComb.SpherePeriod
