module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import PaperLib.AlgebraicTopology.ClassifyingSpace.FiniteCyclic

/-!
# The cohomology of the classifying space of a finite cyclic group

For a finite cyclic group `G` of order `m` and a module `M` over a commutative ring `k`, the
singular cohomology of Milnor's classifying space `BG` with coefficients in `M` is
`H⁰(BG; M) ≅ M`, `Hⁱ(BG; M) ≅ M[m]` for odd `i` and `Hⁱ(BG; M) ≅ M/mM` for even `i > 0` (the
last two are in the vendored PaperLib). Consequences:

* `TopComb.classifyingSpaceSingularCohomologyZeroLinearEquiv`: `H⁰(BG; M) ≃ M`;
* `TopComb.subsingleton_classifyingSpace_singularCohomology_pos_iff`: the reduced cohomology
  `H̃*(BG; M)` vanishes exactly when multiplication by `m` is bijective on `M`;
* `TopComb.finrank_classifyingSpace_singularCohomology_zmod`: `dim Hⁱ(Bℤ/p; 𝔽_p) = 1` for all
  `i`.

These are the computations of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), III.2,
p. 186, and III.(4.1), p. 197.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb

universe u

section General

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- **`H⁰(BG; M) ≅ M`** for every group `G` and trivial coefficients `M`. -/
def classifyingSpaceSingularCohomologyZeroLinearEquiv :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) 0
      ≃ₗ[k] M :=
  ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G M 0).trans
    (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G M))).toLinearEquiv

end General

section Cyclic

variable (k : Type u) [CommRing k] {G : Type u} [CommGroup G] [Fintype G] [IsCyclic G]
  (M : Type u) [AddCommGroup M] [Module k M]

/-- In odd degree, `Hⁱ(BG; M) = 0` exactly when `M` has no `m`-torsion, `m = |G|`. -/
theorem subsingleton_classifyingSpace_singularCohomology_odd_iff (i : ℕ) (hi : Odd i) :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) i) ↔
      Function.Injective fun x : M => (Nat.card G : k) • x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [(classifyingSpaceSingularCohomologyLinearEquivOdd k M g hg i hi).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h x y hxy
    have hxy' : (Nat.card G : k) • x = (Nat.card G : k) • y := hxy
    have := h (x - y) ((Submodule.mem_torsionBy_iff _ _).mpr (by rw [smul_sub, hxy', sub_self]))
    exact sub_eq_zero.mp this
  · intro h x hx
    exact h (((Submodule.mem_torsionBy_iff _ _).mp hx).trans (smul_zero _).symm)

/-- In positive even degree, `Hⁱ(BG; M) = 0` exactly when `mM = M`, `m = |G|`. -/
theorem subsingleton_classifyingSpace_singularCohomology_even_iff (i : ℕ) [NeZero i]
    (hi : Even i) :
    Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) i) ↔
      Function.Surjective fun x : M => (Nat.card G : k) • x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [(classifyingSpaceSingularCohomologyLinearEquivEven k M g hg i hi).toEquiv.subsingleton_congr,
    QuotSMulTop, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  exact ⟨fun h x => (h x).imp fun y hy => hy, fun h x => (h x).imp fun y hy => hy⟩

/-- **The reduced cohomology of `BG` vanishes exactly when `|G|` acts invertibly**: for a finite
cyclic group `G` of order `m`, `Hⁱ(BG; M) = 0` for all `i > 0` if and only if multiplication by
`m` is bijective on `M` (tom Dieck, III.(4.1)). -/
theorem subsingleton_classifyingSpace_singularCohomology_pos_iff :
    (∀ i, 0 < i → Subsingleton ((TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k M) i)) ↔
      Function.Bijective fun x : M => (Nat.card G : k) • x := by
  constructor
  · intro h
    exact ⟨(subsingleton_classifyingSpace_singularCohomology_odd_iff k M 1 odd_one).mp
        (h 1 one_pos),
      (subsingleton_classifyingSpace_singularCohomology_even_iff k M 2 even_two).mp
        (h 2 two_pos)⟩
  · intro h i hi
    rcases Nat.even_or_odd i with he | ho
    · have : NeZero i := ⟨hi.ne'⟩
      exact (subsingleton_classifyingSpace_singularCohomology_even_iff k M i he).mpr h.2
    · exact (subsingleton_classifyingSpace_singularCohomology_odd_iff k M i ho).mpr h.1

end Cyclic

section Prime

variable (p : ℕ) [Fact p.Prime]

/-- **`Hⁱ(Bℤ/p; 𝔽_p) ≅ 𝔽_p` in every degree** (tom Dieck, III.2, p. 186). -/
theorem nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod (i : ℕ) :
    Nonempty ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) i ≃ₗ[ZMod p]
        ZMod p) := by
  have hcard : (Nat.card (Multiplicative (ZMod p)) : ZMod p) = 0 := by
    simp [Nat.card_eq_fintype_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod p))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨classifyingSpaceSingularCohomologyZeroLinearEquiv _ _ _⟩
  rcases Nat.even_or_odd i with he | ho
  · have : NeZero i := ⟨hi.ne'⟩
    have e2 : QuotSMulTop (Nat.card (Multiplicative (ZMod p)) : ZMod p) (ZMod p) ≃ₗ[ZMod p]
        ZMod p :=
      Submodule.quotEquivOfEqBot _ (by
        rw [hcard]
        ext x
        simp [Submodule.mem_smul_pointwise_iff_exists, eq_comm])
    exact ⟨(classifyingSpaceSingularCohomologyLinearEquivEven (ZMod p) (ZMod p) g hg i he).trans
      e2⟩
  · have e2 : Submodule.torsionBy (ZMod p) (ZMod p) (Nat.card (Multiplicative (ZMod p)) : ZMod p)
        ≃ₗ[ZMod p] ZMod p := by
      rw [hcard]
      exact LinearEquiv.ofTop _ (by ext; simp [Submodule.mem_torsionBy_iff])
    exact ⟨(classifyingSpaceSingularCohomologyLinearEquivOdd (ZMod p) (ZMod p) g hg i ho).trans
      e2⟩

/-- **`dim Hⁱ(Bℤ/p; 𝔽_p) = 1` in every degree** (tom Dieck, III.2, p. 186). -/
theorem finrank_classifyingSpace_singularCohomology_zmod (i : ℕ) :
    Module.finrank (ZMod p)
      ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
        (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) i) = 1 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod p i
  rw [e.finrank_eq, Module.finrank_self]

end Prime

end TopComb
