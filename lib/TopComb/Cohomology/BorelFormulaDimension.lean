module

public import TopComb.Cohomology.BorelFormulaGysin
public import TopComb.Cech.IntegralSpheres

/-!
# Fixed sphere dimensions

The dimension function of III.(4.35) is defined here using Čech cohomology,
including value `-1` for the empty sphere. Smith theory proves that it is
well-defined on every subgroup, and is decreasing for an abelian p-group.
The numerical form of the Euler degree formula is independent of the choice of
cohomology theory. Applying it requires matching degrees with dimension drops.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelFormula

open Cech MulAction ElementaryLocalization
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]
  {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The Čech dimension `n(H)`, with value `-1` when the fixed set is empty. -/
def fixedDimension (p : ℕ) (X : Type) [TopologicalSpace X] [MulAction G X]
    (H : Subgroup G) : ℤ :=
  if h : ∃ d, IsModCohomologySphere p (fixedPoints H X) d then (h.choose : ℤ) else -1

theorem fixedDimension_empty (H : Subgroup G) (he : IsEmpty (fixedPoints H X)) :
    fixedDimension p X H = -1 := by
  rw [fixedDimension, dite_eq_right]
  exact fun ⟨d, hd⟩ => not_nonempty_iff.mpr he (nonempty_of_isModCohomologySphere hd)

omit [Fact p.Prime] in
theorem fixedDimension_sphere (H : Subgroup G) {d : ℕ}
    (hd : IsModCohomologySphere p (fixedPoints H X) d) :
    fixedDimension p X H = d := by
  have h : ∃ d, IsModCohomologySphere p (fixedPoints H X) d := ⟨d, hd⟩
  rw [fixedDimension, dite_eq_left h, h.choose_spec.eq hd]

variable [Finite G] [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
  (hG : IsPGroup p G) (hX : Finitistic X) {n : ℕ} (hS : IsModCohomologySphere p X n)

include hG hX hS

theorem fixedDimension_spec (H : Subgroup G) :
    (IsEmpty (fixedPoints H X) ∧ fixedDimension p X H = -1 ∧ (p ≠ 2 → Odd n)) ∨
      ∃ d ≤ n, IsModCohomologySphere p (fixedPoints H X) d ∧
        fixedDimension p X H = d ∧ (p ≠ 2 → Even (n - d)) := by
  rcases fixed_isModCohomologySphere (hG.to_subgroup H) hX hS with ⟨he, ho⟩ | ⟨d, hl, hd, hv⟩
  · exact Or.inl ⟨he, fixedDimension_empty _ he, ho⟩
  exact Or.inr ⟨d, hl, hd, fixedDimension_sphere _ hd, hv⟩

theorem fixedDimension_antitone : Antitone (fixedDimension (G := G) p X) := by
  intro H K h
  rcases fixedDimension_spec hG hX hS K with ⟨_, he, _⟩ | ⟨d, _, hd, he, _⟩
  · rcases fixedDimension_spec hG hX hS H with ⟨_, he', _⟩ | ⟨d, _, _, he', _⟩ <;> omega
  obtain ⟨x, hx⟩ := nonempty_of_isModCohomologySphere hd
  have hle : fixedPoints K X ⊆ fixedPoints H X := fun _ hy t => hy ⟨_, h t.property⟩
  rcases fixedDimension_spec hG hX hS H with ⟨hem, _⟩ | ⟨s, _, hs, he', _⟩
  · exact (hem.false ⟨x, hle hx⟩).elim
  have hc := isClosed_fixed (X := X) H
  have : ParacompactSpace (fixed H X) := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  let e : fixedPoints K (fixed H X) ≃ₜ fixedPoints K X := {
    toFun y := ⟨y.val.val, fun k => congrArg Subtype.val (y.property k)⟩
    invFun y := ⟨⟨y.val, hle y.property⟩, fun k => Subtype.ext (y.property k)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rcases fixed_isModCohomologySphere (X := fixed H X) (hG.to_subgroup K)
      (hX.subtype_of_isClosed hc) hs with ⟨hem, _⟩ | ⟨t, ht, ht', _⟩
  · exact (hem.false (e.symm ⟨x, hx⟩)).elim
  have := (ht'.of_homeomorph e).eq hd
  omega

omit hG hX hS in
omit [Finite G] in
/-- The usual integer dimension formula follows when the Euler degrees are the
given differences. This also covers the empty sphere, with dimension `-1`. -/
theorem DimensionFormula.integer {σ : Type*} [Fintype σ]
    [Fintype (Hyperplane p G)] {b : G ≃* Multiplicative (σ → ZMod p)}
    {π : PolynomialPart b} {e : BorelClass G (ZMod p)}
    {u : Hyperplane p G → BorelClass G (ZMod p)} (h : DimensionFormula π e u)
    {n r : ℤ} {d : Hyperplane p G → ℤ} (hn : n - r = e.1) (hd : ∀ H, d H - r = (u H).1) :
    n - r = ∑ H, (d H - r) := by
  rw [hn, h.sum π, Nat.cast_sum]
  exact Finset.sum_congr rfl fun H _ => (hd H).symm

end TopComb.BorelFormula
