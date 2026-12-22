module

public import TopComb.TransformationGroups.BorelComparisonRepresentable

/-!
# Yoneda's test for the comparison map

A comparison class `u : [P N,M]` acts by `[f] ↦ [u ∘ P f]`. Testing this action
on principal spaces detects whether the map `(p_N,u) : P N → BG × M` is a
homotopy equivalence. In fact the two tests on `EG × N` and `EG × M` suffice.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

universe u

section Equivariant

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- A `G`-homotopy equivalence induces bijections by postcomposition. -/
theorem bijective_postcomp (f : EquivariantMap G X Y)
    (hf : IsEquivariantHomotopyEquiv G f.toContinuousMap) :
    Function.Bijective (postcomp (X := Z) f) := by
  obtain ⟨-, g, hg, ⟨H⟩, ⟨K⟩⟩ := hf
  let u : EquivariantMap G Y X := ⟨g, hg⟩
  have h₁ : EquivariantHomotopic (u.comp f) (EquivariantMap.id G X) :=
    ⟨⟨H.toHomotopy, H.prop'⟩⟩
  have h₂ : EquivariantHomotopic (f.comp u) (EquivariantMap.id G Y) :=
    ⟨⟨K.toHomotopy, K.prop'⟩⟩
  constructor
  · apply Function.LeftInverse.injective (g := postcomp u)
    intro c
    induction c using EquivariantHomotopyClasses.ind with
    | _ a => exact mk_eq_mk_iff.mpr (h₁.comp_right a)
  · intro c
    induction c using EquivariantHomotopyClasses.ind with
    | _ b => exact ⟨mk (u.comp b), mk_eq_mk_iff.mpr (h₂.comp_right b)⟩

/-- The two instances of Yoneda needed for the converse. Surjectivity on the target
produces an inverse and injectivity on the source proves its other inverse law. -/
theorem equiv_of_tests (f : EquivariantMap G X Y)
    (hX : Function.Injective (postcomp (X := X) f))
    (hY : Function.Surjective (postcomp (X := Y) f)) :
    IsEquivariantHomotopyEquiv G f.toContinuousMap := by
  obtain ⟨u, hu⟩ := hY (mk (EquivariantMap.id G Y))
  induction u using EquivariantHomotopyClasses.ind with
  | _ g =>
    have h : EquivariantHomotopic (f.comp g) (EquivariantMap.id G Y) := mk_eq_mk_iff.mp hu
    have he : mk (g.comp f) = mk (EquivariantMap.id G X) :=
      hX (mk_eq_mk_iff.mpr (h.comp_right f))
    obtain ⟨H⟩ := mk_eq_mk_iff.mp he
    obtain ⟨K⟩ := h
    exact ⟨f.map_smul, g.toContinuousMap, g.map_smul,
      ⟨⟨H.toHomotopy, H.prop'⟩⟩, ⟨⟨K.toHomotopy, K.prop'⟩⟩⟩

/-- Equivariant homotopy equivalences induce homotopy equivalences on orbits. -/
theorem orbit_equiv [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (f : EquivariantMap G X Y) (hf : IsEquivariantHomotopyEquiv G f.toContinuousMap) :
    ∃ e : ContinuousMap.HomotopyEquiv (Q G X) (Q G Y), e.toFun = orbitMap f := by
  obtain ⟨-, g, hg, H, K⟩ := hf
  let u : EquivariantMap G Y X := ⟨g, hg⟩
  exact ⟨⟨orbitMap f, orbitMap u,
    homotopy_onOrbits (fun _ => rfl) (fun _ => rfl) H,
    homotopy_onOrbits (fun _ => rfl) (fun _ => rfl) K⟩, rfl⟩

end Equivariant

variable {G N M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace N] [TopologicalSpace M] [MulAction G N]

/-- Bijectivity of the transformation classified by `u` on all `G-Bun` objects. -/
def Tests (u : Classes (P G N) M) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    IsNumerablePrincipal G X →
      Function.Bijective (fun c : EquivariantHomotopyClasses G X N => u.comp (PMap c))

/-- A class in `[P N,M]` is a comparison if adjoining the projection to `BG` gives
an ordinary homotopy equivalence. We ask for one representative. -/
def IsComparison (c : Classes (P G N) M) : Prop :=
  ∃ (u : C(P G N,M)) (e : ContinuousMap.HomotopyEquiv (P G N) (Base G × M)),
    Classes.mk u = c ∧ e.toFun = (p G N).prodMk u

variable [ContinuousSMul G N]

/-- Testing the transformation is equivalent to the representing map being a
`G`-homotopy equivalence. -/
theorem tests_iff_total [MulAction G M] [ContinuousSMul G M] (ht : ∀ (a : G) m, a • m = m)
    (u : C(P G N, M)) :
    Tests (Classes.mk u) ↔ IsEquivariantHomotopyEquiv G (total ht u).toContinuousMap := by
  constructor
  · intro h
    exact equiv_of_tests _ ((test_iff ht prod_principal u).mp (h _ prod_principal)).1
      ((test_iff ht prod_principal u).mp (h _ prod_principal)).2
  · intro h X _ _ _ hX
    exact (test_iff ht hX u).mpr (bijective_postcomp _ h)

/-- The map `(p_N,u)` is the orbit map of `(e,n) ↦ (e,u[e,n])` under the
identification of the trivial Borel construction with the product. -/
theorem tests_iff_pair (u : C(P G N, M)) :
    Tests (Classes.mk u) ↔ ∃ e : ContinuousMap.HomotopyEquiv (P G N) (Base G × M),
      e.toFun = (p G N).prodMk u := by
  let := trivialAction G M
  have : ContinuousSMul G M := ⟨continuous_snd⟩
  have ht (a : G) (m : M) : a • m = m := rfl
  let t := trivialBorel G M
  rw [tests_iff_total ht]
  constructor
  · intro h
    obtain ⟨e, he⟩ := orbit_equiv (total ht u) h
    refine ⟨e.trans t.toHomotopyEquiv, ?_⟩
    apply ContinuousMap.ext
    rintro ⟨⟨a,n⟩⟩
    change t (e.toFun (BalancedProduct.mk G a n)) = _
    rw [he]
    rfl
  · rintro ⟨e, he⟩
    refine equiv_of_orbits prod_principal prod_principal _ (total ht u).map_smul
      (e.trans t.symm.toHomotopyEquiv) ?_
    rintro ⟨a,n⟩
    change t.symm (e.toFun (BalancedProduct.mk G a n)) = _
    rw [he]
    exact t.symm_apply_apply (BalancedProduct.mk G a (u (BalancedProduct.mk G a n)))

/-- Yoneda and the orbit criterion I(8.18)(i) characterize bijectivity on all
numerable principal spaces by a single homotopy equivalence. -/
theorem tests_iff_comparison (c : Classes (P G N) M) :
    Tests c ↔ IsComparison c := by
  constructor
  · induction c using Classes.ind with
    | _ u =>
      intro h
      obtain ⟨e, he⟩ := (tests_iff_pair u).mp h
      exact ⟨u, e, rfl, he⟩
  · rintro ⟨u, e, rfl, he⟩
    exact (tests_iff_pair u).mpr ⟨e, he⟩

end TopComb.BorelComparison
