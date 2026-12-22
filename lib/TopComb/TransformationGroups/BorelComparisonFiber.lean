module

public import TopComb.TransformationGroups.BorelComparison

/-!
# Fibrewise and underlying equivalences in the comparison theorem

A comparison `P N → BG × M` over `BG` is a fibre homotopy equivalence. To see
this, work on the products with `EG`. Uniqueness of the first component up to
equivariant homotopy allows a choice of inverse preserving that component.
The second components of the homotopies now give fibrewise homotopies. Evaluating
them at a point of `EG` gives an ordinary homotopy equivalence `N ≃ M`.
-/

@[expose] public section

noncomputable section

open TauCeti MulAction

namespace TopComb.BorelComparison

open MilnorJoin

universe u

section Products

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y]

/-- In a homotopy inverse with codomain `EG × X` replace the first component
with the projection to `EG`. This is an equivariant change by homotopy. -/
theorem inverse_over_join (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (hf : IsEquivariantHomotopyEquiv G f.toContinuousMap) :
    ∃ g : EquivariantMap G (MilnorJoin G × Y) (MilnorJoin G × X),
      (∀ z, (g z).1 = z.1) ∧
      EquivariantHomotopic (g.comp f) (EquivariantMap.id G _) ∧
      EquivariantHomotopic (f.comp g) (EquivariantMap.id G _) := by
  obtain ⟨-, u, hu, ⟨H⟩, ⟨K⟩⟩ := hf
  let v : EquivariantMap G (MilnorJoin G × Y) (MilnorJoin G × X) := ⟨u, hu⟩
  let g := pair (⟨ContinuousMap.fst, fun _ _ => rfl⟩ :
    EquivariantMap G (MilnorJoin G × Y) (MilnorJoin G)) ((snd G X).comp v)
  have hg : EquivariantHomotopic g v :=
    homotopic_of_snd (EquivariantHomotopic.refl ((snd G X).comp v))
  exact ⟨g, fun _ => rfl, (hg.comp_right f).trans ⟨⟨H.toHomotopy, H.prop'⟩⟩,
    (hg.comp_left f).trans ⟨⟨K.toHomotopy, K.prop'⟩⟩⟩

/-- Restriction to a fixed parameter. -/
def atPoint (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (e : MilnorJoin G) : C(X,Y) :=
  ⟨fun x => (f (e,x)).2, f.continuous.snd.comp (continuous_const.prodMk continuous_id)⟩

/-- Projecting an equivariant inverse homotopy to its second component gives a
homotopy of the maps at the chosen parameter. -/
private theorem atPoint_inverse
    (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (g : EquivariantMap G (MilnorJoin G × Y) (MilnorJoin G × X))
    (hf : ∀ z, (f z).1 = z.1)
    (h : EquivariantHomotopic (g.comp f) (EquivariantMap.id G _)) (e : MilnorJoin G) :
    ((atPoint g e).comp (atPoint f e)).Homotopic (ContinuousMap.id X) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun z => (H (z.1, e, z.2)).2, H.continuous.snd.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩, fun x => ?_, fun x => ?_⟩⟩
  · have he : f (e,x) = (e, (f (e,x)).2) := Prod.ext (hf _) rfl
    exact (congrArg Prod.snd (H.toHomotopy.map_zero_left (e,x))).trans
      (congrArg (fun z => (g z).2) he)
  · exact congrArg Prod.snd (H.toHomotopy.map_one_left (e,x))

/-- Restriction of the comparison to any parameter in the join is a homotopy equivalence. -/
theorem atPoint_equiv (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (hf : ∀ z, (f z).1 = z.1) (he : IsEquivariantHomotopyEquiv G f.toContinuousMap)
    (e : MilnorJoin G) :
    ∃ v : ContinuousMap.HomotopyEquiv X Y, v.toFun = atPoint f e := by
  obtain ⟨g, hg, hgf, hfg⟩ := inverse_over_join f he
  exact ⟨⟨atPoint f e, atPoint g e, atPoint_inverse f g hf hgf e,
    atPoint_inverse g f hg hfg e⟩, rfl⟩

/-- Keeping the parameter in `EG` fixed, descend the second component of an
equivariant inverse homotopy to the balanced product. -/
private theorem homotopy_over_base
    (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (g : EquivariantMap G (MilnorJoin G × Y) (MilnorJoin G × X))
    (hf : ∀ z, (f z).1 = z.1) (hg : ∀ z, (g z).1 = z.1)
    (h : EquivariantHomotopic (g.comp f) (EquivariantMap.id G _)) :
    ((orbitMap g).comp (orbitMap f)).HomotopicWith (ContinuousMap.id (P G X))
      (fun a => (p G X).comp a = p G X) := by
  obtain ⟨H⟩ := h.symm
  refine Dold.homotopicWith G (proj G) (fun a e => Quotient.sound (mem_orbit e a))
    ((orbitMap g).comp (orbitMap f)) ⟨fun z => (H z).2, H.continuous.snd⟩
    (fun a t e x => congrArg Prod.snd (H.prop' t a (e,x)))
    (fun e x => congrArg Prod.snd (H.toHomotopy.map_zero_left (e,x))) ?_
  intro e x
  have he : e = (g (f (e,x))).1 := ((hg _).trans (hf (e,x))).symm
  have hx := congrArg Prod.snd (H.toHomotopy.map_one_left (e,x))
  exact congrArg (Quotient.mk (orbitRel G (MilnorJoin G × X)))
    (Prod.ext he hx)

/-- An equivariant equivalence of total spaces over `EG` induces a fibre homotopy
equivalence of the corresponding Borel constructions. -/
theorem fiber_equiv (f : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G × Y))
    (hf : ∀ z, (f z).1 = z.1) (he : IsEquivariantHomotopyEquiv G f.toContinuousMap) :
    ∃ v : FiberHomotopyEquiv (p G X) (p G Y), v.toFun = orbitMap f := by
  obtain ⟨g, hg, hgf, hfg⟩ := inverse_over_join f he
  refine ⟨⟨orbitMap f, orbitMap g, ?_, ?_, homotopy_over_base f g hf hg hgf,
    homotopy_over_base g f hg hf hfg⟩, rfl⟩
  · apply ContinuousMap.ext
    rintro ⟨z⟩
    exact congrArg (proj G) (hf z)
  · apply ContinuousMap.ext
    rintro ⟨z⟩
    exact congrArg (proj G) (hg z)

end Products

variable {G N M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace N] [TopologicalSpace M] [MulAction G N] [ContinuousSMul G N]

/-- The fibrewise version of the comparison criterion. The inverse and homotopies
can all be chosen over `BG`. -/
theorem tests_iff_fiber (u : C(P G N, M)) :
    Tests (Classes.mk u) ↔ ∃ v : FiberHomotopyEquiv (p G N)
      (ContinuousMap.fst : C(Base G × M, Base G)), v.toFun = (p G N).prodMk u := by
  constructor
  · intro h
    let := trivialAction G M
    have : ContinuousSMul G M := ⟨continuous_snd⟩
    have ht (a : G) (m : M) : a • m = m := rfl
    obtain ⟨v, hv⟩ := fiber_equiv (total ht u) (fun _ => rfl) ((tests_iff_total ht u).mp h)
    let t := trivialBorel G M
    have hproj : (ContinuousMap.fst : C(Base G × M, Base G)).comp (t : C(_, _)) = p G M := by
      apply ContinuousMap.ext
      rintro ⟨⟨e,m⟩⟩
      rfl
    refine ⟨v.trans (FiberHomotopyEquiv.ofHomeomorph t hproj), ?_⟩
    rw [FiberHomotopyEquiv.trans_toFun, FiberHomotopyEquiv.ofHomeomorph_toFun]
    apply ContinuousMap.ext
    rintro ⟨⟨a,n⟩⟩
    change t (v.toFun (BalancedProduct.mk G a n)) = _
    rw [hv]
    rfl
  · rintro ⟨v, hv⟩
    exact (tests_iff_pair u).mpr ⟨v.toHomotopyEquiv, ContinuousMap.ext (fun x =>
      (v.toHomotopyEquiv_apply x).trans (ContinuousMap.congr_fun hv x))⟩

/-- **Tom Dieck I(8.19), underlying equivalence.** Every representative acts by
a homotopy equivalence on the copy of `N` at each parameter of `EG`. -/
theorem comparison_at (u : C(P G N, M)) (h : IsComparison (Classes.mk u))
    (e : MilnorJoin G) :
    ∃ v : ContinuousMap.HomotopyEquiv N M, ∀ n, v n = u (BalancedProduct.mk G e n) := by
  let := trivialAction G M
  have : ContinuousSMul G M := ⟨continuous_snd⟩
  have ht (a : G) (m : M) : a • m = m := rfl
  obtain ⟨v, hv⟩ := atPoint_equiv (total ht u) (fun _ => rfl)
    ((tests_iff_total ht u).mp ((tests_iff_comparison _).mpr h)) e
  exact ⟨v, fun n => ContinuousMap.congr_fun hv n⟩

/-- Nonemptiness of the set of transformations forces an ordinary homotopy equivalence. -/
theorem nonempty_homotopyEquiv (h : Nonempty (A G N M)) :
    Nonempty (ContinuousMap.HomotopyEquiv M N) := by
  obtain ⟨a⟩ := h
  obtain ⟨u, v, -, hv⟩ := evaluate_comparison a
  let e : MilnorJoin G := {
    weight n := if n = 0 then 1 else 0
    nonneg n := by split <;> simp
    finite := (Set.finite_singleton 0).subset (by intro n hn; by_contra h; simp_all)
    sum := hasSum_ite_eq 0 1
    label _ _ := 1 }
  obtain ⟨w, -⟩ := comparison_at u ⟨u, v, rfl, hv⟩ e
  exact ⟨w.symm⟩

end TopComb.BorelComparison
