module

public import TopComb.ProjectiveCohomologyBorel.PageComparison

/-!
# Chart systems and comparison maps

Let `Φ : (E, Z) → (E', Z')` be a map over a simplicial set `B` which is given in charts by a map
`φ : (Y, D) → (Y', D')` of the fibres, and let `φ` induce isomorphisms in cohomology. If the charts
of `(E', Z')` form a chart system for a family of maps of `(Y', D')`, then the charts of `(E, Z)`
form a chart system for a compatible family of maps of `(Y, D)`
(`TopComb.ChartSystem.Comparison.chartSystem`). The dependence of the classes of a cochain on the
choice of the chart need not be examined for `(E, Z)`: on the first page every cochain of `(E, Z)`
is equivalent to the pullback of a cochain of `(E', Z')`.

The application is `(E', Z') = (X, A ∪ B)`, where `Z` consists of the singular simplices that lie
in `A` or in `B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

/-- Functoriality of the maps in the cohomology of pairs of simplicial sets. -/
theorem relPullback_comp {P Q R : SSetPair.{0}} (f : P ⟶ Q) (g : Q ⟶ R) (n : ℕ)
    (u : (relCochains k R).homology n) :
    relPullback k (f ≫ g) n u = relPullback k f n (relPullback k g n u) := by
  refine (ConcreteCategory.congr_hom (congrArg (homologyMap · n)
    (SSetPair.cochainComplexMap_comp f g)) u).trans ?_
  exact ConcreteCategory.congr_hom (homologyMap_comp _ _ n) u

variable {P P' Q Q' : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B} {π' : P'.right ⟶ B}
  {G : Type} {act' : G → (Q' ⟶ Q')}

namespace ChartSystem

/-- Charts of a pair `(E, Z)` that are compatible with a map `Φ : (E, Z) → (E', Z')` over the base,
a map `φ : (Y, D) → (Y', D')` of the fibres which induces isomorphisms in cohomology, and the
charts of a chart system for `(E', Z')`. -/
structure Comparison (S' : ChartSystem k π' act') (Φ : P ⟶ P') (φ : Q ⟶ Q') (π : P.right ⟶ B)
    (act : G → (Q ⟶ Q)) where
  comp_eq : Φ.right ≫ π' = π
  bijective : ∀ q, Function.Bijective (relPullback k φ q)
  comm : ∀ g, act g ≫ φ = φ ≫ act' g
  /-- The charts of `(E, Z)`. -/
  chart : ∀ {p : ℕ} (e : S'.total _⦋p⦌), SimplexChart Q π (S'.proj.app (op ⦋p⦌) e)
  isPullback : ∀ {p : ℕ} (e : S'.total _⦋p⦌), (chart e).IsPullback
  chart_comp : ∀ {p : ℕ} (e : S'.total _⦋p⦌),
    (chart e).toHom ≫ Φ.right = Δ[p] ◁ φ.right ≫ (S'.chart e).toHom
  chart_map : ∀ {m p : ℕ} (f : ⦋m⦌ ⟶ ⦋p⦌) (e : S'.total _⦋p⦌),
    (chart (S'.total.map f.op e)).toHom = SSet.stdSimplex.map f ▷ Q.right ≫ (chart e).toHom
  translate : ∀ (g : G) (e : S'.total _⦋0⦌), ∃ e' : S'.total _⦋0⦌, ∀ (n : ℕ) (f : Q.right _⦋n⦌),
    (chart e').toHom.app (op ⦋n⦌) (stdSimplex.const 0 0 _, f) =
      (chart e).toHom.app (op ⦋n⦌) (stdSimplex.const 0 0 _, (act g).right.app _ f)

namespace Comparison

variable {S' : ChartSystem k π' act'} {Φ : P ⟶ P'} {φ : Q ⟶ Q'} {act : G → (Q ⟶ Q)}
  (C : S'.Comparison Φ φ π act)

/-- A choice of charts over all simplices of the base. -/
def trivialSystem : TrivialSystem Q π where
  chart σ := (C.chart (S'.lift σ)).copy (S'.proj_lift σ)
  isPullback σ := (C.isPullback (S'.lift σ)).copy (S'.proj_lift σ)

/-- **The comparison of the pages**: `Φ` induces isomorphisms `E_r^{p,q}(E', Z') → E_r^{p,q}(E, Z)`
for `r ≥ 1`. -/
theorem isIso_skeletalSequenceMap (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((skeletalSequenceMap k Φ C.comp_eq).hom r hr).f pq) :=
  C.trivialSystem.isIso_skeletalSequenceMap S'.trivialSystem Φ C.comp_eq φ
    (fun σ ↦ C.chart_comp (S'.lift σ)) C.bijective r hr pq

/-- The class of a pullback for a chart. -/
theorem valueClass_filteredPull {p q n : ℕ} (e : S'.total _⦋p⦌) (h : p + q = n)
    (x : filteredCochains k π' 1 p n) :
    (C.chart e).valueClass h (filteredPull Φ C.comp_eq 1 p n x) =
      relPullback k φ q ((S'.chart e).valueClass h x) :=
  SimplexChart.valueClass_filteredPull Φ C.comp_eq _ _ φ (C.chart_comp e) h x

/-- Every cochain has the same classes as the pullback of a cochain of `(E', Z')`. -/
theorem exists_valueClass_eq {p q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n) :
    ∃ x' : filteredCochains k π' 1 p n, ∀ e : S'.total _⦋p⦌,
      (C.chart e).valueClass h x = relPullback k φ q ((S'.chart e).valueClass h x') := by
  obtain ⟨u, hu⟩ := (C.trivialSystem.bijective_skeletalSequenceMap_one S'.trivialSystem Φ
    C.comp_eq φ
    (fun σ ↦ C.chart_comp (S'.lift σ)) p q (C.bijective q)).2
      (filteredPageClass k π 1 le_rfl p q n h x)
  obtain ⟨x', rfl⟩ := surjective_filteredPageClass k π' 1 le_rfl p q n h u
  have h₁ := (skeletalSequenceMap_filteredPageClass Φ C.comp_eq 1 le_rfl p q n h x').symm.trans hu
  refine ⟨x', fun e ↦ ?_⟩
  rw [← C.valueClass_filteredPull, ← sub_eq_zero, ← map_sub]
  refine SimplexChart.valueClass_eq_zero_of_filteredPageClass _ h _ ?_
  rw [map_sub, sub_eq_zero]
  exact h₁.symm

/-- **The chart system** of the pair `(E, Z)`. -/
def chartSystem : ChartSystem k π act where
  total := S'.total
  proj := S'.proj
  surjective := S'.surjective
  chart := C.chart
  isPullback := C.isPullback
  chart_map := C.chart_map
  change e e' h := by
    obtain ⟨g, hg⟩ := S'.change e e' h
    refine ⟨g, fun {q n} hn x ↦ ?_⟩
    obtain ⟨x', hx'⟩ := C.exists_valueClass_eq hn x
    rw [hx', hx', hg, ← relPullback_comp, ← relPullback_comp, C.comm]
  translate := C.translate
  edge := S'.edge

include C in
/-- If the operation on `H^q(Y', D'; k)` is trivial, then so is the one on `H^q(Y, D; k)`. -/
theorem invariants_eq_top {q : ℕ} (h : invariants act' k q = ⊤) : invariants act k q = ⊤ := by
  refine eq_top_iff.2 fun u _ g ↦ ?_
  obtain ⟨u, rfl⟩ := (C.bijective q).2 u
  have hu : relPullback k (act' g) q u = u := mem_invariants.1 (h ▸ Submodule.mem_top) g
  rw [← relPullback_comp, C.comm, relPullback_comp, hu]

end Comparison

end ChartSystem

end TopComb
