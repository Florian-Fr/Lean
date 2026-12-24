module

public import TopComb.EquivariantHomotopy.TorusRep.JoinClassification
public import TopComb.EquivariantHomotopy.TorusRep.LinearModel
public import TopComb.GCW.Topology

/-!
# Homotopy representations of a torus are determined by the dimension function

* `TopComb.TorusRep.gHomotopyEquivalent_join`: if `X * S` and `X' * S'` have the same dimension
  function, they are `T`-homotopy equivalent. Here `X` and `X'` are homotopy representations of the
  torus `T` and `S` and `S'` are unit spheres of sums of nontrivial characters.
* `TopComb.TorusRep.gHomotopyEquivalent_of_dimensions`: homotopy representations with the same
  dimension function are `T`-homotopy equivalent (T. tom Dieck, *Transformation Groups*,
  III (5.16)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb.TorusRep

universe u v

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  {X X' : Type v} [TopologicalSpace X] [MulAction T X] [TopologicalSpace X'] [MulAction T X']
  {m m' k : ℕ} {χ : Fin m → T →ₜ* Circle} {χ' : Fin m' → T →ₜ* Circle} {d d' : Subgroup T → ℕ}

omit [CompactSpace T] in
/-- A homotopy representation of a topological group is a Hausdorff space. -/
theorem t2Space_of_generalized (hX : HomotopyRep.Generalized X d) : T2Space X := by
  have := hX.continuous
  obtain ⟨K, -⟩ := hX.bounded
  have := K.t2Space
  exact (Homeomorph.Set.univ X).t2Space

/-- The point of the join given by a point of `X`. -/
def pointIncl (χ : Fin m → T →ₜ* Circle) (X : Type*) [TopologicalSpace X] :
    C(X, PairJoin X (PolySphere χ)) :=
  (joinMap χ X).comp ⟨fun x => (origin χ, x), by fun_prop⟩

omit [IsTopologicalGroup T] [CompactSpace T] in
theorem pointIncl_fixed (g : T) (x : fixedPoints T X) :
    g • pointIncl χ X x = pointIncl χ X x := by
  change g • joinMap χ X (origin χ, x) = joinMap χ X (origin χ, x)
  rw [← joinMap_smul]
  exact congrArg _ (Prod.ext (smul_origin g) (x.2 g))

/-- A map of the stationary sets extends to a `T`-map of the joins. -/
theorem exists_map_of_stationary (e : T ≃ₜ* (Fin k → Circle))
    (hχ : ∀ i, Function.Surjective (χ i)) (hX : HomotopyRep.Geometric X d)
    (hX' : HomotopyRep.Geometric X' d')
    (h : ∀ L : Subgroup T, IsClosed (L : Set T) → d L + 2 * count χ L = d' L + 2 * count χ' L)
    (a : C(fixedPoints T X, fixedPoints T X')) :
    ∃ F : GMap T (PairJoin X (PolySphere χ)) (PairJoin X' (PolySphere χ')),
      ∀ x : fixedPoints T X, F.1 (pointIncl χ X x) = pointIncl χ' X' (a x) := by
  have := hX.continuous
  have := hX'.continuous
  have := t2Space_of_generalized hX.toGeneralized
  exact exists_join_map e hχ hX (hX'.spheres.join (hasDimensions_polySphere χ'))
    (fun L hL => (h L hL).symm) ((pointIncl χ' X').comp ⟨fun x => (a x).1, by fun_prop⟩)
    fun g x => pointIncl_fixed g (a x)

/-- A `T`-map of a join to itself is `T`-homotopic to the identity if this holds on the stationary
set. -/
theorem isGHomotopic_id_of_stationary (e : T ≃ₜ* (Fin k → Circle))
    (hχ : ∀ i, Function.Surjective (χ i)) (hX : HomotopyRep.Geometric X d)
    (F : GMap T (PairJoin X (PolySphere χ)) (PairJoin X (PolySphere χ)))
    (a : C(fixedPoints T X, fixedPoints T X)) (ha : a.Homotopic (ContinuousMap.id _))
    (hF : ∀ x : fixedPoints T X, F.1 (pointIncl χ X x) = pointIncl χ X (a x)) :
    IsGHomotopic T F.1 (ContinuousMap.id _) := by
  have := hX.continuous
  have := t2Space_of_generalized hX.toGeneralized
  obtain ⟨l⟩ := ha
  exact join_isGHomotopic e hχ hX (hX.spheres.join (hasDimensions_polySphere χ)) (fun _ _ => rfl)
    F ⟨ContinuousMap.id _, fun _ _ => rfl⟩
    ((pointIncl χ X).comp ⟨fun p => (l p).1, continuous_subtype_val.comp l.continuous⟩)
    (fun g p => pointIncl_fixed g (l p))
    (fun x => (congrArg (fun y : fixedPoints T X => pointIncl χ X y) (l.apply_zero x)).trans
      (hF x).symm)
    (fun x => congrArg (fun y : fixedPoints T X => pointIncl χ X y) (l.apply_one x))

/-- **Classification by the dimension function.** Let `X` and `X'` be homotopy representations of a
torus `T` and let `S` and `S'` be spheres of sums of nontrivial characters. If `X * S` and `X' * S'`
have the same dimension function, they are `T`-homotopy equivalent. -/
theorem gHomotopyEquivalent_join (e : T ≃ₜ* (Fin k → Circle))
    (hχ : ∀ i, Function.Surjective (χ i)) (hχ' : ∀ i, Function.Surjective (χ' i))
    (hX : HomotopyRep.Geometric X d) (hX' : HomotopyRep.Geometric X' d')
    (h : ∀ L : Subgroup T, IsClosed (L : Set T) → d L + 2 * count χ L = d' L + 2 * count χ' L) :
    GHomotopyEquivalent T (PairJoin X (PolySphere χ)) (PairJoin X' (PolySphere χ')) := by
  have h₀ : d ⊤ = d' ⊤ := by
    have h1 := h ⊤ isClosed_univ
    rwa [count_top hχ, count_top hχ'] at h1
  have htop (Y : Type v) [TopologicalSpace Y] [MulAction T Y] :
      Nonempty (fixedPoints T Y ≃ₜ fixedPoints (⊤ : Subgroup T) Y) :=
    ⟨Homeomorph.setCongr (Set.ext fun y => ⟨fun h g => h g, fun h g => h ⟨g, trivial⟩⟩)⟩
  obtain ⟨a₁⟩ := hX.spheres ⊤ isClosed_univ
  obtain ⟨a₂⟩ := hX'.spheres ⊤ isClosed_univ
  obtain ⟨b₁⟩ := htop X
  obtain ⟨b₂⟩ := htop X'
  rw [← h₀] at a₂
  let a : ContinuousMap.HomotopyEquiv (fixedPoints T X) (fixedPoints T X') :=
    (b₁.toHomotopyEquiv.trans a₁).trans (b₂.toHomotopyEquiv.trans a₂).symm
  obtain ⟨F, hF⟩ := exists_map_of_stationary (χ := χ) (χ' := χ') e hχ hX hX' h a.toFun
  obtain ⟨G, hG⟩ := exists_map_of_stationary (χ := χ') (χ' := χ) e hχ' hX' hX
    (fun L hL => (h L hL).symm) a.invFun
  refine ⟨F, G, ?_, ?_⟩
  · refine isGHomotopic_id_of_stationary e hχ hX (G.comp F) (a.invFun.comp a.toFun) a.left_inv
      fun x => ?_
    change G.1 (F.1 _) = _
    rw [hF, hG]
    rfl
  · refine isGHomotopic_id_of_stationary e hχ' hX' (F.comp G) (a.toFun.comp a.invFun) a.right_inv
      fun x => ?_
    change F.1 (G.1 _) = _
    rw [hG, hF]
    rfl

/-- **Homotopy representations of a torus with the same dimension function are homotopy
equivalent.** -/
theorem gHomotopyEquivalent_of_dimensions (e : T ≃ₜ* (Fin k → Circle))
    (hX : HomotopyRep.Geometric X d) (hX' : HomotopyRep.Geometric X' d')
    (h : ∀ L : Subgroup T, IsClosed (L : Set T) → d L = d' L) : GHomotopyEquivalent T X X' := by
  let χ : Fin 0 → T →ₜ* Circle := fun i => i.elim0
  have : IsEmpty (PolySphere χ) := ⟨fun w => w.2.elim fun i _ => i.elim0⟩
  have h₁ := gHomotopyEquivalent_join (χ := χ) (χ' := χ) e (fun i => i.elim0) (fun i => i.elim0)
    hX hX' fun L hL => by rw [h L hL]
  exact ((GHomotopyEquivalent.of_homeomorph (PairJoin.emptyRight X _) fun _ _ => rfl).symm.trans
    h₁).trans (.of_homeomorph (PairJoin.emptyRight X' _) fun _ _ => rfl)

end TopComb.TorusRep
