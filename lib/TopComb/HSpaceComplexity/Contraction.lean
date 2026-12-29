module

public import TopComb.HSpaceComplexity.Tracks
public import TopComb.HSpaceComplexity.Gluing

@[expose] public section

/-!
# Local contraction of the space of differences

For a homotopy from left translation to the identity, move a proposed
difference along the associated route. The unused part of the route,
preceded by the translation track at the current point, is the new
witnessing path. The resulting difference is independent of the initial
choice.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
variable {m : C(X × X, X)} {x y : Z → X}

namespace Track

variable (H : Translation m x) (w : Track m x y)

/-- Canonical local solution, with a constant final segment. -/
def canonical (hy : Continuous y) : Track m x y where
  d := ⟨y, hy⟩
  γ z := (H.path z (y z)).trans (Path.refl _)
  continuous := by
    refine Path.trans_continuous_family _ ?_ _ (hy.comp continuous_fst)
    exact H.continuous.comp (show Continuous
      (fun q : Z × I => ((q.1, y q.1), q.2)) by fun_prop)

/-- Move the difference to the target while keeping the equation true up to a path. -/
lemma contract (hy : Continuous y) :
    w.pair.HomotopicWith (canonical H hy).pair (Matches m x y) := by
  let D (q : I × Z) := route H w q.2 q.1
  have hD : Continuous D := (continuous_route H w).comp continuous_swap
  let tail (q : I × Z) : Path (D q) (y q.2) :=
    let a := route H w q.2
    (a.subpath q.1 1).cast rfl a.target.symm
  have ht : Continuous ↿tail := (continuous_route H w).comp (show Continuous
    (fun p : (I × Z) × I => (p.1.2, Icc.convexComb p.1.1 1 p.2)) by fun_prop)
  refine (roundTrip_deform H w).trans ?_
  refine deform D hD (fun q => (H.path q.2 (D q)).trans (tail q)) ?_ ?_ ?_
  · refine Path.trans_continuous_family _ ?_ tail ht
    exact H.continuous.comp (show Continuous
      (fun p : (I × Z) × I => ((p.1.2, D p.1), p.2)) by fun_prop)
  · intro z
    refine ⟨(route H w z).source, fun s => ?_⟩
    change _ = ((H.path z (w.d z)).trans (route H w z)) s
    simp [D, tail, Path.subpath_zero_one, Path.cast, Path.trans_apply, -Path.coe_subpath]
    rw [(route H w z).source]
  · intro z
    refine ⟨(route H w z).target, fun s => ?_⟩
    change _ = ((H.path z (y z)).trans (Path.refl _)) s
    simp [D, tail, Path.cast, Path.trans_apply]
    rw [(route H w z).target]

end Track

/-- Restrict the left translations to a categorical open set of the first coordinate. -/
def translation {V : Set X} {e : X}
    (K : ((ContinuousMap.id X).restrict V).Homotopy (const V e))
    (L : (m.comp ((const X e).prodMk (ContinuousMap.id X))).Homotopy (ContinuousMap.id X))
    (b : C(Z, V)) : Track.Translation m (fun z => (b z : X)) where
  path z d := ((K.evalAt (b z)).map
    (show Continuous (fun a : X => m (a, d)) by fun_prop)).trans (L.evalAt d)
  continuous := by
    refine Path.trans_continuous_family _ ?_ _ ?_
    · exact m.continuous.comp (show Continuous
        (fun p : (Z × X) × I => (K (p.2, b p.1.1), p.1.2)) by fun_prop)
    · exact L.continuous.comp (show Continuous
        (fun p : (Z × X) × I => (p.2, p.1.2)) by fun_prop)

/-- On a set that contracts to a left unit, the difference relation admits a patch. -/
lemma patch_of_contraction {V : Set X} {e : X}
    (K : ((ContinuousMap.id X).restrict V).Homotopic (const V e))
    (L : (m.comp ((const X e).prodMk (ContinuousMap.id X))).Homotopic (ContinuousMap.id X)) :
    Patch (Valid m) ((Prod.fst : X × X → X) ⁻¹' V) := by
  obtain ⟨K⟩ := K
  obtain ⟨L⟩ := L
  let T := (Prod.fst : X × X → X) ⁻¹' V
  let a : C(T, V) := ⟨fun q => ⟨q.1.1, q.2⟩, by fun_prop⟩
  let b : C(T, X) := ⟨fun q => q.1.2, by fun_prop⟩
  let g := Track.canonical (translation K L a) b.continuous
  refine ⟨g.pair, g.pair_matches, ?_⟩
  intro Z _ h f hf
  let w := Track.ofMatches (x := fun z => (h z).1.1) (y := fun z => b (h z)) (m := m) f hf
  exact Track.contract (translation K L (a.comp h)) w (b.continuous.comp h.continuous)

end TopComb.HSpaceComplexity
