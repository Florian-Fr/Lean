module

public import TauCeti.Topology.PathSpace.Prepend
public import Mathlib.Topology.Subpath

@[expose] public section

/-!
# Differences with a specified track

A difference for a pair of points comes with a path witnessing the
equation. When left translation is homotopic to the identity, following
its track gives a comparison with the ordinary space of paths ending
at the second point.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- The difference equation, including its witnessing path. -/
def Valid (m : C(X × X, X)) (b : X × X) (a : X × C(I, X)) :=
  a.2 0 = m (b.1, a.1) ∧ a.2 1 = b.2

/-- A continuously varying difference with a track. -/
structure Track (m : C(X × X, X)) (x y : Z → X) where
  /-- A candidate difference. -/
  d : C(Z, X)
  /-- A path from its left translate to the desired endpoint. -/
  γ : ∀ z, Path (m (x z, d z)) (y z)
  continuous : Continuous ↿γ

namespace Track

variable {m : C(X × X, X)} {x y : Z → X}

/-- Forget the endpoint constraints. -/
def pair (w : Track m x y) : C(Z, X × C(I, X)) :=
  ⟨fun z => (w.d z, (w.γ z).toContinuousMap),
    w.d.continuous.prodMk (continuous_of_continuous_uncurry _ w.continuous)⟩

/-- The endpoint constraints for a whole family. -/
def Matches (m : C(X × X, X)) (x y : Z → X) (f : C(Z, X × C(I, X))) :=
  ∀ z, Valid m (x z, y z) (f z)

lemma pair_matches (w : Track m x y) : Matches m x y w.pair :=
  fun z => ⟨(w.γ z).source, (w.γ z).target⟩

/-- Recover the path endpoints from the constraints. -/
def ofMatches (f : C(Z, X × C(I, X))) (h : Matches m x y f) : Track m x y where
  d := ContinuousMap.fst.comp f
  γ z := ⟨(f z).2, (h z).1, (h z).2⟩
  continuous := (f.continuous.snd.comp continuous_fst).eval continuous_snd

/-- Deform a track through tracks using a family of differences and paths. -/
lemma deform {a b : Track m x y} (D : I × Z → X) (hD : Continuous D)
    (P : ∀ q : I × Z, Path (m (x q.2, D q)) (y q.2)) (hP : Continuous ↿P)
    (start : ∀ z, D (0, z) = a.d z ∧ ∀ s, P (0, z) s = a.γ z s)
    (stop : ∀ z, D (1, z) = b.d z ∧ ∀ s, P (1, z) s = b.γ z s) :
    a.pair.HomotopicWith b.pair (Matches m x y) := by
  refine ⟨{
    toFun q := (D q, (P q).toContinuousMap)
    continuous_toFun := hD.prodMk (continuous_of_continuous_uncurry _ hP)
    map_zero_left z := Prod.ext (start z).1 (ContinuousMap.ext (start z).2)
    map_one_left z := Prod.ext (stop z).1 (ContinuousMap.ext (stop z).2)
    prop' t z := ⟨(P (t, z)).source, (P (t, z)).target⟩ }⟩

/-- Add a constant segment at the beginning of a track. -/
def pause (w : Track m x y) : Track m x y where
  d := w.d
  γ z := (Path.refl _).trans (w.γ z)
  continuous := by
    refine Path.trans_continuous_family _ ?_ _ w.continuous
    have c := w.continuous.comp (show Continuous (fun z : Z => (z, (0 : I))) by fun_prop)
    change Continuous (fun z : Z => w.γ z 0) at c
    simp only [Path.source] at c
    exact c.comp continuous_fst

lemma pause_deform (w : Track m x y) :
    w.pause.pair.HomotopicWith w.pair (Matches m x y) := by
  refine deform (fun q => w.d q.2) (by fun_prop)
    (fun q => Path.delayReflLeft q.1 (w.γ q.2)) ?_ ?_ ?_
  · exact Path.delayReflLeft_continuous_family (fun q : I × Z => w.γ q.2)
      (w.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      ContinuousMap.fst
  · intro z
    exact ⟨rfl, by rw [Path.delayReflLeft_zero]; exact fun _ => rfl⟩
  · intro z
    exact ⟨rfl, by rw [Path.delayReflLeft_one]; exact fun _ => rfl⟩

/-- A family of paths from the left translations to the identity. -/
structure Translation (m : C(X × X, X)) (x : Z → X) where
  /-- Track from the translated point to the original point. -/
  path : ∀ z d, Path (m (x z, d)) d
  continuous : Continuous ↿(fun p : Z × X => path p.1 p.2)

variable (H : Translation m x) (w : Track m x y)

/-- Turn the track into a path from the difference to the desired point. -/
def route (z : Z) : Path (w.d z) (y z) := (H.path z (w.d z)).symm.trans (w.γ z)

lemma continuous_route : Continuous ↿(route H w) := by
  refine Path.trans_continuous_family _ (Path.symm_continuous_family _ ?_) _ w.continuous
  exact H.continuous.comp (show Continuous
    (fun q : Z × I => ((q.1, w.d q.1), q.2)) by fun_prop)

/-- Transport a track along the translation path and back. -/
def roundTrip : Track m x y where
  d := w.d
  γ z := (H.path z (w.d z)).trans (route H w z)
  continuous := by
    refine Path.trans_continuous_family _ ?_ _ (continuous_route H w)
    exact H.continuous.comp (show Continuous
      (fun q : Z × I => ((q.1, w.d q.1), q.2)) by fun_prop)

lemma roundTrip_deform :
    w.pair.HomotopicWith (roundTrip H w).pair (Matches m x y) := by
  let α (q : I × Z) : Path (m (x q.2, w.d q.2)) (H.path q.2 (w.d q.2) q.1) :=
    let a := H.path q.2 (w.d q.2)
    (a.subpath 0 q.1).cast a.source.symm rfl
  have ha : Continuous ↿α := H.continuous.comp (show Continuous
    (fun p : (I × Z) × I => ((p.1.2, w.d p.1.2), Icc.convexComb 0 p.1.1 p.2)) by fun_prop)
  refine (w.pause_deform.symm.trans w.pause.pause_deform.symm).trans ?_
  refine deform (fun q => w.d q.2) (by fun_prop)
    (fun q => (α q).trans ((α q).symm.trans (w.γ q.2))) ?_ ?_ ?_
  · exact Path.trans_continuous_family α ha _
      (Path.trans_continuous_family _ (Path.symm_continuous_family _ ha) _
        (w.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · intro z
    refine ⟨rfl, fun s => ?_⟩
    change _ = ((Path.refl _).trans ((Path.refl _).trans (w.γ z))) s
    simp [α, Path.cast, Path.trans_apply]
  · intro z
    refine ⟨rfl, fun s => ?_⟩
    let a := H.path z (w.d z)
    change _ = (a.trans (a.symm.trans (w.γ z))) s
    simp [α, a, Path.subpath_zero_one, Path.cast, Path.trans_apply, -Path.coe_subpath]

end Track

end TopComb.HSpaceComplexity
