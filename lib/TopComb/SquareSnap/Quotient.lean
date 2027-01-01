module

public import TopComb.SquareSnap.Equivalence
public import TopComb.SquareSnap.Orbit
public import Mathlib.Topology.CompactOpen

/-!
# Unordered square configurations

Proposition 4.1 of arXiv:2504.12201. The homotopies descend along
quotients because the labels are treated symmetrically.
-/

@[expose] public section

noncomputable section

open Finset unitInterval ContinuousMap Topology

namespace TopComb.SquareSnap

variable {n w h : ℕ}

section Descent

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {s : Setoid A} {r : Setoid B}
    (f : C(A,B))

/-- Continuous descent of a map of spaces with equivalence relations. -/
def descend (hf : ∀ x y, s.r x y → r.r (f x) (f y)) : C(Quotient s, Quotient r) :=
  ⟨Quotient.map' f hf,f.continuous.quotient_map' hf⟩

/-- Descend a homotopy witnessing that a composite is homotopic to the identity. -/
def descendMotion (f : C(A,B)) (g : C(B,A)) (hf : ∀ x y, s.r x y → r.r (f x) (f y))
    (hg : ∀ x y, r.r x y → s.r (g x) (g y))
    (H : (g.comp f).Homotopy (ContinuousMap.id _))
    (he : ∀ t x y, s.r x y → s.r (H (t,x)) (H (t,y))) :
    ((descend g hg).comp (descend f hf)).Homotopy (ContinuousMap.id _) where
  toFun x := Quotient.map' (fun a => H (x.1,a)) (he x.1) x.2
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := s)).continuous_lift_prod_right
    exact continuous_quotient_mk'.comp H.continuous
  map_zero_left := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk s) (H.map_zero_left x)
  map_one_left := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk s) (H.map_one_left x)

end Descent

/-- Inclusion after forgetting labels. -/
def unorderedInclusion (n w h : ℕ) : C(UX n w h, UC n w h) :=
  descend (inclusion n w h) fun _ _ h => h

/-- Compression after forgetting labels. -/
def unorderedCompress (n w h : ℕ) : C(UC n w h, UX n w h) :=
  descend (compress n w h) (by
    rintro x y ⟨e,he⟩
    exact ⟨e,fun i => congrArg (press w h) (he i)⟩)

/-- Proposition 4.1, the inclusion of unordered cubical configurations
into unordered continuous configurations is a homotopy equivalence. -/
def unordered (n w h : ℕ) : UX n w h ≃ₕ UC n w h where
  toFun := unorderedInclusion n w h
  invFun := unorderedCompress n w h
  left_inv := by
    unfold unorderedInclusion unorderedCompress
    refine ⟨descendMotion _ _ _ _ (discreteMotion _ _ _) ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,fun i => congrArg (path w h t) (he i)⟩
  right_inv := by
    unfold unorderedInclusion unorderedCompress
    refine ⟨descendMotion _ _ _ _ (motion _ _ _) ?_⟩
    rintro t x y ⟨e,he⟩
    exact ⟨e,fun i => congrArg (path w h t) (he i)⟩

end TopComb.SquareSnap
