module

public import TopComb.Cohomology.DoubleCover.Product
import all TopComb.Cohomology.DoubleCover.Product

@[expose] public section

/-!
# Tensor product of double covers over a common source

If pairs of lifts of two maps determine a lift of a third map, and a sign change
in either lift changes the resulting sign, then the third pulled-back class is
the sum of the first two.
-/

noncomputable section
namespace TopComb.Height.DoubleCover
open CategoryTheory TauCeti Topology
open scoped Simplicial

variable {X E D T B C Z' : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace D] [TopologicalSpace T] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Z'] [MulAction ℤˣ E] [MulAction ℤˣ D] [MulAction ℤˣ T]
  {p : C(E,B)} {q : C(D,C)} {u : C(T,Z')}

/-- The fibre product of the covers pulled back along two maps. -/
def liftPairs (p : C(E,B)) (q : C(D,C)) (l : C(X,B)) (r : C(X,C)) : Set (X × E × D) :=
  {z | p z.2.1 = l z.1 ∧ q z.2.2 = r z.1}

variable (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap q ℤˣ)
  (hu : IsQuotientCoveringMap u ℤˣ) (l : C(X,B)) (r : C(X,C)) (g : C(X,Z'))

include hp hq in
private theorem lift_pair_edge (s : E₁ X) :
    ∃ t : E₁ (liftPairs p q l r),
      (singMap (ContinuousMap.fst.comp (ContinuousMap.subtypeVal (liftPairs p q l r)))).app _ t =
        s := by
  obtain ⟨a, ha⟩ := simplex_surj hp 1 ((singMap l).app _ s)
  obtain ⟨b, hb⟩ := simplex_surj hq 1 ((singMap r).app _ s)
  have hm (v) : (path s v, path a v, path b v) ∈ liftPairs p q l r :=
    ⟨DFunLike.congr_fun (congrArg ((TopCat.of B).toSSetObjEquiv _) ha) v,
     DFunLike.congr_fun (congrArg ((TopCat.of C).toSSetObjEquiv _) hb) v⟩
  let t : E₁ (liftPairs p q l r) :=
    ((TopCat.of (liftPairs p q l r)).toSSetObjEquiv _).symm
      ⟨fun v => ⟨_, hm v⟩, ((path s).continuous.prodMk
        ((path a).continuous.prodMk (path b).continuous)).subtype_mk _⟩
  refine ⟨t, ((TopCat.of X).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  rfl

include hp hq hu in
/-- The sum formula for two classes pulled back to a common space. -/
theorem w₁_split_pullback (f : C(liftPairs p q l r, T))
    (proj : ∀ z, u (f z) = g z.1.1)
    (left : ∀ z z', z'.val = (z.val.1, (-1 : ℤˣ) • z.val.2.1, z.val.2.2) →
      f z' = (-1 : ℤˣ) • f z)
    (right : ∀ z z', z'.val = (z.val.1, z.val.2.1, (-1 : ℤˣ) • z.val.2.2) →
      f z' = (-1 : ℤˣ) • f z) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 1 (w₁ hu) =
      TopCat.singularCohomologyMap (TopCat.ofHom l) 1 (w₁ hp) +
      TopCat.singularCohomologyMap (TopCat.ofHom r) 1 (w₁ hq) := by
  let a := chosenLabel hp
  let b := chosenLabel hq
  let d := chosenLabel hu
  let P := liftPairs p q l r
  let base : C(P, X) := ContinuousMap.fst.comp (ContinuousMap.subtypeVal P)
  let L : C(P, E) := ⟨fun z => z.1.2.1, by fun_prop⟩
  let R' : C(P, D) := ⟨fun z => z.1.2.2, by fun_prop⟩
  let c (z : P) := d.value (f z) - (a.value z.1.2.1 + b.value z.1.2.2)
  have hf : Function.FactorsThrough c base := by
    rintro ⟨⟨x, u, v⟩, hu, hv⟩ ⟨⟨y, w, t⟩, hw, ht⟩ (h : x = y)
    subst y
    have first : c ⟨(x,u,v), hu, hv⟩ = c ⟨(x,w,v), hw, hv⟩ := by
      obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.mp (hu.trans hw.symm)
      change k • w = u at hk
      rcases Int.units_eq_one_or k with rfl | rfl
      · rw [one_smul] at hk
        subst u
        rfl
      · subst u
        simp only [c, left ⟨(x,w,v), hw, hv⟩ ⟨(x,_,v), hu, hv⟩ rfl, d.flip, a.flip]
        abel
    refine first.trans ?_
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.mp (hv.trans ht.symm)
    change k • t = v at hk
    rcases Int.units_eq_one_or k with rfl | rfl
    · rw [one_smul] at hk
      subst v
      rfl
    · subst v
      dsimp only [c]
      rw [right ⟨(x,w,t), hw, ht⟩ ⟨(x,w,(-1 : ℤˣ) • t), hw, hv⟩ rfl, d.flip, b.flip]
      abel
  have hs : Function.Surjective base := by
    intro x
    obtain ⟨v,hv⟩ := hp.surjective (l x)
    obtain ⟨t,ht⟩ := hq.surjective (r x)
    exact ⟨⟨(x,v,t), hv, ht⟩, rfl⟩
  let corr (x : X) := c (hs x).choose
  have hc (z : P) : corr (base z) = c z := hf (hs (base z)).choose_spec
  apply sub_eq_zero.mp
  change HomologicalComplex.homologyMap (mapC (singMap g)) 1 (cl _ (cocycle hu d)) -
    (HomologicalComplex.homologyMap (mapC (singMap l)) 1 (cl _ (cocycle hp a)) +
     HomologicalComplex.homologyMap (mapC (singMap r)) 1 (cl _ (cocycle hq b))) = 0
  rw [map_cl, map_cl, map_cl, ← map_add, ← map_sub, cob]
  refine ⟨fun v => corr (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  obtain ⟨t, rfl⟩ := lift_pair_edge hp hq l r s
  rw [edge_sub_add, Pi.sub_apply, Pi.add_apply, edge_map, edge_map, edge_map,
    compare_maps base u f g proj, compare_maps base p L l (fun z => z.2.1),
    compare_maps base q R' r (fun z => z.2.2),
    edge_cocycle, edge_cocycle, edge_cocycle, parity_lift, parity_lift, parity_lift]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
  change _ = corr (lst ((singMap base).app _ t)) - corr (fst ((singMap base).app _ t))
  simp only [target_map, source_map, hc]
  change _ - ((a.value (lst t).1.2.1 - a.value (fst t).1.2.1) +
    (b.value (lst t).1.2.2 - b.value (fst t).1.2.2)) = _
  dsimp only [c]
  abel

end TopComb.Height.DoubleCover
