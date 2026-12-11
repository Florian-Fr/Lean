module

public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.DoubleCover.Class
public import TopComb.Cohomology.ModTwo.Basic

public section

/-!
# The characteristic class of a product of double covers

A map from a product of double covers which reverses the target sheet
under each deck transformation has characteristic class the sum of the
two pulled-back characteristic classes.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProductCoverClass.lean`.
-/

noncomputable section
namespace TopComb.Height.DoubleCover
open CategoryTheory TauCeti Topology
open scoped Simplicial

variable {E D T B C Z' : Type} [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace T]
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Z']
  [MulAction ℤˣ E] [MulAction ℤˣ D] [MulAction ℤˣ T]
  {p : C(E,B)} {q : C(D,C)} {u : C(T,Z')}
  (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap q ℤˣ)
  (hu : IsQuotientCoveringMap u ℤˣ)

include hp hq in
private theorem lift_product_edge (s : E₁ (B × C)) :
    ∃ t : E₁ (E × D), (singMap (p.prodMap q)).app _ t = s := by
  obtain ⟨a, ha⟩ := simplex_surj hp 1 ((singMap ContinuousMap.fst).app _ s)
  obtain ⟨b, hb⟩ := simplex_surj hq 1 ((singMap ContinuousMap.snd).app _ s)
  let t := ((TopCat.of (E × D)).toSSetObjEquiv _).symm
    (((TopCat.of E).toSSetObjEquiv _ a).prodMk ((TopCat.of D).toSSetObjEquiv _ b))
  refine ⟨t, ((TopCat.of (B × C)).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  exact Prod.ext (DFunLike.congr_fun (congrArg ((TopCat.of B).toSSetObjEquiv _) ha) v)
    (DFunLike.congr_fun (congrArg ((TopCat.of C).toSSetObjEquiv _) hb) v)

private theorem compare_maps {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (p : C(A,B)) (q : C(C,D)) (f : C(A,C)) (g : C(B,D))
    (h : ∀ x, q (f x) = g (p x)) (t : E₁ A) :
    (singMap g).app _ ((singMap p).app _ t) = (singMap q).app _ ((singMap f).app _ t) := by
  apply ((TopCat.of D).toSSetObjEquiv _).injective
  ext v : 1
  exact (h _).symm

private theorem edge_sub_add {X : Type} [TopologicalSpace X] (z x y : Z (Sing X)) :
    edge (z - (x+y)) = edge z - (edge x + edge y) := by
  unfold edge
  rw [map_sub, map_add]
  exact ((valC _ 1).map_sub _ _).trans (congrArg (_ - ·) ((valC _ 1).map_add _ _))

/-- Independent sheet changes in the two factors add in mod-two cohomology. -/
theorem w₁_product_pullback (f : C(E × D,T)) (g : C(B × C,Z'))
    (proj : ∀ z, u (f z) = g (p z.1, q z.2))
    (left : ∀ x y, f ((-1 : ℤˣ) • x,y) = (-1 : ℤˣ) • f (x,y))
    (right : ∀ x y, f (x,(-1 : ℤˣ) • y) = (-1 : ℤˣ) • f (x,y)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 1 (w₁ hu) =
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(B×C,B))) 1 (w₁ hp) +
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(B×C,C))) 1 (w₁ hq) := by
  let a := chosenLabel hp
  let b := chosenLabel hq
  let l := chosenLabel hu
  let c (x : E) (y : D) := l.value (f (x,y)) - (a.value x + b.value y)
  have first {x x' : E} (h : p x = p x') (y : D) : c x y = c x' y := by
    obtain ⟨t,ht⟩ := hp.apply_eq_iff_mem_orbit.mp h
    rw [← ht]
    rcases Int.units_eq_one_or t with rfl | rfl
    · exact congrArg (fun t => c t y) (one_smul ℤˣ x')
    · simp only [c, left, l.flip, a.flip]; abel
  have second (x : E) {y y' : D} (h : q y = q y') : c x y = c x y' := by
    obtain ⟨t,ht⟩ := hq.apply_eq_iff_mem_orbit.mp h
    rw [← ht]
    rcases Int.units_eq_one_or t with rfl | rfl
    · exact congrArg (c x) (one_smul ℤˣ y')
    · simp only [c, right, l.flip, b.flip]; abel
  let corr (z : B × C) := c (hp.surjective z.1).choose (hq.surjective z.2).choose
  have hc (x : E) (y : D) : corr (p x,q y) = c x y :=
    (first (hp.surjective (p x)).choose_spec _).trans (second _ (hq.surjective (q y)).choose_spec)
  apply sub_eq_zero.mp
  change HomologicalComplex.homologyMap (mapC (singMap g)) 1 (cl _ (cocycle hu l)) -
    (HomologicalComplex.homologyMap (mapC (singMap ContinuousMap.fst)) 1 (cl _ (cocycle hp a)) +
     HomologicalComplex.homologyMap (mapC (singMap ContinuousMap.snd)) 1 (cl _ (cocycle hq b))) = 0
  rw [map_cl, map_cl, map_cl, ← map_add, ← map_sub, cob]
  refine ⟨fun v => corr (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  obtain ⟨t,rfl⟩ := lift_product_edge hp hq s
  rw [edge_sub_add, Pi.sub_apply, Pi.add_apply, edge_map, edge_map, edge_map,
    compare_maps (p.prodMap q) u f g proj,
    compare_maps (p.prodMap q) p ContinuousMap.fst ContinuousMap.fst (fun _ => rfl),
    compare_maps (p.prodMap q) q ContinuousMap.snd ContinuousMap.snd (fun _ => rfl),
    edge_cocycle, edge_cocycle, edge_cocycle, parity_lift, parity_lift, parity_lift]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
  change _ = corr (lst ((singMap (p.prodMap q)).app _ t)) - corr (fst ((singMap (p.prodMap q)).app _ t))
  simp only [target_map, source_map, ContinuousMap.prodMap_apply,
    ContinuousMap.fst_apply, ContinuousMap.snd_apply]
  rw [show corr (Prod.map p q (lst t)) = _ from hc (lst t).1 (lst t).2,
    show corr (Prod.map p q (fst t)) = _ from hc (fst t).1 (fst t).2]
  dsimp only [c]
  abel

end TopComb.Height.DoubleCover
