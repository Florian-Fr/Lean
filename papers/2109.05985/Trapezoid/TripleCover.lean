module

public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.Singular

/-! # The sheet class for three independent antipodal actions

The parity of the target sheet along a lifted edge differs from the sum of the three
source parities by the coboundary of a function on the product of the bases. -/

public section

noncomputable section
namespace Trapezoid

open CategoryTheory TauCeti Topology TopComb.Height TopComb.Height.DoubleCover
open scoped Simplicial

private theorem edgeLift_prod {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (p : C(A,X)) (q : C(B,Y))
    (hp : Function.Surjective ((singMap p).app (Opposite.op ⦋1⦌)))
    (hq : Function.Surjective ((singMap q).app (Opposite.op ⦋1⦌))) :
    Function.Surjective ((singMap (p.prodMap q)).app (Opposite.op ⦋1⦌)) := by
  intro s
  obtain ⟨a, ha⟩ := hp ((singMap ContinuousMap.fst).app _ s)
  obtain ⟨b, hb⟩ := hq ((singMap ContinuousMap.snd).app _ s)
  refine ⟨((TopCat.of (A × B)).toSSetObjEquiv _).symm
    (((TopCat.of A).toSSetObjEquiv _ a).prodMk ((TopCat.of B).toSSetObjEquiv _ b)),
    ((TopCat.of (X × Y)).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  exact Prod.ext (DFunLike.congr_fun (congrArg ((TopCat.of X).toSSetObjEquiv _) ha) v)
    (DFunLike.congr_fun (congrArg ((TopCat.of Y).toSSetObjEquiv _) hb) v)

private theorem fiber_eq_of_flip {A B α : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction ℤˣ A] {p : C(A,B)} (hp : IsQuotientCoveringMap p ℤˣ) (c : A → α)
    (flip : ∀ a, c ((-1 : ℤˣ) • a) = c a) {x y : A} (h : p x = p y) : c x = c y := by
  obtain ⟨t, ht⟩ := hp.apply_eq_iff_mem_orbit.mp h
  rw [← ht]
  rcases Int.units_eq_one_or t with rfl | rfl
  · exact congrArg c (one_smul ℤˣ y)
  · exact flip _

private theorem edge_square {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (p : C(A,B)) (q : C(C,D)) (f : C(A,C)) (g : C(B,D))
    (h : ∀ x, q (f x) = g (p x)) (s : E₁ A) :
    (singMap g).app _ ((singMap p).app _ s) = (singMap q).app _ ((singMap f).app _ s) := by
  apply ((TopCat.of D).toSSetObjEquiv _).injective
  ext v : 1
  exact (h _).symm

private theorem edge_diff {X : Type} [TopologicalSpace X] (z a b c : Z (Sing X)) :
    edge (z - (a + (b + c))) = edge z - (edge a + (edge b + edge c)) := by
  unfold edge
  simp only [map_sub, map_add]
  exact ((valC _ 1).map_sub _ _).trans <| congrArg (_ - ·) <|
    ((valC _ 1).map_add _ _).trans (congrArg (_ + ·) ((valC _ 1).map_add _ _))

/-- A map reversing the target sheet under each of three independent sheet changes
pulls the target characteristic class back to the sum of the three source classes. -/
theorem w₁_triple_pullback {A B C T X Y Z' W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z'] [TopologicalSpace W] [MulAction ℤˣ A] [MulAction ℤˣ B]
    [MulAction ℤˣ C] [MulAction ℤˣ T] {p : C(A,X)} {q : C(B,Y)} {r : C(C,Z')} {u : C(T,W)}
    (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap q ℤˣ)
    (hr : IsQuotientCoveringMap r ℤˣ) (hu : IsQuotientCoveringMap u ℤˣ)
    (f : C(A × B × C,T)) (g : C(X × Y × Z',W))
    (proj : ∀ x, u (f x) = g (p x.1, q x.2.1, r x.2.2))
    (first : ∀ x y z, f ((-1 : ℤˣ) • x,y,z) = (-1 : ℤˣ) • f (x,y,z))
    (second : ∀ x y z, f (x,(-1 : ℤˣ) • y,z) = (-1 : ℤˣ) • f (x,y,z))
    (third : ∀ x y z, f (x,y,(-1 : ℤˣ) • z) = (-1 : ℤˣ) • f (x,y,z)) :
    TopComb.Postnikov.pull g R 1 (w₁ hu) =
      TopComb.Postnikov.pull (ContinuousMap.fst : C(X × Y × Z',X)) R 1 (w₁ hp) +
        (TopComb.Postnikov.pull (ContinuousMap.fst.comp ContinuousMap.snd : C(X × Y × Z',Y)) R 1 (w₁ hq) +
         TopComb.Postnikov.pull (ContinuousMap.snd.comp ContinuousMap.snd : C(X × Y × Z',Z')) R 1 (w₁ hr)) := by
  let a := chosenLabel hp
  let b := chosenLabel hq
  let c := chosenLabel hr
  let l := chosenLabel hu
  let d (x : A) (y : B) (z : C) := l.value (f (x,y,z)) - (a.value x + (b.value y + c.value z))
  have d₁ (y : B) (z : C) {x x' : A} (h : p x = p x') : d x y z = d x' y z := by
    apply fiber_eq_of_flip hp (fun s => d s y z) _ h
    intro s
    simp only [d, first, l.flip, a.flip]
    abel
  have d₂ (x : A) (z : C) {y y' : B} (h : q y = q y') : d x y z = d x y' z := by
    apply fiber_eq_of_flip hq (fun s => d x s z) _ h
    intro s
    simp only [d, second, l.flip, b.flip]
    abel
  have d₃ (x : A) (y : B) {z z' : C} (h : r z = r z') : d x y z = d x y z' := by
    apply fiber_eq_of_flip hr (d x y) _ h
    intro s
    simp only [d, third, l.flip, c.flip]
    abel
  let correction (v : X × Y × Z') := d (hp.surjective v.1).choose (hq.surjective v.2.1).choose
    (hr.surjective v.2.2).choose
  have hcorr (x : A) (y : B) (z : C) : correction (p x,q y,r z) = d x y z :=
    (d₁ _ _ (hp.surjective (p x)).choose_spec).trans <|
      (d₂ _ _ (hq.surjective (q y)).choose_spec).trans (d₃ _ _ (hr.surjective (r z)).choose_spec)
  let P := p.prodMap (q.prodMap r)
  apply sub_eq_zero.mp
  change HomologicalComplex.homologyMap (mapC (singMap g)) 1 (cl _ (cocycle hu l)) -
    (HomologicalComplex.homologyMap (mapC (singMap ContinuousMap.fst)) 1 (cl _ (cocycle hp a)) +
     (HomologicalComplex.homologyMap (mapC (singMap (ContinuousMap.fst.comp ContinuousMap.snd))) 1
       (cl _ (cocycle hq b)) +
      HomologicalComplex.homologyMap (mapC (singMap (ContinuousMap.snd.comp ContinuousMap.snd))) 1
       (cl _ (cocycle hr c)))) = 0
  rw [map_cl, map_cl, map_cl, map_cl, ← map_add, ← map_add, ← map_sub, cob]
  refine ⟨fun v => correction (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  obtain ⟨t, rfl⟩ := edgeLift_prod p (q.prodMap r) (simplex_surj hp 1)
    (edgeLift_prod q r (simplex_surj hq 1) (simplex_surj hr 1)) s
  rw [edge_diff, Pi.sub_apply, Pi.add_apply, Pi.add_apply, edge_map, edge_map, edge_map, edge_map,
    edge_square P u f g proj,
    edge_square P p ContinuousMap.fst ContinuousMap.fst (fun _ => rfl),
    edge_square P q (ContinuousMap.fst.comp ContinuousMap.snd) (ContinuousMap.fst.comp ContinuousMap.snd)
      (fun _ => rfl),
    edge_square P r (ContinuousMap.snd.comp ContinuousMap.snd) (ContinuousMap.snd.comp ContinuousMap.snd)
      (fun _ => rfl),
    edge_cocycle, edge_cocycle, edge_cocycle, edge_cocycle,
    parity_lift, parity_lift, parity_lift, parity_lift]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
  change _ = correction (lst ((singMap P).app _ t)) - correction (fst ((singMap P).app _ t))
  simp only [target_map, source_map, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
    ContinuousMap.comp_apply]
  rw [show correction (P (lst t)) = _ from hcorr (lst t).1 (lst t).2.1 (lst t).2.2,
    show correction (P (fst t)) = _ from hcorr (fst t).1 (fst t).2.1 (fst t).2.2]
  dsimp only [d]
  abel

end Trapezoid
